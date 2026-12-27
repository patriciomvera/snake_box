import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 1062977067757174888) (lf 57349)) (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 131952670539816) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525))) (node (node (lf 40133852209159) (lf 3293509) (lf 40133852209159) (lf 40133852209159)) (node (lf 6641602578041397330052) (lf 963849490866536464) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 109964384813188) (lf 1008905279020466228) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443580645) (lf 8781388846397831544844) (lf 16443580645) (lf 16443580645))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59927477723173) (lf 6346436651858344083484) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 117661166649416) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 101165136740374) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 83417800140907063963435012) (lf 94568939356204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 783713201681711134) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 13154607172) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 129756868477016) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 3440927) (lf 8560262135479863541828) (lf 1597579)) (node (lf 1286299) (lf 711647910256951312) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1008900880973955116) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375))) (node (node (lf 92918464454789) (lf 3211601) (lf 92918464454789) (lf 92918464454789)) (node (lf 6715398561535624495238) (lf 711652309645639704) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503777927) (lf 131953475846196) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 118756785979406) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 94568469331996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 131955757547606) (lf 16040845455) (lf 16040845455)) (node (lf 1957999) (lf 135250937036836) (lf 1957999) (lf 1957999))) (node (node (lf 17044108140563) (lf 1008905283517022260) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702322458773) (lf 7896107270340352737310) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348821) (lf 101166076878884) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716105818216) (lf 17181884534) (lf 206716105818216) (lf 206716105818216)))) (node (node (node (lf 11074084997) (lf 3457321) (lf 1153056759033544792) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 774698305845559312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 117659287601196) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 1107960283043332104) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 11342766217) (lf 98966247473176) (lf 11342766217) (lf 11342766217)) (node (lf 57730333745221) (lf 8265105215404137693238) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161895) (lf 130851816718356) (lf 7584161895) (lf 7584161895))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 1008892084880932892) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 9395462156) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 14497022040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 87421443301511) (lf 109962102210632) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 94569274638376) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288921) (lf 118753162035227) (lf 6510288921) (lf 6510288921)) (node (lf 17248944352) (lf 8781532974780047196196) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 900799095143661584) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 1400875) (lf 1008889885857841176) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 131948912214080) (lf 119310502109321) (lf 119310502109321)) (node (lf 8855486620552901755048) (lf 891794095449096212) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 10603487262) (lf 10134659219) (lf 10134659219)) (node (lf 1080959579624636560) (lf 8265105201110486532124) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 102762974726248130400632852) (lf 9933119508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 13288210502) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 1335380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 11274813480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 7305577260705321746440) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 972885284000301124) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 140753327554668) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 8855121781696298680336) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558540946620442) (lf 95669054717996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 828752500516749320) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 8265105194513416765456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1107986672799105036) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 11068532857727317475340) (lf 756690504405811228) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 123151745450060) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144620) (lf 1062931982679932950) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 99516339626131) (lf 11543085091) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363716799950764670996) (lf 8264952079822667284510) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116164807) (lf 15838961772) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 129757942218856) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 872488965) (lf 3195173) (lf 972886377069412422) (lf 872488965)) (node (lf 1286173) (lf 8264852992934283558928) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 8855337969871575646252) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 9002893888271801679880) (lf 1843297) (lf 1843297))) (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322024707295297670) (lf 7379454317788934766616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1080963973643763766) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 135249460641806) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 810737553325326360) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585063) (lf 810733699129049116) (lf 61027123585063) (lf 61027123585063)) (node (lf 130856783528078) (lf 698139315229851656) (lf 130856783528078) (lf 130856783528078)) (node (lf 13503521126143666995246) (lf 108862791794726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836387863) (lf 100066497396790) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 963857187447865374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 1071946881670430756) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007731) (lf 7969741127546529169444) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221601413) (lf 3440941) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399822) (lf 7379481334988652527632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 98967723868206) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1153049057083326472) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402121) (lf 1008889885857677336) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852041) (lf 131953610063926) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161833) (lf 7969732111551181389844) (lf 7584161833) (lf 7584161833))) (node (node (lf 1224988445433233416) (lf 89620667334684) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11745468585) (lf 900805693018800156) (lf 11745468585) (lf 11745468585)) (node (lf 12396716473473078722576) (lf 85221547048972) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792527921232) (lf 16376070260) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118207768879239) (lf 13423370312) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 810740297004122152) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 1071975468972752984) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 1008885487811166224) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 11677564974) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 7181033515) (lf 117657945423896) (lf 7181033515) (lf 7181033515)) (node (lf 972888033719779464) (lf 1080987063388209216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 91269531746326) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 774711505823563816) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 10403102742) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 130855172161606) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 8265042157312772997160) (lf 101716973658265) (lf 101716973658265)) (node (lf 104576584825608356753915930) (lf 6124994647185017716744) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 140750643200068) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 8560181070686570725444) (lf 1335429)) (node (lf 972861642219094152) (lf 6641530507245635469328) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 747672310303211528) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760605869320014209028) (lf 3408201) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811084653856798556166) (lf 5829873772398985314328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 963869282075770932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1044912086343876620) (lf 15369543845) (lf 15369543845))) (node (node (lf 25839664226311) (lf 774698303698001936) (lf 25839664226311) (lf 25839664226311)) (node (lf 11611234445) (lf 8855193845887406506012) (lf 11611234445) (lf 11611234445)) (node (lf 100344827885064449117683724) (lf 14362001484) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177963) (lf 107763145932836) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516339626117) (lf 95668450885678) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 16375832692) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 130857722298476) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1107994367903793222) (lf 1409392645)) (node (lf 10478164998020038606860) (lf 756683907336044560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548469) (lf 1008900880974053420) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 7969885227341442498568) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241161) (lf 8264916047727113371672) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 8855337975369133785142) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 91269397528596) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 963877532842246168) (lf 10671480971) (lf 10671480971)) (node (lf 11745452175) (lf 8855247889082935050268) (lf 11745452175) (lf 11745452175)) (node (lf 62127843418185) (lf 747682759421771784) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 129753513033766) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517438318590189256710) (lf 10939367488) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633258007) (lf 1008893184392724510) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401625) (lf 127555698122856) (lf 5973401625) (lf 5973401625)) (node (lf 17248985277) (lf 972878685588357156) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 999903581552459926) (lf 810727102059282448) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028284) (lf 100067235512366) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 7231790286609372577804) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168319113) (lf 7896107267041817853976) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 1080973869248479296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 1044936278552674324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724190736521) (lf 10469531676) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174669993) (lf 963856087936237596) (lf 16174669993) (lf 16174669993)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 13153992772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118209782145171) (lf 131954482479180) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311374549144) (lf 1108016360619688046) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326211) (lf 1044936279760633894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 7896107262643771342864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 117659421818926) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 17181016076) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743115) (lf 3342703) (lf 95117487743115) (lf 95117487743115)) (node (lf 15772000427) (lf 6346391615862070296604) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 1080973869248512072) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 10066984982) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465171) (lf 900812289283219496) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 8264898036627138740254) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 972862741730230294) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019665060905138) (lf 14496235600) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717040758936) (lf 963862685006004264) (lf 101717040758936) (lf 101717040758936)) (node (lf 1810587) (lf 91268592222216) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 129754720993360) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1062957271447371844) (lf 1335431)) (node (lf 972878684850651272) (lf 702640712344371216) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 8264961094718503436332) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 972878683709308936) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001325703) (lf 3440973) (lf 92919001325703) (lf 92919001325703)) (node (lf 100616656707719) (lf 7895909108658213191704) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 1080962874132299828) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961376916589078724614) (lf 89619862028304) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15906218149) (lf 774704903452196892) (lf 15906218149) (lf 15906218149)) (node (lf 13624729743) (lf 14362001492) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823917) (lf 127554355527716) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 810731505810817156) (lf 11678277678) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859493557) (lf 963857187447767070) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 2097179) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913385) (lf 135255903092846) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 140751984590928) (lf 4630683653)) (node (lf 846763051944411276) (lf 92368640737296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 1008900880974118956) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 972852292208951304) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766245) (lf 95667712540696) (lf 11342766245) (lf 11342766245)) (node (lf 57729259986953) (lf 1008906378532192310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9932767252) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 734173611149213724) (lf 11745222791) (lf 11745222791)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 1044920334828765192) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 17181229094) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 524323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 131951999451166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 1044942876092203076) (lf 5973385289) (lf 5973385289)) (node (lf 140753864720572) (lf 7305793448880598712356) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 819734301314039824) (lf 303139) (lf 303139)) (node (lf 21475369020) (lf 11677466670) (lf 21475369020) (lf 21475369020)) (node (lf 1990887) (lf 90169349013516) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3309929) (lf 24740957888523) (lf 24740957888523)) (node (lf 15637881001) (lf 963853888912982040) (lf 15637881001) (lf 15637881001)) (node (lf 128107668906183) (lf 123151745384512) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 140749837598740) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724123619464) (lf 89620801388574) (lf 79724123619464) (lf 79724123619464)) (node (lf 16174653585) (lf 963856087936303132) (lf 16174653585) (lf 16174653585)) (node (lf 48933972254741) (lf 972862741193359374) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177961) (lf 130855037943876) (lf 16175177961) (lf 16175177961))) (node (node (lf 118209782145159) (lf 117653516222499) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 92364077531176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 8559919828922833928200) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 99517145063557) (lf 79170474967056) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 7305649320498383061004) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 3277173) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 711654508668895260) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 1080973869248577608) (lf 1925323) (lf 1925323)) (node (lf 1071986469458493610) (lf 134150485868566) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801155093) (lf 11275624488) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 774706002426953758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 11141341222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 16375513168) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261056275853246472) (lf 16107044931) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499755) (lf 11274977320) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 9127460872) (lf 1728715) (lf 1728715)) (node (lf 3457297) (lf 17181376592) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 1071984267011932264) (lf 90117)) (node (lf 119307280507017) (lf 7379382255796850196496) (lf 119307280507017) (lf 119307280507017)) (node (lf 516123) (lf 783720898263105580) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749))) (node (node (lf 22541666230281) (lf 3342661) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 1008885487811330064) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026930679425286276) (lf 12080119860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 9002749775282748817420) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907479523466) (lf 3506553) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926403915789) (lf 6641584557038233780252) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132727140421) (lf 123158724870216) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722466349) (lf 972878684648833046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363464594523139899412) (lf 8264925058224903012382) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 1269840) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 130856380121176) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1153040265016705092) (lf 1335443)) (node (lf 1302683) (lf 7379409277394614468624) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 11543248940) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 882780299124572168) (lf 1827031) (lf 1827031))) (node (node (lf 92919001325701) (lf 3244369) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 7895918115857467949080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 100060658925622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 127552879132686) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 783712102170083356) (lf 1433647) (lf 1433647)) (node (lf 130856783528134) (lf 131956428636256) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856929839) (lf 17181212708) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830433718291) (lf 12080021539) (lf 47830433718291) (lf 47830433718291)) (node (lf 6936804533563976614036) (lf 8265042151815214858270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106603593) (lf 882795697320525860) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716105818200) (lf 828753601907441700) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 1302559) (lf 774698306382430224) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 123156845821996) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668568) (lf 140746615816200) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 15637749927) (lf 100065759117336) (lf 15637749927) (lf 15637749927)) (node (lf 48933166948361) (lf 8855401025763917086774) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274537) (lf 135249863294996) (lf 7047274537) (lf 7047274537))) (node (node (lf 44531361898509) (lf 89620667170844) (lf 44531361898509) (lf 44531361898509)) (node (lf 131404458746023) (lf 1080949679992602652) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 10403020812) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792662171752) (lf 15570763880) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985504407) (lf 963880277192015939) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 8264925063722461151272) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 118755510911056) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 79169937997840) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9395896332) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154485291) (lf 10201235480) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 688192) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 1044916484390387732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 131953073684624) (lf 8855401011470265925660) (lf 131953073684624) (lf 131953073684624)) (node (lf 102762974708232082422267924) (lf 972862741596012564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679219) (lf 118760544075846) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026205551489900678) (lf 688195) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974313) (lf 900812289551695912) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007711) (lf 666607517010395144) (lf 1007711) (lf 1007711)) (node (lf 3326217) (lf 1044942878038360132) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 140753998643318) (lf 1106053)) (node (lf 119309428007061) (lf 83572547584016) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 810742495222071340) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 7969732104954111623176) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 117657408552976) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 8855337974269622157364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 140749837533196) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 11068532865973856059404) (lf 756690504942682140) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 131948912214092) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 9076843001849941131286) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 86321931657349) (lf 11544059948) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 98966650126366) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 15972810779) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 130857453863016) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1044943972181082182) (lf 1409359877)) (node (lf 10478020865789331144716) (lf 86871082516496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 53332555800657) (lf 9076680864566774104072) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 110511187435657) (lf 3473749) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 12214337590) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 17181032462) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 89620398735384) (lf 10671497359) (lf 10671497359)) (node (lf 61026049777679) (lf 7379508363183486566428) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 698140414741495816) (lf 130856783495310) (lf 130856783495310)) (node (lf 1648378493627318318) (lf 11140726822) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 47832447000599) (lf 963870381587218467) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 1008893184392658974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 101166211096614) (lf 6510288983) (lf 6510288983)) (node (lf 1007723) (lf 8560036937906308562980) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 783705505100316688) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 819750793988456494) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 12416524453) (lf 10201071640) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874249) (lf 109956263641152) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 8560027921910960783380) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1225023080250851340) (lf 1008895937198424092) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11745468561) (lf 8855337961075482624028) (lf 11745468561) (lf 11745468561)) (node (lf 1728595) (lf 972862741059141644) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 16510287990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782161559) (lf 5637767203) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 810740297540993064) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622395033) (lf 1098997066737025112) (lf 123709622395033) (lf 123709622395033)) (node (lf 3227907) (lf 8560262117887677497380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 9664200720) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 1008901980485746734) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3211631) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 8855446045267516456984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 15033172032) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 12349259798) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 756691603112132638) (lf 3691421747) (lf 3691421747)) (node (lf 52232775721031) (lf 738672804676984854) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443662515) (lf 134153707094086) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 14362001475) (lf 48929945346069) (lf 48929945346069)) (node (lf 833265998702641304) (lf 8855337967672552390696) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 7305586267904576503816) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 108863999836230) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 9002902928456405270596) (lf 1597573)) (node (lf 972878684850667668) (lf 702640711002193936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 7969741112153366380552) (lf 1810589) (lf 1810589))) (node (node (lf 84122371432583) (lf 3457353) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 6420169582758764707864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 1008905279020564532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 81373390077966) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 819734300642795536) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218155) (lf 92369446043676) (lf 15906218155) (lf 15906218155)) (node (lf 100344827939109294114947084) (lf 15033172044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 108862657576996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641530511650192507012) (lf 900815587818102830) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573461) (lf 900806791725056030) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 16509747227) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259766) (lf 135255768875116) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8560262136579375169606) (lf 2483134469)) (node (lf 85837127663780156267462668) (lf 756683907872915472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1080958476085723180) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 8560181037701221892104) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 94568200896536) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 109963377180726) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 12349243412) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 10200834072) (lf 11745222795) (lf 11745222795)) (node (lf 16040452267) (lf 98966515908636) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 101165472743432) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943791) (lf 130853024677926) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181778) (lf 10939433024) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424633159703) (lf 10603888670) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 130854233006190) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248919741) (lf 1044936279626416164) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 999903581552459918) (lf 810727103401459728) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028284) (lf 95662612414510) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 82472767504396) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 128105521160357) (lf 8265042148516679974936) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125765) (lf 13422362688) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 1062950677062189076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956877) (lf 756694358199435294) (lf 9731956877) (lf 9731956877)) (node (lf 16174669969) (lf 1008892084881031196) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 10403037198) (lf 14430134419) (lf 14430134419)) (node (lf 16175194345) (lf 118760409858116) (lf 16175194345) (lf 16175194345))) (node (node (lf 100615985488007) (lf 1335372) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 819747496258879528) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 76974940848136) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 1107986674543935526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 8265042144118633463824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 123156980039726) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 6125057699778824273932) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3375473) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 6641539521041959993372) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 13422395464) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 127553416003606) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 92369916100648) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 92369580261406) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 1044920335768289302) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 15570108496) (lf 2007157) (lf 2007157))) (node (node (lf 10330573011789929414664) (lf 15033983072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101716906541208) (lf 1008898681950797864) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827027) (lf 12349145096) (lf 1827027) (lf 1827027)) (node (lf 3326223) (lf 130854232637520) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1098986069003206724) (lf 1597575)) (node (lf 237595) (lf 8264843985735028801552) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 100067101294636) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1044936277747367944) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875314855) (lf 8264843990133075312664) (lf 127005875314855) (lf 127005875314855)) (node (lf 118210990497927) (lf 12080283700) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 12349194254) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448974183116652550) (lf 1080971122617221136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12684992653) (lf 7895981168451274506268) (lf 12684992653) (lf 12684992653)) (node (lf 16040681615) (lf 15033172052) (lf 16040681615) (lf 16040681615)) (node (lf 16175177901) (lf 129753378816036) (lf 16175177901) (lf 16175177901))) (node (node (lf 810733704834072708) (lf 11677491246) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 1008893184392560670) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 2097307) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913369) (lf 17181818990) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 1062977062656868432) (lf 4630814725)) (node (lf 990878240020267148) (lf 6641602564839673528336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 1080958476085788716) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 1044909887320621064) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 810731500105793560) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933703852101) (lf 12214435894) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 118757188632596) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 756694358065217564) (lf 11745353871) (lf 11745353871)) (node (lf 12819226767) (lf 900805692213428252) (lf 12819226767) (lf 12819226767)) (node (lf 62128917192777) (lf 1098963530357309448) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946281) (lf 13154844740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421443301523) (lf 1335360) (lf 87421443301523) (lf 87421443301523)) (node (lf 11437512780695877238806) (lf 774711499985092648) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973385241) (lf 1098986071620747332) (lf 5973385241) (lf 5973385241)) (node (lf 140753327849660) (lf 7969876235535350530084) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 4764803079) (lf 3408183) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 819734302656217104) (lf 319523) (lf 319523)) (node (lf 565315) (lf 900815588086579246) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 91268860657676) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3342697) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637749897) (lf 1008889885857775640) (lf 15637749897) (lf 15637749897)) (node (lf 119310502125705) (lf 622656) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789159081) (lf 7305793440084505690132) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 900806791724818462) (lf 1204243) (lf 1204243)) (node (lf 16174620817) (lf 1008892084881096732) (lf 16174620817) (lf 16174620817)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 134153572876356) (lf 17248952557) (lf 17248952557))) (node (node (lf 6715326495144419672198) (lf 117658683621460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 92364614402088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 78074452492296) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 8560262118987189125158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 1008885487811264528) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 900818886352961588) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 7969732107153134878732) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 8264852999531353325596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 13422461000) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 135249997512726) (lf 1941613) (lf 1941613))) (node (node (lf 29139004465157) (lf 783720904101576748) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 774706002963824670) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1507355) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662517) (lf 16509747280) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122774184073) (lf 16107724912) (lf 84122774184073) (lf 84122774184073)) (node (lf 499739) (lf 8855401018067335692328) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 118756383326216) (lf 1728667) (lf 1728667)) (node (lf 3490065) (lf 1044953873154637912) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 1099005864776204392) (lf 155655)) (node (lf 119309428007063) (lf 684626313834856464) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007679) (lf 7895990184446622285868) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 135249057988616) (lf 6510321741) (lf 6510321741))) (node (node (lf 40133852274697) (lf 3162439) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 1080943082922999824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 900818886621462580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 1153011673955860492) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907278172292) (lf 3539321) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11068316684945203691532) (lf 756690503600504860) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 131954818023496) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930162339885) (lf 140749837615126) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321931657363) (lf 1008913530458210348) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363716799950764785700) (lf 8855220868584682405918) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441649815) (lf 14496784472) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896951) (lf 135254426697816) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 9076843027138708570180) (lf 7158066364012550996100)) (node (lf 1269907) (lf 711647911062257680) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 900814488574951468) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370117) (lf 3375445) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486285992611741450374) (lf 86871619387416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 100061195796534) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 129751902421006) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365063) (lf 734172511369134104) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 8264925057125391384604) (lf 25841409253391) (lf 25841409253391)) (node (lf 122059348295822) (lf 698134917183275016) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856897071) (lf 12349390886) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044108140551) (lf 12080930868) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759972) (lf 109961766567966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 891802896575283236) (lf 5973401685) (lf 5973401685)) (node (lf 206716105719896) (lf 7231871364596804927524) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 10000375941) (lf 3375405) (lf 10000375941) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 8264916043329066860560) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 131952938975276) (lf 4228243487) (lf 4228243487)) (node (lf 140752589652184) (lf 8560262102494514708488) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 80396297311661228071944203) (lf 3473761) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716168335497) (lf 900803493190172696) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 117659958689846) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161893) (lf 17181081620) (lf 7584161893) (lf 7584161893))) (node (node (lf 44531361898505) (lf 89620667269148) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384938639) (lf 10469507100) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632368042000) (lf 9396248588) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1657386792662171728) (lf 15839199340) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171548823) (lf 13423108168) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 95668786282536) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 127553751547984) (lf 123709622509769) (lf 123709622509769)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 4764917767) (lf 4764917767)) (node (lf 1400995) (lf 79170474868752) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 963865983540887598) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 118756651761676) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888517) (lf 3309933) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251147) (lf 8265105198911463276568) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906121) (lf 1080981565829988416) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110232232) (lf 1153040261795479572) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14161191059) (lf 10603749406) (lf 14161191059) (lf 14161191059)) (node (lf 131953073651856) (lf 117658213859356) (lf 131953073651856) (lf 131953073651856)) (node (lf 102762974726248130400518164) (lf 1044920335634071572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896947) (lf 127556637229126) (lf 7986896947) (lf 7986896947))) (node (node (lf 7896026205551422750854) (lf 1597524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 900812290088566824) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 8559955857719852957704) (lf 778267) (lf 778267)) (node (lf 3457291) (lf 1098986073566904388) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 891820483728162884) (lf 1138821)) (node (lf 119309428007049) (lf 6198808649475800924176) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 810742496027377708) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 828753600028393480) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869319544422404) (lf 3293511) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724216359) (lf 123154966773776) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 109963242962996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 891789697402585100) (lf 16443547845) (lf 16443547845))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 11068532865973856010252) (lf 7895963154052764991516) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 688204) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749316948012) (lf 91270471270436) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 99516339658901) (lf 11543273516) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 819741998700740638) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068487) (lf 15973179502) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 135255500439656) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 1062958370958999622) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 6346436645261274316816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 94563637755948) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 1153029265873731592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 22542605918217) (lf 6641602569237720039448) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 900819986133090358) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 82473304375316) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 900803493190197272) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 810733699934355484) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770662473870) (lf 10402988040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194347) (lf 118758396592166) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836371475) (lf 12215148598) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 10603823134) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348761) (lf 1044926383417786406) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985325) (lf 882806693040783396) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13221666949) (lf 3506477) (lf 13221666949) (lf 13221666949)) (node (lf 855771350710796430) (lf 8264925050528321617936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015575691422) (lf 7379517380278345973806) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 11342749833) (lf 900803493458673688) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745161) (lf 109956800512064) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 101165002522644) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023080250851336) (lf 1080953531236483100) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174669997) (lf 109961632350236) (lf 16174669997) (lf 16174669997)) (node (lf 5839167571) (lf 1044920335097200652) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 2097336) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488019) (lf 123156241842252) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 98967321215016) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 1108013062084804712) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260675) (lf 101166210482214) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 900799095412162576) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 11677630510) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 123155503644696) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 16107044928) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 109412288176133265261412394) (lf 107762206408726) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1220629) (lf 92369916002344) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7379454321087469649950) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 135253218738246) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 14362894422) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717040857256) (lf 109962437656616) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810643) (lf 9076473698983914684424) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 118759604551760) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 972885277557784644) (lf 1138823)) (node (lf 7969822186296669536392) (lf 7379400270195359711248) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 98967589650476) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911))) (node (node (lf 92918464454791) (lf 3490121) (lf 92918464454791) (lf 92918464454791)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 12080218164) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 82472901722126) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 900809545336029200) (lf 25840603750411) (lf 25840603750411)) (node (lf 12684992677) (lf 6641602571436743295004) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114897932) (lf 16107044940) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726061) (lf 11006509092) (lf 15906726061) (lf 15906726061))) (node (node (lf 702645114753925252) (lf 95668450983982) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916265447589) (lf 86866519392286) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 16510050422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928128694) (lf 17181802604) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 1044953867785797712) (lf 4630618117)) (node (lf 103914386137229) (lf 7895963147455695224848) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548461) (lf 11543347244) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315920) (lf 8707754990291166740488) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454313395251101828) (lf 3490135) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333122667058085896) (lf 783709903683698712) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57730333745223) (lf 100061195894838) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (node (lf 12819226791) (lf 819740899189112860) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 882790748243132424) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 134151559610406) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 123156241842240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437260579116744491030) (lf 117658348077086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288981) (lf 107762542051396) (lf 6510288981) (lf 6510288981)) (node (lf 16443613373) (lf 1107986674409717796) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 8191210140077751713934) (lf 8264952072126085890064) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 1008901980485582894) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 6051207673089068548108) (lf 1876131) (lf 1876131))) (node (node (lf 24740152582155) (lf 3178857) (lf 24740152582155) (lf 24740152582155)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 5637767232) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1098979474081218580) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956873) (lf 774708756708950046) (lf 9731956873) (lf 9731956873)) (node (lf 11611218065) (lf 1080949679992700956) (lf 11611218065) (lf 11611218065)) (node (lf 1089988771729391762) (lf 738675560569667598) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248952559) (lf 127556503011396) (lf 17248952559) (lf 17248952559))) (node (node (lf 118208171532423) (lf 622659) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968320663) (lf 100066832859176) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866572952) (lf 828739306377019400) (lf 123159866572952) (lf 123159866572952)) (node (lf 3449251) (lf 140749837746214) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 8855337954478412857360) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 131953073193006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 828752500785184780) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 711654507326717980) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 963880277192114248) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 129752439291926) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 1008898686447255592) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 774706001621647390) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1107970730551590934) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 15838576720) (lf 7852679253) (lf 7852679253))) (node (node (lf 1261056275853262868) (lf 16107044899) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 516157) (lf 11274911784) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 107761266884616) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 134152767570000) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1107993268392165444) (lf 1204363)) (node (lf 253979) (lf 85771570872336) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 94563100786732) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101321431) (lf 1062950676256882696) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261111943) (lf 3490125) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617059360903) (lf 8855139800492854706200) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 117659824472116) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 108861181181966) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879765196806) (lf 9663963152) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15906218125) (lf 8264916049926136627228) (lf 15906218125) (lf 15906218125)) (node (lf 14966907023) (lf 16107044948) (lf 14966907023) (lf 14966907023)) (node (lf 15906676909) (lf 130852890460196) (lf 15906676909) (lf 15906676909))) (node (node (lf 810733705035423876) (lf 98966985769012) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025317) (lf 1080950779504230430) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 2097275) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986815065) (lf 135256305746036) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 1108013059601662032) (lf 9463472261)) (node (lf 990895282651873428) (lf 774698305040252944) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 11543412780) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095064) (lf 1062924286098538504) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 128104447402149) (lf 7379508360984463310872) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 1008906378532257846) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 127553281785876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 774708756574732316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16040583343) (lf 85767007764508) (lf 16040583343) (lf 16040583343)) (node (lf 53331750363153) (lf 1107970729612066824) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 13289062470) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615582834835) (lf 548928) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503480342) (lf 7895981175048344272936) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 1107993270875504708) (lf 6510288969) (lf 6510288969)) (node (lf 134156258083004) (lf 8560172045895129923620) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 8264961079325340647440) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7896107279136445759534) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 12349177868) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674763) (lf 3359083) (lf 42334217674763) (lf 42334217674763)) (node (lf 128105521160329) (lf 10201169944) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147913) (lf 117653516222528) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 882786896194338836) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 1543675923) (lf 1543675923)) (node (lf 95669055717520) (lf 1080949679992766492) (lf 95669055717520) (lf 95669055717520)) (node (lf 102762974726248130400632900) (lf 1098963530759962638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 135253084520516) (lf 17248952553) (lf 17248952553))) (node (node (lf 7895918115861830975622) (lf 117653516222531) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 1008898681950699560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007709) (lf 81372987424776) (lf 1007709) (lf 1007709)) (node (lf 3178761) (lf 9076770953051996094502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 1080943082922934288) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 98961147297844) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 8560027917512914272268) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964965) (lf 8855148809891132719132) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 8265105225299742343240) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712141) (lf 17181098006) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190509573) (lf 94568939257900) (lf 46731190509573) (lf 46731190509573)) (node (lf 29140480991253) (lf 8264916051025648255006) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 1507483) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 2097232) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462613) (lf 5756068777307456864272) (lf 101715094462613) (lf 101715094462613)) (node (lf 1007677) (lf 117659019165736) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 127552476479496) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 1108004267937939544) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155659) (lf 3211543) (lf 1071986466035187820) (lf 155659)) (node (lf 101715094446217) (lf 7895891089861657165840) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 17180983304) (lf 6510321693) (lf 6510321693))) (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 9664364560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125357547602052) (lf 900818887158333492) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 1044936278015803404) (lf 16443613413) (lf 16443613413))) (node (node (lf 774704907479523460) (lf 3187075) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068532865973856059428) (lf 7379454319987958022172) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 117653516222540) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429734148749317144652) (lf 9076680872263355498518) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 99516071190675) (lf 1080958479508570156) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716799950764785684) (lf 95668115193886) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415255) (lf 15570526312) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 17181638744) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1153049061109858372) (lf 1089541)) (node (lf 1269899) (lf 711647911599128592) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 900814489111822380) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 8560172030501967134728) (lf 1826975) (lf 1826975))) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486322021408760414342) (lf 6641584554839210524696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 1008906378532094006) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 130851414065166) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 756694357796782104) (lf 9731956871) (lf 9731956871)) (node (lf 61026049810471) (lf 95667980976156) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855441318030) (lf 698136016694919176) (lf 130855441318030) (lf 130855441318030)) (node (lf 1648379043718709350) (lf 107763280150566) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 30238650343447) (lf 12080144436) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759956) (lf 86867056361502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603545) (lf 1044925283906158628) (lf 48934106603545) (lf 48934106603545)) (node (lf 206715971502168) (lf 7305658340891777351716) (lf 206715971502168) (lf 206715971502168)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 11074117765) (lf 11074117765)) (node (lf 10551960982613777399830) (lf 94567664025616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 8264952088618760306734) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 8707908112678497615880) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 83568521379864) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333810761) (lf 123157516910646) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 7231862348601457147924) (lf 7584161865) (lf 7584161865))) (node (node (lf 44531361882121) (lf 107212853313564) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 900805692481929244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226405969936) (lf 882790748511567884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1657386792662138960) (lf 15973417070) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 100615582834823) (lf 13422362691) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 810740296198815784) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509721) (lf 1044953871208480856) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195139) (lf 9002902910864219226148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 963849490866372624) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 1008901980485681198) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 127552744914956) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932933) (lf 3342701) (lf 42333143932933) (lf 42333143932933)) (node (lf 7181017131) (lf 8855401009271242670104) (lf 7181017131) (lf 7181017131)) (node (lf 1044953874296258756) (lf 14362001472) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992018976014504) (lf 90170020102166) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013723795) (lf 13087522846) (lf 12013723795) (lf 12013723795)) (node (lf 131952939434128) (lf 123155772080156) (lf 131952939434128) (lf 131952939434128)) (node (lf 1761367) (lf 1107970730417373204) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 129755660517446) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 14362001443) (lf 1253401) (lf 1253401)) (node (lf 101717107875993) (lf 7896107275837910876200) (lf 101717107875993) (lf 101717107875993)) (node (lf 680011) (lf 82472499068936) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 1107993272821661764) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 7969885260326791331908) (lf 1204357)) (node (lf 828746454143238280) (lf 6346382602065745772560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 810742496564248620) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 7305658325498614562824) (lf 1843421) (lf 1843421))) (node (node (lf 79791760605869320014209030) (lf 3342663) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88858040197222780681601030) (lf 131951059927056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736542807803314182) (lf 98961684267060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 972854491232206860) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 98966985793588) (lf 17043571204103) (lf 17043571204103)) (node (lf 11611234469) (lf 8264898035527627112476) (lf 11611234469) (lf 11611234469)) (node (lf 100344237589254090412032012) (lf 1008923970718318668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429734148748914294828) (lf 12349374500) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 99516071190661) (lf 819750800632234030) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025331) (lf 8264961087021922041886) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609976533143) (lf 15972917358) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 17181769832) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 1098987168514834502) (lf 4630585349)) (node (lf 10478164998020038606868) (lf 7379454313390888255504) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 963864884029259820) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 891787498379329544) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 7895981166252251250712) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852103) (lf 8265042165009354391606) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 89620398899224) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452199) (lf 8264952078723155656732) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 127554489745446) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 963857187447930910) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 1071947981182058534) (lf 5973401673) (lf 5973401673)) (node (lf 17248985309) (lf 891813892295540772) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 999886538786652302) (lf 95667175669776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223028284) (lf 8264961095818015064110) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 6051198665889813790732) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 15637749925) (lf 900803493995544600) (lf 15637749925) (lf 15637749925)) (node (lf 99135754527527676485877828) (lf 963880277192015936) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 972878684514615316) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1225023080250834952) (lf 10940022812) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11745435793) (lf 85767544733724) (lf 11745435793) (lf 11745435793)) (node (lf 5704933395) (lf 1107970729880502284) (lf 5704933395) (lf 5704933395)) (node (lf 16175194349) (lf 108864805060676) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532435) (lf 131952334995532) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 819747495453573160) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687640) (lf 1099009161364930670) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293443) (lf 972878685722574886) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 900799095949033488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 8855401021365870575662) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720907) (lf 3285391) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611234443) (lf 131951596797976) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 109956800544840) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 108861718052886) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 900812295390167080) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 756691603917439006) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 738672810515529750) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 17181491270) (lf 16309182643) (lf 16309182643))) (node (node (lf 48929945329673) (lf 15033720928) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 92364614500392) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 90169080578056) (lf 1810635) (lf 1810635)) (node (lf 3211535) (lf 127555697705040) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1044942872669454404) (lf 1204359)) (node (lf 972878684850667656) (lf 702640711807500304) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 819749695282135084) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 101164197216264) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499207) (lf 3391821) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059377319) (lf 702645110390882328) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 1008905279020630068) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 90169483231246) (lf 7986815079) (lf 7986815079))) (node (node (lf 25840603750407) (lf 107212048007184) (lf 25840603750407) (lf 25840603750407)) (node (lf 11611185293) (lf 774704902915325980) (lf 11611185293) (lf 11611185293)) (node (lf 16040681671) (lf 1008923970718318676) (lf 16040681671) (lf 16040681671)) (node (lf 16175177957) (lf 118758262374436) (lf 16175177957) (lf 16175177957))) (node (node (lf 810733705035423890) (lf 1080959579020197934) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103916265447573) (lf 86867056263198) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 16509788278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805122822326) (lf 134156391448686) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483200005) (lf 3227943) (lf 1062968266563715152) (lf 2483200005)) (node (lf 121506572181645) (lf 8264898028930557345808) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548445) (lf 963864884029325356) (lf 1548445) (lf 1548445)) (node (lf 1585320401323098192) (lf 9002902895471056437256) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1333122667058069512) (lf 8264925054926368129048) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 48933166964745) (lf 963870381587398710) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 108861583835156) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 10201096216) (lf 10671480967) (lf 10671480967)) (node (lf 11745419407) (lf 8264961085922410414108) (lf 11745419407) (lf 11745419407)) (node (lf 53331750395921) (lf 972862740790706184) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080995317913796782) (lf 135251071254566) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517546408279848181766) (lf 131952334995520) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 123155906297886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 972885282054144068) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753864851644) (lf 140749837729828) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1543577607) (lf 3522869) (lf 1543577607) (lf 1543577607)) (node (lf 1335331) (lf 98965710602256) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 1080959575597252654) (lf 21475369022) (lf 21475369022)) (node (lf 1925351) (lf 675616915288408076) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626571) (lf 3211625) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416524425) (lf 83568521478168) (lf 12416524425) (lf 12416524425)) (node (lf 110514274869385) (lf 117653516156992) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 1107986673335975956) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940489) (lf 783715955963707422) (lf 9731940489) (lf 9731940489)) (node (lf 16174653609) (lf 10469605404) (lf 16174653609) (lf 16174653609)) (node (lf 64327403610181) (lf 882790748645785614) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 129755526299716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 1597516) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 900812289283194920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7305541231908302716936) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 882796791798988838) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 99517413531813) (lf 109960827043856) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 711654508132024348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 1008916274136907848) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 130851950936086) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190542357) (lf 1080956280485314600) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308920467) (lf 7379472335485979164702) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 11007123492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 15972810832) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056275853262856) (lf 16107462768) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 499763) (lf 1008898681950863400) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 108860778528776) (lf 1826971) (lf 1826971)) (node (lf 3440913) (lf 135252279214160) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 140750642348100) (lf 1335435)) (node (lf 221195) (lf 6641539514444890226704) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 94563637657644) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 140749837500424) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432581) (lf 3178833) (lf 84122371432581) (lf 84122371432581)) (node (lf 127005875298439) (lf 85772107743256) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430036103) (lf 123157382692916) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 9530114062) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448981879698046982) (lf 10939924496) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739076749) (lf 8855211860285916020764) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 123159664394326) (lf 16040648847) (lf 16040648847)) (node (lf 1080994218402152620) (lf 134151425392676) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 98966985932852) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 10603724830) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 747687708499165220) (lf 1777753) (lf 1777753)) (node (lf 7852597337) (lf 17181868148) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 140753058463824) (lf 10000343173)) (node (lf 990895282651873420) (lf 7379472327789397770256) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 8855401020266358947884) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 1098953083654373384) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 12416524455) (lf 810731500911099928) (lf 12416524455) (lf 12416524455)) (node (lf 44535120437257) (lf 12214501430) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 129752305074196) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 783715955829489692) (lf 1187857) (lf 1187857)) (node (lf 16040452239) (lf 85767544635420) (lf 16040452239) (lf 16040452239)) (node (lf 62127843385361) (lf 140747891343368) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 1507408) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118207768879251) (lf 1597504) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287234073) (lf 1044943975603830854) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952545) (lf 8707745998485074772004) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3178861) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 963853888913047576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906181) (lf 123151745450048) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461608) (lf 8560172037099036901396) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3422724115) (lf 89620801486878) (lf 3422724115) (lf 3422724115)) (node (lf 131953073684648) (lf 10469670940) (lf 131953073684648) (lf 131953073684648)) (node (lf 102762089264516544363790356) (lf 10403086356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 17181474884) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026205551489900690) (lf 123156241842260) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 1080956277062369320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 7231790284410349322248) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 107764488208452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 9664299024) (lf 125906229436549) (lf 125906229436549)) (node (lf 125357748953282) (lf 98961684168756) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906709733) (lf 8707601870102859120652) (lf 15906709733) (lf 15906709733))) (node (node (lf 702640716170477700) (lf 3424633) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538124849165) (lf 86871887822876) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 8855401035659521736776) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 7305658333195195957270) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46732801187861) (lf 900814488306475052) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748119) (lf 1507451) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 127557845188696) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119307280507029) (lf 6420151563962208682000) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 123156577386536) (lf 516147) (lf 516147)) (node (lf 999920077649821850) (lf 129751499767816) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178773) (lf 140751985377368) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462630790bca30f016c247516780b6459a8c2c76b0839460e16187590dbd42fe26a86e0919f2424467864a8f6b1c7c3da90bea303098c153517fa1d202228bec39f0efd45a644390f8812345a4044408f811e0004048517b89aa1b728bcc3cb054d45de22d802f08f145ae231916a8b1f163c2ff51758ea61b92874d0e910f545ce0179150a2e3096c35283b3052545ae026916aa2df1abc161875d0dbd45b612d86a7052542ae35790aaa2d7137c24251698fc621a444790f8a2cf1174351856d0921459619c90a8a2c7083416b80b8a2c30ebc1f8431b86360c4420e515fa12a221a8aec00b002e456e1cf81988f8b1f1443c51598d6223d48abc65f0e6d455618e8100a2a7432c46a515188b619e42ab8478a1b71174445848c8b37119426b90da8b3316642f9859aa29f1d9c3468668a29b156423c514b8baa12542e751498d1a4372830c46320c106c622e8491036244dc44551478d4615d4248514591b202343f0c8bd0fc1450e101806b016d0f7e35b806f09450f761ee841307bd450601e81510f2d44fe34086e2906f20dc3f8c8fb0fe144f62c284a283b7003c00581daa277002c0ee51398cce196419b8073054944de4778808875b0b7427280b887530eb420683a8a26b188c24a8592a12701ec8495133838a18942cb51318c3e1902897c03d0162005408041e39d6607bc7a041df83c6005c0ef512d9be63d0c1598f0ea257377470183811bdd44a613080470501449e21f86192165449630787bf0c81212e47b884aa24714ac29180cf027944863488288a23f1bbc39b511d818e03f2129c41108161884129511b8262009288cc3c707821072154c44908960aa288bc44707ad44563338024a22705840ee51118c9a3fce32787369fe33fbc7f9873b1fe1236e43488daa21f1f1446a427184b200cc1818270a21b05840cc510b818e04f23cbc0c702011e563ca86590f2d41ee111907b0bfd442613191078d720aa2322c5eb0bde148a128c62704a1190e32285eb0c852176480885ca20b1e2c561510388c61a34243509b8896426a11fc221047d4406310863ca1ff031c07f50fd844e088407f50fb84ca0bbc01250e39a761e6c69b488580b6438a3e2c7c5110a123a87cc6a7091f1174247447f88c611fa87bc33d0e6d43d622e8067092143ce30f87c091f323bc47c50f186da1072877c8330fb915fe0b4857f0aa943b630f8524a1d70b1435a806d054943a648487dea1cf20cc46a50e5a196227a871c45d091e022c870c88521bf241c3ee48a9920222a286ec46309c2436e0218484a1b31aa436f50d78012209c48387c2a1ab09644408274a1a710f422850d1918218c2867c6cd17bd4336212845291ff1e8c3eac7d511fd11de22d84769ca300cc01d8e508917117424550cb920e2212864c25904e1431e24c84eaa18b36546c2879d1b0d430e22d8671097a11da860c7e9105542fe189841ca17b187c31e47698ed217fa85dc2ed019a04f2083c1610329040e081800d020d42e629b814aa0c7112483150b3a16618c285bc21d0886069c12350b58c6642ce22a85db918e2324439451584460942288c5110bb61452459c6030b6618b2168c57b116620820cec7b90f761d9c3438668832f065c007819c81770984020868f073a0b4414340b98176002c05c50b180d602e23e4c04d09011f1e00487c90f8d2036480880ca15f1a0c23f50ab84c60f2416382a69d3b015c02c805b00aa014c8558e9d1dde3ca419b82631e7a0afc1e482a0a15b19cc13850ab828e015c778814700b2014c79586bb1e7e098c15f83c9054d42a613186af05860a92853c37508393fb67f68fef0f3a3fda400c9091001429648388e8a1471a44027848290532424414483182c610723e9c7d310610cd601280d1844e0342197c335065e10723edc8250c661f6c465509d803a079240ed09d1039428635c82a6a13f098c154504f8c22413a84ec90d117d426e31382230276094a84cc2630d760aa23f4c8fb0fd121fe43f880391de200a471c8fb11c5215e3ed8856a12f183c21887baa12b242443d50938d760a9a458c90d116122d640988c0908f242c42348b38faa22ca42fc8b51192217a846c2212119220644088bd105d424642a890110294236309908ca11f21ec48488d6a11b10dc11f508b8d561b72373c64d0f251b96372864d0dcd42261358f0e91eb1ac43c947d78fae23d2843c419068d421613282670839420e3648746a10310ec833507f8fae1fe40a5507d90da204e48588128ff721cc0a587d98fb21fea83dc16904a141e61c3907790da214e4858852a0eb119c23485fea0e716942a68560a0e30db4837c2ed085a1072836c42f20d7063411e5069847e08ec2178198989b10f421d8c4ca0cf0dac1dc506587ce085a831c22303860942830c68d0909417e4138833920e20ca43ac7db10e923363e288cd0c95214647b8850909f2434427505d82c2009282dc22304a5416613c82dea0af087421f8455049241564359053921a2072828c64b11aa241c466504f886608fa826c43d1033109410d845501be21cc11887d91031412e10d80df0462052c3fac81312161fd222cc65f0c9e10dc309823d0f7a06343bf423d844208f222bc45907ea115a824c21b0c0e10941175047843a186421f82468c6f02bc10c46358c6e175c31a50458876115a821c4f90a45) (ReplayFast.packedGroup 6 0x3c021803d246648de101809f246e48e674b81431cb148de538890714e629bc2d08f16a46b4894007806b2096164410082031f6948ce0358fbd209648c610082031f613eb684792289ceb3eb42838e74a437486c7e284bd1f713ef626384bb1f7948be91486710072235c84a8478a45b16ac2e08ad0a45713ec29452298ce21b3a913c6b3094548960359223016e0804787522385ae3c3a910cf191e2e1e74790521f9e32131c78b4fb59f623ed43ce8fb2a43b141c861521b8962129c7de52198a0e11d290bd18d21f148563448484a427058482552118be617e4292520f9e2e12bc789520d8eaa0d7a905c40b07b148160778024a3ef058488981e1089247ae310905aa3a31844217823ea363184411d4837823620dc148518d911e20ec14851838ea21b928add0bd0c3e47ea8a7c527229b0ce48a3c6b5054942b68568fc3094e3eea856c4bb095e3ee2834c8030011412e0ee81e108922436313905a92171aec25149098d5a128a483d0bd0c3e47aa3dac6870f6924060f5918c82d341d40b448fb857e47420d8c065036123de110906891bb10ac82548d3807a4812468c06923ed2326105915a918f1aa48d848bd8cfe460a45dc463229d22e622e9146915b1d5487b48a384b242b2117c21b045d091610e824484930874124426f84b209ba13ac25904e909b612c826c84e709641394231843608c2119c21b046508ae10d822a845b086c116447388b611ca23ac45b08e911ee22d847a848f0874123429584b60a52147c25b051d124622e84908523096c148449388ba124a43bc4c12299218643b8860904b21dc412481b90ee206a3fec8770ff9227646488c691372324456489591922272434c8c91129203e464880e85d721a417547d190d21f423f9c8690fe51f8e43487e28f9f22f43e7488d917a22323f5c8bd0fd5031647b80c4912f23dc44d489391ee224a420c8f710811fe647b87f890ab240442a483f920220fa3f2c90b0fc91f3648587cc90cf242c44b46ed921a1bb22f4c90d0bd12166486885890cb23ec45147e792121f9a3e1c9070f851bb646e86ec8c97234c325484391a2192a2f4c8b90bd11f9645d85e88813219c20447cd90ca1022175c84305d503163f280c480131f3400447cb8f9600223e1c7c300111f3e3e780088fa31f4400450df80c2437a8aec20b22b945b63089100875b08341d6516780ce45b21efc46507bd448625b91668553098c15450eb84c244822bfc26321d509c633b827088d311a42bf50f980ce43e2728c0371ca11f2623187c8a15f118c857504f8442413a0b5c22502d50bde13282f6854b098c15242a384c60a8a11cc221047108ee110823a84830884120428984c20a22143c261050d0a0e1308282850b098414242a184c60a82240c4630901121e231848689471194251437984ce0de22aac4690aa90a061308280849f088c127425584460952126c22304990f5603b83d48b231adc2c850ab80ee42aa8bdc07322f5426603d9098a147118c8515209804a196c15250b185820554858520783760092902c2d72407055c0585201824200928ffc2c5237147f6036826305820cdc15251fb8bde14a28fcc68d0b3547de16b8155016147d60aa813ca3e705548b1514d807245328f8c193003a03f28f7c4db08ca160c1ef51ed8bd647ae2f78524a0e31a2424143438c42174a1a0c44720e10a9e162806d04c643ac35a834106860a9a8f4c37b0331479e03682c522f120ee434883aa3cb0b5c1f951e3817e0462153c2a723c30efc20e51df827a0d748858365019a47763ad8320a3b71ac43c850e7a1ce1b3a8ecc04309c2450a887c6ef2085428634c910e87ab098c1ea90a0a2a7454c36751d78f8e221a8eac5f90b39474e3118596a3a3098c15382a5077e0cba8bcc26322f1473e2ae91cd9182229e48588a6a29b116c338914ca3970afc8dc51c9a0fa113a8ddc45d237505a63b485ff02d21552849c1650bfd1ec6131807b0d760afc84982a5077e1ec4197447988b611e2149c25b0525471e218841ca38b0afc1e483f0a3870504045510780ee098c1ea9106a3831a6424751b984c646e28dfc02b03de02328dec133004946ee2b78490a3730f2484951798d7245e246dc7e311b61b3a8dbd0e9011946ae0ae81eb0369163610391aa8b1316342c4513d80f244f28dac51d0bfd164623280790b22128a8d8c2db236145d616d9174a367001c08d51b18ea61b82470c90911c114ae3a985278a4e17d429551af848607723f6c9070fd923b647d88ec879b08141e651ad841246ae01f80b6a2d71a0c8b54863921a218c20451a983ce1742477c6ad11dd469e0ae81eb0ab200e40c151a58cae1b7a8d1c31b02b10f0612d83af07820a54191835ca3431d9c3c8518fa31e437a8cfd19b0111467633f86ef0e961c7a323c647091d466e3f18869111e123622e848ca33310c41d15197807e02ca8cac2632125464e0fd80b6890b118c2425191891e463e08d87f1111145a635586de90f721ec484806722d1463601c855902ba11e40da8879100b241c402448388c6012424143cd8b0e0f340ef4397871e0cc420e438d872e0e3420e43c187820f1c18d425184a2442a8c5c15d036944f6356846509b244f28bdc3372151436e32d865d004923be341917a8b1316242ff4809901223bc86d50df8d3e123a474d0df11d1)) (q (ReplayFast.packedGroup 6 0x1c26e8f1888e7000c1e0cf0f0f3a479c79041b989b63c5a0d8c6a90cfe1d2c36f40039d2e000c786415b8b5616d45404003800e000c2728f170782001c2528f1502b643e444390950006138c91181b102ae06e42da8f111cb200d490c41b9827e43e4447883b111221943f886a700be3ee42a487391cea06e428385051cfe19fc86c8e810656458414a41b980be39dc05f850902363efc195867f21b23f020d8c3c1000e12940ad90f9110e425400184e309ba13949118bd11e1e06e47888ee7248e06c475785691e421aac2958f1509fa16ec36f866b0cfe11cc2828f1a8ad31e6c78f8503873e0fca27ecae7120e150457241b18d4e117402f825b02ba07ac0d841b997a2001c27184dd09ca1afc252807f03723c421e0c0070006139478b80070156079c252815b21f2221c353845d00be096c00184e309ba139435f922300fe3c3c10082071e2206e47578ee7248e05740d8c0390f8e042c0d841b9837216ac41f41b99e2a3ee4519850309fa0adc41e81b90ade15ac2b48d6b1ade17a20dcc9071511056e003800309ba3c4a001d2230372000c0ad87c51e1a3c5c78c800709c2129478a90f9110e425478883430782055c72c43c1800e129478a90f9110e4254030888f1076138478883430d4e11747878a35007e02c48ae8d771cb23c7c3cc83c11e4128d678a909524923abc01c90c30a0a3b224e1c50521851f169268f1682b7001c0ad84db1e25056e0dc8f168233493c2a340038372488c00384a51e2a01ac9188ba12472270c0308a3500063eac3e28e728007001c244846b09ce018478a845d00d62e8491c84a504b61a9c87c88871112223c84a87f1107633f40ad867116da046400190c308f2141473f85cf23ee393c2ad8e850f5a3a0a51aca351f5213847d24a3580c211740358ba1094a096c35390f9110e222444787f1107633f451a84e11cee056c8f14a3594ce3ec24e1c9c31f4e136c7d449c392b648c4035825b00be270c26d8c5d1f89270e02f825b1f962db473d495b92b6136c568495b9f86135c7dd41b98372270c003859f08d6139c78c879f0f3a3c844ad8f1e946728d42d28a328373122478c879d0f3e06e429349c39e22001c26b8fc50f3a1e7c4e18fc89f7343e487285449d971d4c86c44758ab211d2764cf1b1d8f0c748974e7d8cfe1b7a5e8c06b17a10f061e083f082b7425402f825b048607740ef911302b60ebc14a81150f8e39f473b80391c9d39f61a180311d8d39e63aa836498bb2db473c4a6780d608044698e7b017e046412181dd2226056c62e8ec8907f28d453382b7107e3956437845699fb01ac5d08e7d017e046412181dd2226056c7658c5d80621f420dccf2103723c7a5b6c45b017e0d0c01a8b6d10f12f4691a80b0974300f49014b6d8fda1f0c08c815b235d2b462708fb893873f1c0dc852692b71adc8d0492d891e1cfc8a945d391aa15fe86590f8800f001c036857f1216453a2bfc2c1000d0d0e01a921c83731d9c8ed41a38cf211e2003c007247e317208ec1ab0921001e74b8f0d1e2a0d0c2bf8cfd0346488c05c813f12b624b40ab8f130ba6017487c888911161fc489b89c30232047400380bf051a06e42e88e54938733f478a90f91112219478c81a91cb2149c364854719fe14243a78f1a8ba72b442b78f191e1a3c5c87c88890ba6219436486290a91256e1a18ee6834733f42bf83431e2a01bc9139223017202dc09f8027008600f401f81a2925b2f4492f8b6c834748cc773805d125a270c5d0895d0346256c05f8e589387017478c8f0d034206a472c8f1104b6270c05f923c925b01744968f0d1cb23c7492480bf06561fbe3f7811a96db2aa45f381a916d92f465548be703562f42910c40b07c11f2e3e5811aa43f010c91b520f8e62149a67ec57f0ba233f28bac6ab0dc533f678a920f00de242490f457fa49a15fa62ed1750a4d29c603682c1016915fe74b9221248a15fc1a181571e2a149c483923314e24974089924718ba33f4398854119fd497e224824ca4bb491c5d05221a49a488292dc52924b3032c07f525386de05aa910c06f12120f7c91052459e2a494c92252578ea21b7292ac6ab2341494e2bf803d090149461b9816a8aff15fc926c20d1e1d48f691e921c92b704644ad87caa48b491478984a71e21491603789091e2212f478c47cb8fe21f2a2bfc57f1d2d42b68af84909f7b17d431e457f9e2a15fc91f92431f7a0d0c92686811e2e3c4c7888f1f248a155c67a47c5806a487434c87c49f6b0b04036914c8aff15fc1038f0e8aff0d0c9218fb504260d0c29390ad067215fa927c86510f93ed6921834300de0f7c48590ad040e3ed2856cee71e2e017478c8eaf1e223964786887702ba00c422d80bf04b648f27ded0ad00de24247de8fbb097a3f2a926d23f118d0cd612785f30669395672a856f1cf5492e310824ea493017c12d8eaf1cb23b9c0ae8031017e1f1a538ca71248f3c4c922cf170ade3b9a921c043090149063ae86e4a47f01bc484523b8d52149a91bc68309090cd6126824f082610542fa816b0669231e4638526a467189c12752258a0e11da323c64708ed0d0e91d834300d648cc4849225007a48dc78a434380d648cc48492250086003c78a90ad040607740f084490686416a91ec7c310f148ce919923b80d6489491ac00f209548ce91a8f15244a) (ReplayFast.packedGroup 6 0x1c5c3de53078892070c12653058c4a071412753038c4a071428a53018892074c12652ff8c0e409a97ec607204e4bee45a8630a5f3181c81388b50c654bde31a814b0ffb1ff446552f58bf217d42cb52f384920c3640e863086130c341fc8308a3ab188c8ea852ca04f10ac06f8230a03f18645cf4e49897e12f47244e2da03e38b42659026a5e3049c24f8526a0a3414436752ef8b021492976c4370f714bae2a685a70ac14ad630992b4a5bf184c96f52e988464ada973c61320d94b3621792cca5cb1da42aa52e38392085a970c61120d94b7e21b823ca54f183c95352dd8d720a8a96dc55302d54b6603982a0a5af0b8c38180e906154b563079130a5a7164448583d890af215c3d352d1884e09ac1c452cf89f60342966c18d04714b2e3458284a47b1a1c91e871ea2af19648ab52c98c2242f2963c70319e54b1603b82a0a5871a2c14152c18c2244c295fc5130bc218b21c2c40707094af63588736a5771a3c34587bca57316d42b052b785c60c2a95ac4370f7521563bb845188464aa4436845108020ffc185838710aa2122954c84710a64aa2959c45107fe0e1a958c731025a14a2957c16d0abd4ab62508526a557187432052a98616101c1c352a78f7e44c242bc85712094a964548560a53b13ec94e4719853a445a389c7190e2619a2951c43301f208e40c2818b24ce17bc049802521f60554068528f886a4a3a94fc0f7253d4a8613b83a2a53f03c4012529d82460342840c8590f16420294dc857115d4a66308904f047a0114079818500494a5e42e8820a51f183c94752958d6a0a8a949c61104794a36219928c92071534305877702fe1e9c2b0889b1205206e40d88aea52321d4482528f8f7e49e2946c61124cd4a2e2da8b48a5131b243a45287a11a184c18e87baa50b09dc1d2528381f24232940c7770f4549fe24e8668876f0a341db527d81f208e293dc5c7217949e638d87baa4ef1884831526b889649aa93ac5ab0c6949ce3b4877ea4e305d411741db83b6450a937c1ab077149b61b58862912f225c2874233884e1824074817f046549ae09491eaa4d31abc1514897912e205a933c0f9047d4996409880aa173012c1404eff8c2208fa707c0e30226092485c87f9104537ae22391e1068d37a677f8deb00ce01946f44deb9dfe383c0318dea9dff015c02c805b1dfd498e02c84b70d4e02348708490a4c307ec889525d80820a1292bd23f09ba072c05b523f89ba48fa85fc683217d49360b081ff008a066211bc0450336088411b85fea0bb01c482e51c78efe0db48e34e9d82c60de21a2c07306891026339802d0fbe1f744148833114609cc41f842705c61022428c6250a29023e0468e9d011d102634d8059107e0a4c1b58441065a21442045249910a48c629c9230a36f46dc8a8524789be12120d1c55b0345491609f88848ad701cc2b5523d8cbe1dfa91cc02b0986174a91ac047050948c643d8476a44b1364372518d80964632432c67d10c9488e3b583789ad71a440278d6aa43b012c34783a1050d48660248480a4071a440278486a40321b422951f785ee10728f3c02f0119478e32f864f0efd470e01480552385476e165839d050d475e0148695028e46ee39f88db91b6022a2c0c5810afa17fa496c69512590af602782bca36b01348304d6f89aa121215ec2bd1add46be28c91b4a31b0b4c342839b050d458634086dca2a719f423b514f8cfa48928a3c69f0052051c44250ef8d5a1b82861c36d07b541a60b085149f931a841484fc78afe1f727e2c68309be1b8a7e1c07b11f53f063508059028a0cac04590ef05213efe35684d90dc53eee7d888fb0c9a0a1c142838b061e0cbc20e83c305413ec618a839505013ebe35d82a49f5b0c3c20e4fab80aa437c87080889f4f01b405b4fa588ee423c3674ee78d1e0a1a764ca6711ad3a1634284dd0d5a1b8a741c1bf02d53a060358201016d39fe16a804100da35ba73dc685050939de341859a9ceb17cc31e4e7391061f4c13945d38ab211e22c7c5d30d9d162e2c5858e9c9f46342484da58d52495a440c67d2192220423c4d6f8d5e1a146b5d181054a0a1c1a0828499fb1a441424c5d9f6a149a5e8c31705092db6035820101612b9e22e91d70a8d2b460208280951300e422d815d20d2469a540c06d058202c2533c82904e528d603784dd016928ce313851492b7010c27180b4913f00ec33986cf11ae20a486482f92281219601d91e904e520fe34d82b105210df63ef87dd105220cc13990c905220a4c213837d05c611043e6885b077120f631487c08fe3016415891be88eb00e423a47c58d7604b41524345868a1ad484f464782c24804889456b868a451a2b4cfad0685152622483da8a8f01948dd400380063a5a27ec6f309f911ce01a850708e514ae31887e5118111ce2a388a1113e4254865864687830db41d141b98d720a92003c2f50cd1000e00180071e2a06e478791e71e420f042728f170f363c7c791868122dd0f0603084a523ce3c84351848f110e4254162806d1e320f0478b84e1041a3c441a18ba11cb10e662fb85fd0a490a9e8af90de8373000c003847312b614ac23586bf037236942738faf041a0b148f38fc90f323f1c29382a707320fca27ec0c905ed11ce23984fd1e2514ae2958fc509ca3f0a295c4db09ba3f2a0dcc1b9000d0f061e08f1889fb))) (q (q (ReplayFast.packedGroup 6 0x161420b4d2ba1ce0a42694c0df1849349e33e803b1a4d28060338a009a4f068c1c08e72942300ec33e90c894031a9c90b49fd93fa28040bb8a1093fb05fc0bc89fc9a4b1a240248486951305e4139487f8ce211da3cec49900f90c7e023831e8f3719fc99b441b9b121e743cd85f710fe1ab420d87210bfa148a43fc7590cfe4c9a3cdc7590cfe0aac8b4441b855606c443f841b0cfe367c1558da91b92374418c8db326361e6c6e7487f855619fc3ac932e883721fc20d87ad1a7d21fe20d8d9f0eb219fc155916921c634f23cecd891b3e106c1558d311a5e1a2c18c931b0f3a4d3c69c8d370f3e34ea3cecd891a5e1a2c155831905060dec698931b1b3e4b2c027804b004e002c0238269083617dc2fd8da1269245e42cb8d250f3a2a246ad8d591aa235746ab934310fe45ca3cecd731ae21e746ba4a8980aa2a246e38db71a96358c6e59343028207a48bf932a95132a242b88dcd1b7a359c338923910ff21fc8d34a8993ce349c6b38a891a9d349e693879d1ac9349e544879d1a992a2602a80bf151236e43cf8dba9a4b17dc2fd8597004e34d469b8d291a4a34ac6938d3d08b6469c2ac815d017e01742b887ff13b21f0a697cdab083634bc6998dad001601cc6aa8d6d027e05046be8d4c9adb0aac6cf8d31083634bc6d08d6d1a66371c6d6807b1b7e15bc25b8da7005a07b402b919e9b5b0aac6cf8d31083634bc6d08d6d1a66369c0168dc703da015c2fb85fb22f237342cb8dad1b5e1f7404484a5096e242c6df4daf8ae207b402b82ab21961fb440291211b7e3ebc8ca8323066e0ebc6aa91b3036936b620d8d2f1a6604fc8628d55028a37126d0c2250bee17ec111807707aa0f248dc859303c934ce1598d769a63106c6988dad1a6534c620d82ab259634c4155800b26cd367e20d82ab1b3e36843458319234a34c49a48dae9a6334c46994daf8bfa368415592cb001617dc9ae4da19b3e106c69982ab0836367c6d093490bfa17dc6d690db09b214926d0cda11a65367e20d82ab0bfa17dc6cf8daf1b6219fc9984daf855610442f8868b06324c6c3dc875b06cd35f611082271af9367e1558daf26d60c741558d9f00164b2c20d93471a5d36be33f8fbf266536a66d782ad1b514dae1558d9f00164b2c20d8221044e04149a38d2f26d319fc8d2534780e605626cfc41b0556367c9658319008e4d1c1af812d02b146963ac91a52675367e6cf82ab0bfa17dc9b493319f7e4cc29b4c2ab083634bc9b3d14d0bee17f49a485289b3f106c33f868b1b6134be6cf8d2f1a714d56096804502b136c66d88d2c9aab356c1598d549adb35cc1598d6c9b57106c6964da19b560ab46d04db19aee0acc6c34dad9b620acc6d04d9f9b3e36b41568da69b3f0ac41598d9e9a6336c41588daa9a5f34c41578d2ea66b1a2423f532d8396084a86dc7590d5e1b82862c22704460cdc09e4d9183f602c26bec31d01f90c7e345831f050922f635788bc883735f4155841b041a436c6c89179218a08342fb82010bf645e42cb85fd247e4cc26c8c41b0402083415585f70bf64cd46c8867f09ba4cb491f5335a66a364286dc2ab00d201b403790db1b230aac9b48d911aed436e2fb85fd036214b26c8c0412595106e86d803d007e010402184110836350c6bb8d811abe360c2838d9b0f5a0eac9aa8d90a6771d6433f871ea1df1d6433f90eea1b70aac9b3936b0162436c9b6934726761c7c1a586df0556436c15293691aed4cee112822726754db611282270cc2198c012536b80de23441cc53699af20abc6c3536785564b2e18c92caa6cb43a48df51db8d1e476a9b1c879064620cc1485361a0be43229afc4ad091d4d768a68528a6b717f42fb8227044604f419f8522a6b308840815349866e01cc8a6934897770ab40454a0d977628329abc6a10e7e12f41578568a6ab0e042ad8c8e945b01bc0218a2d09ae19542425353809a066a9a8c3c9054120de19586a1106d2eee5dd80df161147d6113822300d247d29a7cd790562361a9a6c6b709454d2e33682b10d9d4d262fe85f71f5e148a9a3c75b1b354d1682a8452a68713142668db69f5f01ec7d75341899619cc15991d6a67f212c438533d8bfa17dc29451478966451a370c67f0dc1498e0f6856f24c54cee329865500494ce62328522a66f1d5c36f4a2d844a089c2318043004928365068a3101d228b299ac2ab266717f42fb93318362148a997c6af0dbd4cb68ba8596858f1abc16351878d3e461a995c1a322e6358a163c2c70dbd4ca633f871f0cae1b72860d0c101d94c9e15586dea32301848c8449180b61242276c46308ca13b2992c225044616140ee5115844a089c3329114a1b7089411390da882f089420b841b044607740f2820507b1368e23b90e9011534d669a804f008634ba69acd350082368a991c61925e54c862b383af00ae462e0f4918aa63f1abc1524db588ca14b26a4c43f08a5351e6a485090a0a351a6a4cd490a1636d298ec699110935ae35d807b1ad54c6e1ce8282a63303a4118520f8b6a2a1242ec4950276483a1dac43b076a114c42e886e8deb1bd42ff53178c0e49c298ad08d008a4b7a989c1cf03aa0092988c7170e2219a2828c77b0efa19a2382c083029d1bfe38286ff20a14c3e224862503ae1452986c61719cd4c2e32c864d0efd4c268468613086e08f402284872206) (ReplayFast.packedGroup 6 0x33a466c853901c2398a54dc42d25be0e7c9ff480b8e4e10b440582ed27e60fc41a085f10f7a0e7c1ce8d5f06422b2422b886d102604fc87e8adb007a2c3c9ed8a9a95932b24a018b40a7131fd40a7480b885a4fcc40587bd0c024e245ee8ac91682337c66c80830b7605dc9f59265a4ca07e29e4c60b27f1202e39393f3073e202c9c4c45710da204c5b38adb884a4e2456d480b87e204fc5ee8ac91682337c04185bb0c1605dc0fc8ddd1d76202c2e78813261e3ae411693c902863a4aa03d10b001643fa9ddd3d3007a4eeaa02c61325be0e7c3de540382ee337aa00c1c124654986084814a872710b496f839327fd2b6e2129261045e35340bb8adaa7ff184c846831d0f791c9e393834d27494ff66d98f3aa7f7182c21293f982ee08ba9fbc2af1e491c9e09f836505f21c9a9d6cbdd275a2b229fac1c70e314fce9c38ceaa7e310b43be871d0f6d4fbe18c83a4a7db005415053eb81c208b29f4c5f527cf03cc06853e5a23648ca0f8c16d03e14f8e24b85268e271c4c9958668a7c3153416853df86da0f5a9eec0850b8607da811c5d508da408a9edc0831a594f6628a807120b54f5e216819101f608e29eac0b127a600fc11c53d3807a02c29e8d11b04994f3e24a93cd8c46148a9e5c03d01654c6e311931aa79301a409e800d11a14f1e35c807305494f1603480b5001a04f29e1d11b06de10729e0c1c31aae0f6c35c82a500e6093274ac07300ee3a529dfc00f03c146060369180a77b1aa439b53bb802a03fa837c44b20dd4ee60cf8514a7674a549d951d580ee47529dbc00b05414ed69088594a767426496c8526a76310ec2294aeb95d61b1c04653af95362c3c9d6c0831be54eae1b7816107454ea603384928e4f1ce47a6875b0eba1d547a28f431e8e19b434a86eb0e4e23ac4708708a74f21ac22b470f88260dbc386d11b20b5192638786490e194e963e08f4ca747188c485514f885a453c1d1532d87ca4cb2956c7031ee904d639a8025026a4ab29d0c7bd20a20bd617a932aa6374c6c2ca539f8d8e1e9a9c3d2e7270d4e7699f92e8a737125427453999afe35ec3e653978836350c58780e117e54e56212843d27154e4e3d7907520a14e4613c83a2a71f09a41d2538d8f5a0e9a9c5d1c91a994e263059260a70f2d9c22b842510da204c6a68d12a70b21b422b53839a36182c8265381831e0e8a9bfc44f1aea109458e537d884a35329bdc2050a294de624a8526a6ef072424d8598a6eb099c9935373838a35c29b8c8950a210536992814ca40f0704903507f80d202d2411d07f1045446e09b911aa37b11141244135827246f2097c135025d4dbe13d818f07514db674d92d91e494dae1468f24a6cf212c40b535f964a0a34587535da216002c3cb534f80ee0a929a5c2270bfa148c294849902794d260c4819100494d1e3b987a2a687070c6b85339887e4d146ae5055a0aa092299bc43d087e2e0a999c1ab03e904be0978024a663061c0124db588ce36d21b8c3710ee126164c189850cd1203e4078872a65713e437c532786de0092992c7d910e54c6e2fc85229d333dcc78a82af1e553a5e74c8e97055e3a8a003d085000e107298cc43f08762e3a73dc0471cf54a1621e9284a5db08fc11e80450f2d4ae683e8456a5330acc78a52879e5e3cdc3cc8f34a50b10ec627527186e21072933c46308ca139a930cb5b1a9a3422918d14f075548b6471882aa43f119c99c5217a68a42da8ebd0a50e4d3eb6216838b1f5946e600e81e0a0bf417c13951b381a6053a8d3c06d0541469606682f6a31f0e2c20e517f8e421d1a8bcc27320be0a4a8b9c43f049145a6224841c97a3011c5e85155835e454e30d8246a29f106419051218e5a1cbc334454986da1522884c42f047943ae3118528a1cf038c3824e0f888a383a871c53f2461428625390a09f77132c8eb4473894e11ca15dc2bb1f750ef625583bc906f017c41b50db8d364d2a862c60325713f0e35d8fc2a17f01848c7492d896224b22b4c4bd0ad142b6346847e9a6319ec6984fb180b64d7a739c435250d37462149270811f00a40474dcf885a4a123f8c4cd0fe11f1603d87c4910300cc8a747ab807622022e9c0390ba51bb6024915485d716f4916421f8f561bb2062c21f0189097612e82ea9b9b10ac6d34d2f80e634ba6e5c03b22a5372616190da9b8f01e49924dc58d1e4c6a6dfc6ad217d36f62619172834700e40d14dbb80d649826dcc43324cd36de1658fb09173019445c4d718c4e35c269cc3931a7136ce3468d3499fb013c67e4daf8c264bb26d6c4e3243d242e03d890a9b57013c8754da98c0a14d43194385870a0c126d3c60d2631368611f9315020135f614b91169aeb108c22746ff8e061bfa6b9c60b204d35363068d4c9ae3112c09d82549adb10cc94c4d67834e411a6b2c6170c0e18c26b1c1d724bd0b4616882469abb186c0d482469ab704ac0ac4d598c4e04ac82d4d57838611241eb4d558a72052a6a8c0732211353e3ed82489a9b03841184d4b8b6a333269fc6050c6534f602082cd25950ef601786710d320ef404687df0fba425486584790b4a12421dec699005e19c42dd85b1215a11e21ddc3bd07fe0eea69dc2a90a2934e60b19222907f016441f4d379052219269ac04d090d34ce01d867d08f1105e03c8591082d34c61c082729a5f43141ad9348882f)) (q (ReplayFast.packedGroup 6 0x1dfaa41c4491ab1520621f8bb69b4f03a43818da69fe743643548ff295931ddc564547f838e0a741ee547d81f60f460c5823882cf0f440b3547b8a3e139a3b6c26b0d923eca0b3c1670eda0de21dcc4430771519696f818528ca4c1aa3cc26b17b951ce15091a700ee083a9dcc109260d35f60de8d7ca52f189c9dc41b3876206cc64f8bff1a4651cc5db8ceb084210fc227886d10e2204c3eb8d130a7235345b39297256951de0899475a8de35528d9d1b3211951ce0d9813f21360d92a38c0e127123532a1ec175287951be069908ca8db39748948f0ea8d30dac56441b3855606cc73982ab036633ac1d88c9f0842115c4368c431b5e1dcc95a86fb28d151ae2108386a8d3423496f80d302da4aa206ac2e501aa0c2aa33c42108463042a32d315025d518e18e8362a8c319ec8645401a2365004012545f8a9a11b42ae545d8a66053a975c17925d5516e17184270f995166006801d0331515e96f931503310c1e42387cd06fe0c1aa2ac4350839514e346877e959310a456454518d8e3dca564cac9275d513e00f801902791c9639286c10e8d4cce3c585a50f4549b6220926c907316c499941b3836620e41a48bfe8edf1dbc2a98378a8770dd41ec51fb8bd647ea0dbc01d01fd06ce63983b1287633ac5b38c9f084a113c4368813275e346a002c1b7000a06caa26c6db0b92512e24a84eea71710949c5543d82f22d6a8f8d07d275d37468e48dd0959305fc5644b1d807a03fa41ccc4310722ffa575c43b198d20e658e835110712b6e0bb8c9690731f0441c47fb8ff6115a41ccbff16ce20e406f8cc719d610ec56d48398762327c09f8b1d06a20a5c06f8323076239c479c8f4d05ae0b2c16c83e71c0e3c8c7c791f1005a016441f8ec5107205d43f08aeaa83f1bec3b987bca7071d9c3c9537f82fe301e3bb8386963b4e0c6038c21087a0ec46088b1d26fe21b4409941ea7072d9c9c18c72a5031694940543b887a33aa6d3d2b726ce369aa10c76726161e4aa0fd3af1871502ea0f8814a3e301148f84d7d86e635f29fbc43b1ae94fce3428286a75f10a4305817f045d4a5e37d9288a2ab00fc0c9509188864552773c813045d0ee60d7861b07724a5c1234ac9a1220e1a058c00f002e02c2558c0471dcd1c9e00f801101fd0ec609f8727076210c4558836d088e2b241108613083a4eb61798da0a7334fdc7a1512f808e01141d14ab18762426c5584bbf998e2c3e3c58d1e95632ac48468727161e1f049cc4b0fa7e62ac484683b10e4e50f4a054ab1961e2ac43e0938f1e992ac6a1d8ab0961f034c6759319161d2ac69f9872715620fc498a813f225e1e5c79f8df3028a3a6a558d3f30e4e04fc5df83f1275a37cc98c93af28422ac2a24c423060d4efea2193bf0201511e211830aa88b002c0ca5443802a002c080538184f24e02538c03d14e15106368849709d533de2178cf6a87f1a3c02083a299ef0634a1a92cc95c317547c38ad395a6170c2dd8cf695a72b842dc8ad2a87b0d441f8540b827e040ca058e5ca8770d441d85413a4e219a29dac2e1068d49be24a88618c464ed239ac86112091cce17992ce8d1f0e8c347828483a71ccc39a8668839b074c0e6802487631c9c09f83b124de0f8c1ae4df19bfa37c41578deea73b396c7338dd30562503a9cbc5ef09f63682937c3b10e4e0dec09f926f05560d8c15f82d905ae0b2c39c9397211a4e743ad940b281f396c7338dd31cb2398c734802d0ce609cc265882911ae436a9ced08d0e4e4e66a058e70a72f04fc393836308620ec49cb875b280a034c6398b6728262b6c675539782064e3e9cb8daea49f493c4405387a49e150a937c3b124de0fc25dfd3d3007a005407e4ab19562020c5df4d178b76345a9aed39d1ae949be1d88727027e0fa41ae44fd8f1649ba1d8d35d270e184c21782210e4e4b7c846931503120ec41b68449261e421420e84fd01921ef417b877b0cc2195c012879103a60f6a1d8d40f270e423406992df02da4b9c2178c7328260b8c67584231aea21b44378d7b1afe4e6440687d5271e1dcc5768cc71a3616ec0fa83b10f454e462a985fea0eb10bc0c893908e1b189c83a870ca6bb31cc9c3908d0e4e2edc09f811326ba3a6aa1cd41f104150de3b9816d25d549fe294852709f249faa1ac68f246a0e8a347c3a30d1e0e9a387c6270e1d50ce03c81e0a863219c453850f0bce15728b4c36d22d14e3e423938f0f9950be0fa942d82da4b7a9f0c61b0b4e4f82a15d367061550a60eb93dea84f020c0fc538f86d24e3c182542580d202c2a11c62504a94e1e5b38c73270e4e0e9c18ceaa843037c56d541f901a07d29c3c72718e6308461c9387084a10f4558941d88aa41f49e454198c165062a0dc5051b9550660bb85bb0ac907ce03f81f2a82f1b1c3a454159f5e149aa09c441198d504631390628af71e2c2a685a5035e15eaa07c727188550360e1836d27be4f1c1ed40cf819e13e48fb540b96ce037c6215409a7be06e41ed54039e864db41588df2a7f337cc79282b11e854f6e38d87c08e4f1c9c56487c11ce51c9e1ab8726a72f0e7c96f4ac996ce2b2467550fd8a26179c2b04b0f95b62d9a47fc8ff10dd2b6e212845310da204c118860b1a352b269f992b915b5202e3c5854d05a3186c1684727827e1c9c54d880b0df61c6c18e8365272e0d041f893871682) (q (ReplayFast.packedGroup 6 0x4bdc29e8cf28be314dc29e8cef0b6e2b3228ec75b0eba0fc41ae843106da0cec1988337083a4d646c343b59a965284550427d88625012066d08d262a1e5a028c05106ae014436d80cd09de09f42e483e90862167c275864506a20ed48839381222a0db47c043b5819a09f4218864520d509f6314805108621d6c06686450f7a1df436d84ef0b3e13ac1a881090e72173c31193cf0bf2480c2438db304fa17c40248b01222a4c3c28e82df07460a2c6a883690b3a067c1da8cdb14d60e4497b43b58f5e3ecc21283b49f672c84a4e8b268a3b1dcc155837b057e1af4a07878111fe0e465a28cdb01c229aa066c49500a20d443ad86290722167c8a592e7019a44547c040cda5ce167c218849700ea1474232810906da418ca27813d26960334995841d20a210e43de860126463ecc5d68aff290e2dfa7c0c7af1f0229ac9868fcf968a3e0e97e8c229f03115c21d8873113a18c430b8e659a223104a438b648f5f32ac52f8c1b18a2413459c439180a212541a8875b0db60aac25284f11cca0fa410c87af07220db484c82de9ccb1ce456f8f7f1ee23e0c7c086950dd619b436788d711c21c1c284930902063992764cf7f1bf63e047968f170cda436c0168ec88f5f0fa421893811f9e1ebc8834fcf8862480c1d24f039e063ff41d98fce9137226c439511d82ee07d288ac607178b18143018b4e955f013c5574baf8b5616d45d74397978a526c5b9405180a219141cb875d09d6441e21892e50f7a1df424349db8b5616d44ed50bb8b5616d468c439780a218a40058397085a09ec3ae84eb09de012402691dd0832105485d83a30c4e4dec2e7930f07e10e5e028827d00161d742758049009a013c39c837b072e0ea43d6835d066e4fe49ce8a0d14710e5e21886450eb64d6c1ae87bd06760e5a37cca2b25e629aa2f8c6451602189c82180138022004c13fc43120a21ef213ec64503224422028c62908ca147403a8497092a1d6c3ae86f9021210c402885f11f5e0d7413f859f229643fc13e91df0642088ca6584150a2909f6218875d0eb6098413e830f0e261dec88a87bd24e217b4300843906e21e5483183e527f24c8c5b9427f88ca01d43ad875d0df2125421880510be209fc27845f182660cec1a68331066e44746c3932684ff10c403a851d08ca3ebc1ae920323be088c218875d0eb609fca65851504221054709872723b909fe0988adf01fe52ea028c431092e147423286290022441c278914b00a20cec1a6833105ea4e8408185f1296e49c413f866880a3063c008843106ba2c0413d805106224cac828936f0756104c9bd5107802210c4024847d009e441c1ae833b06620cdc17a8d872825441e2188049155e0c8417890508df310bc3ad8495092e147428c84650c26441c3de802320a24e8437c82f106b9532e098920704964212a64c6070c062862972c717090d441e11091070c264b943de51078442184c2ff4d3b84c2098c16f46b98d72441c69d4af181c22bc2a63c27900a153168978104a987254c979896c9d072304465881310ea115c5ca8b751b9a2bd21b7c36f1d05530679e8df31e8e451c72e53999bf213147a84fa3a7323c3a506ca0d1d32051c6f84b01801a002c09e4a0d941a03840718b0097c73e8c5838be301c228baa5fc53719952a5ea5f85bf0b662a5aa5fc5c1152952be7bf94af0d2a3e0a4b7c59f12dd27062de85b5138133d62d585b519e94a2e2de928aa663011499854bda05240d425c8e3892df4f0c10c818f030e00942de896ea9773dfc6fd94b105623cb26a3cd471b113eee78783031e89361e6c48d8d1b06361c6bc8d2d1a8619b402c82b11f7552e601f9331016d52de0c78050a96710f4a434ddb9bb652a4a598e6295bf170456f54b5a73a376c0a194b3828237e2a54c143028a374a74fc06f008202d26edce9f1c96051c6ed4ea19f023a847b88e651ea63dfc2848143097a29b2186c619061a091a8c7c0e301be2bda83fcaa108ae18647edc43f20a92a66155837b07d20afca0794b10b822a640ad4adf8b562b7a7e8c04120fd3f2e1ca918e9f672e545108af501c24bda7d4c2110736085a493c5c1124d3e8ea548a2e9c1b3ea47d182af056638327d1ce0905623e8a7d4cfb31fa20ab470d4e13831e061c88d4a318a7a14bc5184e0b9f96382c15782b31c25382e70582b11f513f2e7e58e45055a3f6a9e1c5c10b7a2aa2918c223085a4214187827b27852abe2168049009a48c254ccaaf0b56037c54c54b19cca3dfc7b88f831e5a3e046fd866d00b23eeaa57cf7f1ea639942b48f7099bb16ac2da8cdca74f414c9d354ad968e413461254ab894619642aa54a786de529aa54d2f717c5529e0c3816aa94b07142e48594949729242978a4a91ff23fc22b5327a10a4c9c20e415b82b61254a51c5b50b7a29ba550c5c10b6a2a82625d32325e611142218c4aa5ef14dc97b54a18c3210fc6a7549f8b6a289aa4ec43d08460b8c6ba949921652b1e2e08ac6a93711149914b7796ee16e45bd549990d6178c2f28862a92f14f429b8c5a9a9716f46a554958a6e2f8a1dbc441076d524e2da8a42a92316d45d34ac78b6a2b1a557c5ab155d4bce30c843f25e5523e2fc852c95bf16d456f414d829a115aa46c5ab0b7a2f9a8dcc0152371522e0959304a91304ac98354178a62505aa43cdcd20fa35d2a42c6650ca6) (ReplayFast.packedGroup 6 0x14a429391fb082613e427d90991fda53143be839d040a3ecc1da948d1be23a642648cf4a4bf38348978284a4634b9c88a90bb02b618c446588751182204c22b91df968a27066118dcd19b525be8e48230922b36cc1d1436f830e0dba0adc6190c2e2ed2028c62900a2056c3aa852722961d5402891fb20da18a4028815b0eaa1d6c8ee91fb1fda1dec3be84310a4e11944b789151381477629393e3093a17324e0c59f0206376c4e051bd8226526a8b4c6191455433621f8d5c9383532451589c10c324bea54cc43f219927065238a1d1b9a29fa1c9c11323790bd631485d482b7056c17a80510e720dec3aa875b0eba0d5c1a6852723f611947d791690432085c0c7818700f243ec9fc839326560e862328fed074247744e08a99093a09fa8eec465092e12544ed827ea2d30bd41a683570eaa01442938faf0eba1d6c0ad873906f64fe41c993c3092a2b7a1c9d4bb062e0ed20adc2f512de014439c87550eb61d741ab834d0a4e47ec7d7839307ca11347f69169071e056c6ed933d0635245648a8712a2d30dec6c28fad07690e4e17a875500a2149c232834d06ae3ebc8fd875d0eb61ce41bd8fed073a1df43bd83b515be188c24a839324fd3a863a8852697c7188c2ca42f58eaa0bd254cc90b1d410bd602882f517c61d7410c818d22d247ec293875b1fda1df454c5169a3f608640c7910709e144ce2f9948e9e2f01e42514ea185be52325f1c75517c534a61d08fec97c734a45f14db58b8216f456a4d2980a22b7c293815b093a12546ed8103085e47ec11f8527272e510c87584a297c73d0417ac75500a21d6c3ae852723f610c47f6877d05ea501454cc10308fe3a846ed815a85eb1ce421894050a4e12548fd8fed0efa0e747d9810305ea2a641ae496f8eaa25ba518caaf09011c4e33482f10e2525be028862922d22f8c4b749158e4e24524b7c0510a4e01443139169146234a46da875d06ae0d342948f1709f648cc9fc807912de3d02518c0510a4e34a438d916900a2189c29485f90bde3fb41ce875d06ae416c91984490b220fc489990bb146145a602886271a5218a49f185290a4e17bc27c84fb085a189c111871b1fda332c009877d122a121c07f875d25ce452c27850c38c9a128a694c75b1a513b26215822e9a77426c1ae4d2980a2189c3aa852909f217bc6da875d1a52088c31484311fda1df43bd8ec91a764e4c93f93e30b9934ee1118d3b210a112c1ae4ec980a2189c3aa85290bde3fb43bd877d09f2149c6da875d1a523ecc84d835d1d9234ec93f82eb85d63d02764c35d1e2e34ec16f90591d913fb621887bc9f6713c49f18013090d0f561ea925f25b93ea627d85249f03104c20583a49e2f42646b1890a9d9310c42f784fb0f7a481c1d08214999710c46654d2980a21ce41bd862904fa426c3aa875d06ba149c15583e9057e0b2c081914b296252d40ad4ccba7261ef25f1c5d5260a1732580c5db08ad2a6e00e800f020129262858e62948305940ca4a238c261ef2028c75500a128360398a0c924f14dc29e8b46922b098413291dc8f5f125c35e46f9898a40522f8c22322d10ed67058a22872728c449389150be23a620a6d349047901460a686290e36014408487390eba0d5c1a68393160212041da859f0baa4b9c88a94070df23dcc6fc8a411e7e0ac41f292d91e550ed6580848102120ed49739115280e2a6c6a58a491eea3d4473194a10a1652421dac7af222a2a6c52483b495371be47b847af885a2a6c9ff92df074228c489693c2872705341a683570eba18a421680510212189c09883930b3e17542e6906325ce4c0c96c84151996477406980ff00921ebc7b98df91d323d442628be29997189c90f81370262098413d8fed06de00921c9c627243e04dc0988393199634a451889c11fda08440e290ba9a53098413d92071f51332e6658a3114924f0c7b992991bf128c66fd8f7f1ee23c5c1598a3099970424851923108920fc496c940327863eca1c9c223085a2a6c1c993ff25be423418d877b26920e8422482630cba38343c98d2895eb10941184a499f02528a51fc6050c06335248cd2fd15e9245648a85b31231288e7b88dfb1efe132c76446f99f9629fc2978a2325e629820a6c14d0df20fa415580510e722a5c973911502061d6c3ae83511482332c51f4a419eee37e47318f511ee63dd4014850b098a1a54914908f10fd0dbe2a9836e947f430c5248a410a5e28fa524ca7f0a5e2984a598a48a187285c2978a14999714f429b9497295a332a7e5c53d0a6e33ca506d2d90372430a37cc0510df21d741ae833723bd1be621881090e720dec3ad875d06ba04ec19d8331066e4b9488a81031b0e3f2c20e939d071e28343de864502b61be2972c4310442184c20e838f0f79477e9fc8a311e7d41ae0e593de9fdb189c90f8e129f674fe45188be327323dca7c0c53d0a6e14762da8cee829b014439c814d0eba3e0415586290baa2a5c28e8103295e528c2f88f3e8a3b10c428e4f818eba1d6c0a6862900a21754218835d066e14749fc81031aa34f0ca584d299fda28c65189495145d2a5e851847f0f921a341d4451d8c264bb20a6c62900a21754084873906f61474155875b0eba0afc16580cd020652eca078d4b29462a5c78a814d1eea3dcc18184cd18552a5e54b85370a7a34a23d7c7af159b29dc2978a7e8f5f))))) (q (q (q (ReplayFast.packedGroup 6 0x52be38d8da0a95b4ebca52c81b0ac152762368f50a9374a443d3548f8e3e4ad2a27c6cd1e85511679e8df309723d0a933c4ad1bf943563e081b287730dac3c583b8852b1a9414a50298c4a5292808c8b50c69245e2a08916a01b381c1568f38827b14dc85a4021833e411a00dc01b201a523c321401ba022187c232801b08ce0084292921f20520cfc09e50298cc2487c32d909b0e6d4046806865b0ca6119423186dd0dbe02b4274500d9c42499c4e44e2593923886710900d095e5114a278e24a01b118ca2284651e9d389623284631c4a4044263900c9c4b12d425790169c433884231902921aa0b6c71254958bd608f286ac4651ec540a62328f63094a196c32986e308c638967129015095640d2712c4b1094e4082710ce211c49403e01d90d49c4b1194231900f1c4a38c42538e38a01f11942319029096612fc807502988ca118c80a84ad2051176e2ed8634a923112c82d548f8ea2487e30f921ea91b187c2ff544588ca5114a278eeea91312ac7b9544f9efa129432d86530eba1b72a22c4bb094e3d8a8f0c46508c647847a784b11ea9478625384bd1ec938868f0846508c6511471084af1c45511625d84a91c5d478626191e0a0d70f94835489781c2225aa1ac46508ce189ca1a4815902a22a42af543582561492a07d40f0c61504e2848f56a81f185c4f651e188ca118c26484b7201911ee2ad847a97970f0c8f04b0b8c9a195c38f4b0382f205d45854aa797962c0c0bb8aa6a81701b42c6540780aa0514265808a823b20cc865811d05252fae3a08beaa6b319cc3675061808641827bfc67526b13bbea038f7f1ee212c47b1456d8ada3bbc2b88f6c8adb15bc2b68efaa1af057486b5407a80e3dcc25a8f60a80f131c2578f6490f7129c43d941aa80b00ec23c540389be428a9ffc20d016d36460358d90a7d701840a18472a78f0cfc29253c380c24702847c9c3211e1a643a09228a6b300d49ac53a18d323ec29cec8792733432c7d85397805e270a9c9c8e10e0d466e8cd808ca2ef19c42629176a70f3f1c8df537b808e0c5c9b7c1530f2d4d6e0b081ff03c100a6014814701154d662858476a697129485151e7898a479a99ed41b0a0a4e1a000c4a70a0a19d4247800108ed4c5e34282cf06320a0a385c73d0dd60c0c3854d2b8d3634aa984cdf105660ac478645db8bb64ec297bc17728164f22977c43f0c3242d286ac67d21a94b9601b867b04e92ac61ce8ab0a32701ac01f9192a5a701a40594e7b859e39ea5ddc02d177539ee18b8e7aa1eb1a9c87a52a985aa0c7a8f8cf0f1e4a0ab46f951c9807609d2678d1c9209129f68f8844e94eb33c453a852f14f933c629e853719e1435686a847aa53314ec2a08a6ca4bf005ca2252358b8218d2918c1a708860c32904c6c90f4d477622985db0c6944e65809274a25f108422951078c2e16ac318507f80e64c7a1ead3c707a935f621a93fe8af7186c2bd4d318c1a4faa1dec05b0779332e1f38d7c94e3055c5384ae7806e34c2480c681058d1ebe21493168e6704cc3994647805a3c521bec03706f910261588408870b109c1c245fd8c464bba1e9c42725510ed60328ae6874301c432342eb88b62402067c07925a501468a583d2802701441ac82eb0742014439c86290eaa1d6c3ae835b06a644bc1b68431076a0424095812702a6004c067907f158d033ea5d8d85078623ec20e86572349004e218836d229617542e7864509d6188c9e79107208617f40678013078e0f0c3d743b58c52149c8fd914b1f5e3fb41ce83b515be332c87583c7078a4bd21dac37b076944be028835b05d60e841f84d5196a216845a74d2f884a25ba1e9c4eb0ba90bae02883590eaa0baa1cbc5851e2d0bae3ad843100a20d4c1ad875d07421ce417583d30a4e191427784eb021204ac0a9859f19fa44b41cb823f22290f4e1bd86291f5e452c24a84f115be33f41da42eb86a60d6c39c837b0c521754175852723f605647d78fed27f21df49e1923507690bae31485d506a60d6c093815305d64fe46a842eb8c52175469791391f5e4b6415286450c9a195c7f691a5238e0f4c98d82ea9d0710f421d8c509b0f196c32e934899eb389425e8e4498970e948da83a296ef14a427d810493b710ac11843a18eaa0e8248ac43908391f160c7827b074513b600a800b02090e8602887390eb61d741ad835306b22ddc1b6948907ca13b431192f103960dbc90f92e7042e083c88a83a10b3e063c0848123122a00941308e0d298513b65bb83e529120db497391150742042409381230f8a08640c78187122a4fe462589db291a13b4012491584c648223e2c1090c524b9c88a83e529120db42cf85cd122a1f14625d3f9072d2456218864509d63fb49018914874318a4218837b0a4e47ec0ac84651f5e3fb489794c5286a1df4142801f0192497c9959051074247741da4b7799ea4bc4a4582a1089a312c665812302a6188c90f836f25ce10c46c394bb210a00940c782190422067c7418fed0bde4f3c6a5845710d621b48298813208e52445bb8dcd1f6716d457c4e8388621df41c7839d019e52dc9e7847e9997188c218852723f643ac24e8cca989718a4a45844d25ce44542cf85c91f6604246258e83174a18d42978bac9f67188c21891fb21d64774665c5fd09f242146654cf5a5ce10c41bd92310c4e04ac6ac8d5b2466) (ReplayFast.packedGroup 6 0x3e92494c20529d52496494817f124925260ba89489be34c246f88f2f055a3c62a56c53108da405a770c43f12c525060bb817912813b6e30d81a9295937866f094fb1dc212fc76d54fb895a12cc76e4de19bc2377c2538de2a2f3004400f928f0201374649e80e3128936262148dd0800f001c6c48e5d027e004400f8100946b08841328267086e1072003c13f0022007c1d78d89000e0f8c1f38a3501fa008ca2b4a35a11a098472c86550022008c33381931c9a00dc51a83810efe39b251ac2631cb6098472c82ab05b20b5c7338dd30ce61a6c02c9178800f262c6c4813f04c6004400c8261000e396472d94fb055e0ab41b38e671ba628d44ad87591cc2397c731887b1cd153ee6c48007027e25b41b3908d127639c4a0287bf0c0e25d2003c13f0022007c07e8437027e004400f80fd0442197432a866704ce0d7422380069fb73f6c22b4d89a9f6262a6bbcd7706063622a7dd46f01be253aa65d4cb1e5553e607180e116413c06038807923d93b367808ecd03d2385aa7bc3b114e553d61d88a3681ff005400580fea9e706bc3c5844320cd202e2d2880aa68b4d14123471986da1c62a70c01500165382a78c50f0bce157aa77c43f268a0e4aa76c1a90b5a0c32a75c12b246553a62258129049934fe29b8d3ea9cf14dc30292ee8037112c00d54e58b7211b43048564a9c711b47af54e18c42481c092824ea9bf16d49f254dd8baa3e1aa6dc5ad0c61536630b93e4a9af14dc31a54d58eee1582a69c5ad1ac9534630c8392a59f12545f151cda39a1582099c2ed01e604cc96754b98b764bda407c1f9101e114a992d325029d006e31091eb00361452a56c43f287350e412354a5a94a08baa0ec42528395246305817f29594f860d493e0a91312fc85f54858792469a9b0c02d055a01649b08292a8cb029404d8024a1cb484489a45438962150c87291c09b4700bc25f80591b4550ee0638045003550d682d940f881608faa02d2b9204d50063078621086e08f477f931523d61454063801a8d631ac43dd86ef033948be0ba92b904552a2601b909510522a24a024a67806e1b3c91788d702f2299a2acc67d0ab25012874c1e921d14ffe7bd8ea9028a38123fac1490fea08c29f2c6030c614f4635a833917960a8a9e7c0491a4a121c82ec68d0f79006e00d905c829b006c0a6471380361c4a13fc01b04fd4dd600d93749c27006c709532780364c9a998c01b26614f1e00d94b8a693006c9a441cd803607329b2c01b2801481e00d9206a6a3006c9f25313803651920e9c01b03a549fe00d927ea243006c890531180364f42387c01b0e1d446e00d911a826b006c09a412f803604ba003c01b000d35b600d8d6ca547006c989529f80364c42828c01b20a148d600d929ea43f006c95143a180360e8219ac01b066943ee00d90fa833b006c0ce4669803619a2012c01b0049481625f941aa3c30c749b7519180b210245dd513b828a22126b5c2b91ad5438e9b29238a1431a9c03390e321424d62879c06d058246b20dcc1b907b60a82874c02d00ae023269bc16103f600fc69b42c980da0b248d650bf910243a40144bbb80b22eea83dd0cb0915403619b93509a570cac02f8d2a9c9f055c8b14e49a8b621b2712c2c527fd388634c93589b4f00fc03581fb0165367632687909607059483d840b04792a9e21f84250c0e25ba4f9c177045927b62a090b493cb106420783a293af02fc85f49bf803603d490249679dd637cc0f48eb28b9b2c0c55344679a4a514c3de4465801e44ea231c7672875006e2e689bf13ae259c23189f3003611944f2860308ce27b42d092f30212149a233c01b08ce4f3a2e6c4630b99366621293b091531c7c3de489991522262524cb01246927ee2a086348cb7189432d49d78036119423386270a45274679b8f9906563aa24e4c7fd0c5d251e40988c12469248e8068f22922f39ac78e83031f211f962e086308b9b119c00d84650a46188c2e689c888c7487c00dc46313e6006c3df846325aa27ca231c463137d19967f78fdf09563faa231c01b0eaa006c4eb86050cca3df429789c90ea6119423184e70b3e1ebe58086308ccb275c30c8967286a248c29b8f7c8cc340443d7465b82525242329c5070a0a39a22b9c43f1ae9030e7a88a491ee9006e32d801b094a194c36e80c28a43392471640c3a3c2006e330865b13a2187c4f985210c4618542f587370646006c2cf84650cca245c09f89fb128e369c755940f1b3a36647b788c10f223e84351919101861f942b989ec9b4f43cc4e849fb8cc2194c21b92830e3e1ef4a4285ce922f274430f89f3122e1f047be49d18cb6198439b846508ce4f1a498c42b1b4d246e2da86348037006c4f989fb13ae14d4330865b0e6e38941918930922f245c48d853713a124c67b884651ec2006c4f98e210cb6194c23184e909ce522436f893105560b242b38f2b0d4e019c72754898cb6194c232846309ce02bc36f49178a6a245a8f0d1e108ca118c7a894891ec14a66303842525dd13fe27f852a94eb29d429a9298a4cb4f240bb9264a5671ddc95945cd8b9a3882a67c5cf1f0d533630388dca9970ab478a481d903a18ba4a3c6070c0a251aa42d06d290924c62e085ab1261523e941948ea98736bc3ad87bca977182ca5bc77720e552d63098437295e4ad2a58c4350e361eda93cc43524f1)) (q (ReplayFast.packedGroup 6 0x54c846833b05fa213c7cd95071b1e362c21c832d132223ce479893d10c5030617d80c11307430486448f384c23c740168975055a3e6c3cd82fd109e2454a8384390816101c1fb845510e21f5c4798ea7065a0cec0a9899712f639ac18188450e86209c419883e91e7098478e82ad1f361e6c00386630caa004400f88f312db39ac7bb871f020a3e4430992df0f7a36cc7ac85051b4523ce084807f122a034c0ac479b8cee19ec3cd8f90864b0bec1928969069e25ea422c27104e63e441bf879b8f5a3e5a180c2fd109e24547cd95071b1e362c1308f1d087225f418087ad1f2e19ec7a3879b12da0d3c16b89911c020b8c016886306fe21147bb479b8cba0aac3cd9514908b098478e896d04e60d3c16c82d7105e26447c58e010fc2501c1964301922a3e6ca83897d136e098478e8975122e055ca8c8e01055a25b416c8f4685fb24547cd950704c23c744ba8439108a21ac47982fd060211544db897d13061c0c4d849839b1e362c1308f1d000e1d0c1858745055e034c019896d1e8e0b5c700815900b2132c084840901150c061308f1d0cc6195422b897d06020fe638f8f9085fb23cc43583f908aa26dc4be82e305fa26443a1834f055e25b24bac6630cba098c79c88ad1e6524f621184251279257e2e59100929b128c29349398c1a34ba495c9150cc61954a47491f8a62527248ac007123d07f63e092b4800f001c0fe472786d651aa0fec1fd13dd001e003853713a5001e3938007086e184c09f826304c2007c6d08e730eba0d5c74c89788e4f1c9c4e78f7c8e4f07f43e04007922a426c495895f12721c9c30c8007129a25144b1cb011b51257e495872712be2a9c4b1495f92561c9c070895f12b3109421f8619253211540a190549257250c4ac892b01c226c2495c7270c32001c4db854112864be44be84350c0e18cc46187d5118a1fe44608813117e414c1338261046208b40a783f5085205b4123899d075607a4a828773125626cc1f485b5241225b24a5c61929a215043ed4915922a263c4dd491593c226ea393c1fd129626d422b886d10260ec44d093af13bd001e0fe813f00220994133801f0e4e0d3407e89151352350c1a88007086210742258e630a6e257c4a28aa71361001e09f8011003e03f400383ed1cb9245609f8011003e03f4130894b076226844c180df1cb20d4413589748e4f04fc39381fd13ee001c4d48915139a26d44a5898315d6521a4e6c5371cc5245648a89cc93ef099413084350e360c824f6c26304c2396472d8e4b1cce39ac19582af12d527a66bc8d53065636324f0c9d32716253a4e2c42519e126b621089ec934b004c1d84935886e184ca614915930226c44a289950c0e41323ecc4291a990ece1338261233107f609f801f0c1e245421b81fd251e36820fec9bb122a28d40fe83b30896111c21c845710d621bc829880d126a199c32e8793135a258c0d39091048a27a408493dd138a1714233c49521c90f4e2e290bc876724543ec899883fb245451a813f13ee07f42258d7d06c507f648a89f703fa28d42268d7d000d07f648a8a35088e245497089a513c226ec48a92e10cce10dc4fb860f0f7a1bec96f908d01a6119c51a84390eee1084333865d0f2605b413182611e923d6c7ce8f1f1e6a114c10381fd0cfa1a944368e031df20ecc1e993609ba30e7c1f749f78caa199c970877e9353540c6e8498f887a266248ac9d3131e4b544fb92a7135210c44a780e1122a26dc29c8e629353004401181931cda0fbc4d48e5c9cdb09941308007086a0c843d6894f01c2245472c8e6d1c9a0e044ce491584ca099c070938b1a862452728c425245d263e4fb92a70c1e263c7284e61887e4e2a728d27b129e274c32e86550022006401190bd01c2172c0cd84850dba128c13182611cb6396472f8e671cc2398c728867d055e12f485049a981c2253a4c7d2d513ee183c32e86670862545c3c9898f213649ec4d451798d8e53fa4d4c019004607944a789d304c600441328019003e038472d8d431cde394c99383b308724e2c4d4498f929e26ec4c79178aa2f10c4132826704c2001c1f29517064154263078640a2f3109422a886d10264df44e949f7827e1c9a3ecc13f086e3bfc8bc84371dfe034c4fb87d90a72274a3ecc65d0cc60c8c39b82631eee26ec22b88730fb2052c1958f2a939f14dc2a089ce9047044c41155078816099413083552a120c840ab950692a725b44bb8953127625d4a878972aa333e447bb87411f15545e3d683a4aa2b098c1308f331e3a0abc7c55509863a54241aa86630cba22b4a8a535784c609847588ec126ae3abaa8ac65d0a4e05648fd80192a2a02ac251927b0f8154560ac91fb0a4e004400c80b709b642f43e053579d7a393475c93571d69544e212860d045d54462d0830caa1f14d494c550da466197400c802302b2149ca8681e10156128aa86c0110032071424a80b6aa17183c880550986aa0554a83c65d0caa098c13086df1be225e2a82c26704c210b41d15429889250a2900cac910260ffc900550381be03844c0498f887e10ec21e895724ee263a825c6210a293b6e095904a933f098c1308df0929316c43c587a2901706bc40549418b623b6a497c5b727c924964a08925125d25064a08949133d5406309823aa9ff114ca7ed2910f4953ee15593098cba195436f4fa5897a) (ReplayFast.packedGroup 6 0x3aa2400cec3006e02f402184e122920b5c8f9820d23b202dc72789711f3a3aa477d80531cde2b9c05f90d68fe302f40488f8d0ade381402182d706f915be048895b1f1903f69a580fc86fb129410680b700de3dec2588f6c81fb1a4405e80911f1a03f415890dd1c0903f6027869105960a146ca82871f5a4b2c7c98bd11cde476c7ce80bd01223e3476180fd1c0a13848b1835917d63dea07ec66f01fa023c3f088d90d9e07ae3a08f7a81fb079c0f483f1078a3bea05ec0911f1a3e147a581eb01223e3407e8f6d1e960f247c280bd1c0a3b0c0158d931b2e19cc159856f1e6e01643f8837d0fbe1f740cf882910660844139829306f60ebc1f7456f81223e3405e8e05056619cc07e8f6d1e960f247618f85099a00ac8e5807b057e3bec8a68faf00ae3e6419b8f7b27fe46ea1e4c69b0d2a3cdc7cc807b076b0afc8a640fd9e9602447c68ec31f0a02f470280fd03d73c8402791db135103f602d8699091207bc266802b1b26365c33982b3011a1f7c3ee8829219609cc248854706f615b41be8f37057e0f241f640bd9f0a02447c68ec3008627cc7908673140e27bc7b686991e960b5c51888871116223c4008829226e20ec55480bd1df608048e283f11e6e0ebc1579166817b00dc12c815d00ca07ac2b791ab076a0ebc05e83f107da02ac1bd827503020be406c822901fa39ba554cf8501223e343cf90611f3928c60488f8d0d32010c2a38efb16da0554511cf7b0e1a3aa24f7cf85012227bc7c64a0781223e342638f7a93e702447c68f851e9602ec4d449efa3f226a63cf8f9c92b7132c7bd48c78972388215ec95b1cdd024615e8091139e231c91d8fc493073eac7cc48c78d063efa271c4b32275024615e80911c0a39dc34184e3118d02467c282bd1d8600ac0f78091139e3aa403f8f7b27fe132426a8f6d1b7e1d747d044d580aa02243ee90cb21f23eac79b91651f3102467618f8503de00ac15e8ea900aa01fc26a8efb00f201dc7b68f37096e4ffc04844d59d863e140f7802b057a01fc0cf8211139e01fc7c289831e42277c79b807d055a13544d48aa893bf3aa402a807f00f63db42b693ff096e467a4c1c07f1f0a3aa473d8e6f028227cc2cc856d02b2281a15ecec3057a01c4034807500e63bec7028f6d1e6e07a401589df1e4227bc7c28983096e288c87090f493df0b3c26f84d7a4823e8215ec4d71e420af4a018f84857b365426b8f2113e63db415e8f371d8627bc702802b03de12dc7e38a239cf639bc02c89f78112051c7bd49f389aa428a4f7c4e32145135e76184d722f63cda4adcd251f25135e26b8e05055a27bc7b684d50a3e3e647bd895b02a639bc47c8f93139e43ba4f7c0371ef6278635384d71c0a0ab44ad84b32489277e26b8e05055a00b4341800b00e201d477d8f6d24c6491c7c2495b80ce3e344ad89cf85b23d2a4dac57f1ed9256e0338f8d09ae3814341895b136a135426f8f6d139e34d476149cf80ce3e3426b8e05055a3e1402c9386936b019c7c684d71c0a0ab44ad8683145e051c2418e6e92b71a0c25984c91eda3efc7c244d780d2055416d895a80cf019c7378049018e054c3768f930e8226d4702806909ae12944d944d780d2054c02482af0d3619cc36788d50afe135c7b649b580ce39bc0a980c70dda3e4c3a08049055e00b426590db11ae20a4451833f85f21e5a033c1091b26365c0338e0500b2132c0a393412321019e157867300d2055402189b51eda019c4968f99067e273c4ef88d11e95277e1578f6d00ce19cc4968f99015e39e47d049cf808626ca4dac04302aa01a426bc4d71367261c05a49a989923dea4d0c4bf1ef526762538f7a80031414375873f0d2a19c44ce80012726221a4cec6eb23ae21e24cbc06d00820aea3d8cf851b2a1e7c7d08f4b1f3a02ec79082af1e6e1ec435f84e6930f0b5c7a5498380e201d42b6496d886e288a48bc24f049a17aca07490f805e130c8db41e1801e002c0f048f98a1219dc138922d0e1523ce21290b2909f1094435886d20a6204c82381eb045d202e221880a908b108499c482d8c1627ca3cdc17f29751de6111906e88f700e423d47718c32383a389c03f1b211c3e51a94008593139416442c5858a502a386c4b12785102633e91c887f30e049724307884e0c1a1bfc05908110cb6111870c864b46e49df43018c4649fa17fc43d26b90bf699a8a30829b10bc0a64257a2421c4a09ac65d0269057e1f4938081d7099c38740c186ea1dc202fc2631e720984791832b1d560d641ad815502a6381c7388f7d055a01649a089691f1e0c0c3ac8f94800f198c32e90f7000e0aac9849514800f24547cd9507018238040ab8e6b1eee0cb40aa8ea7017e098478e803312ea017c3cd82fd1b1e362c00384390816095c133832506761eb47cb83f905fe0c0422a886310da21143b1837f102620ac416882f0fd223e407587790c1608bc0b6815f0756243c3e743f98066260a19dc261122e261c4b482db2a310cb63318655067503067cd82611e3a1e6c48a950712ea001c20586630caa004400f82ad12da24547cd950701a64234060897d060210ac4a140c181a6423448a897504c23c747cd950701820ab419282fd1b1e362c21c88f28183098478e802d12ea0ab47cd879b122a541c00386630caa3a9c0a98f771cd60cb4060833b8a120fe2196c9151d4e))) (q (q (ReplayFast.packedGroup 6 0xbc0f788830fc627da047c2511e96013c79b805900523d74017808f05560ab4790918d0eb24c5c18c8ec3073a07bc7ce81a311061f8c044813f06cd023e1288f4b009e3cdc02c80291eba023c790918d1d86438c33c8f9d073a4c5a047cf991ef609440278f3700b200a47ae867d21c63b0c3ac8f4b05b21a8401790bf1f8239bc754831d02a6023c9b1836084a33d2c0278f3700b200a47ae802f1f0a094479082ad05b23dec85f8e6f04e23e647e08ea902a60ae47df8f6d140221ec1918f930eb20c741b042b980523d7433e867f1f264814282873d0dd60aa643e88e30e0d09c67c28f4b009e3cdc1288f211ef60b640148f5d03621d4c7c986e5240a13644da887884a33d2c7c2868505a63efc7b68f4b231a3b0c1698685009e3cdc02c80291eba39ec7378f7b028e3b2c7cc90f908e6221c39e90951f263e840d182358f5a3e7208cd0f91ed903f679b8f9913a23f22047c0291eba013c79b8059005e42fc9028e6f1f2601148ce91e11f323f04754404f858603f47bd808f009e3d2a047d17b27fd013e07e8e0521563bec02b80291eba12fc08c808f1d8600e404487df212a068c7ce8901046a39bc5588f21240a013a11ac0291eba22047bf8f211f261c6c6e2411981fa38140478ec303d23d2c8558efa81fb00a47ae808f1d8600e46ca8e7f00da3c8498f832301fa39bc8bd8ea9017e3dec28381431f6a3e6408c80ed06063e4c6e484a509ba275c7b641198a0e19f43f587e911ca21f438588811f2612946e440fda2f63aa401e8f7b01fa04647b684dd14e1046677d805d00523d746ca8e7f1e4219f43579181075e01b40478ec30912129c11a8f8509ca389408c80b6846b15b41754119811e3b0c35782130232139489f8f9c81fb00f40148f5d1b2a39fc790867d0d5e4604036808f1d86495c7b684a71742080c7c280fd0ba504660148f5d094e068c07ec8792196437c048cfb51f31023e35782631b2a023c2b380911c0a0b240369181007e48fc7c2931f088e15b40b081fb0e2636ec1e780250742416c17985f5083a034411a8106812303f40148f5d1ef612fc03f86af1b2a3d2c8bd8ea927fe046415183c3077e22f47c980911f323e8490691a31cf1023e0148f5d1e9646347908f7b011e4c7c7d7805300da3db470284ad091a221c84a92051f2619fc3ac82c6811f00a47ae8f4b231a3c8401d90ab1df6023c70282c9058a081c7c284a509ba3db4032848d110e42548a885031f39023e7a5918d1e42023c7bd8119828a00a47ae84bf06723e6402780918a0a506c39e8118811f45ec754404f917a3e4a014c0291f1a013c6d68e04805300a40478db31f39023e047804f1c0a1384033404f8052013c7c6809101fb3c8405ed18d1e950246014804f1f1a1a0c02680911ade3db2048c02d0052013c7c6916b1f0a01fc25b8091055a3cdc7a5917b21563aa477d93ff03da277c26a40918052013c7c6916b1f0a12dc02d8489005a024477d856d03da466a048c0911e6e013c7c690ab1e9502467bd802d009e3e3435384e313c23aa2027cf7b009e480c790404f809e3cdc0488f6d0d320acc01684e31d5201cc05e404f8562023c0148db31f3a1e7c7c284d324063db47bd804f1e41024603d8090817b00a40268d95017a0acc7a582bb1e4102f60488f6d0d32098c04784a50052365405e8f990d6a0ce48a682b91e4200b47bd84e31d5203f409f81471cde50ec12882a9221503f6016931c817b02447b6805b1ef624b48a3866d0579024604784a51b2a3dec0488f990d2a1cfc6b58f21056600b49ac88d90fc2501c75483371f5e0afc7a54091876a3d2a047c7c90051019e3cf8f84809f1a6c0168066805300a47a540379ef61cfc7cc402981223e34014802b8d320f247b64029817a02447c68ec31b2a00a479b82bf01fa381401b802b1e42013c3488db71ad60aec5e882851eda01cc03b8e6f061e12e47548efb27a205040f48982806f02f40148f37057e03f470280911f1a19cc1598271229a3e64047803709a63db47bd805b1259023e0488f8d017a0afc07e895b1c0900de0148f37057e02f407e8e0504e245347cc80911f1a0acc0478e6f20e23e4c375873b0ce63b0c01b825912e24d6446b8829119e2b9c13987611f3a0deca29427181223e341598ec3006e01cc03d8ea91eda138c7bd40fd808613841068fa6811f00a479b82bf017a3b0c0478f9d229238142b7827121d2470c77d8ea91d2a4032047c0291e6e0afc05e80911f1a3b0c5738827100a023c07e8e0500860df207ec4a5057e12e47b691cb232a242c9908efa811f3b0c573882f0fc209640148f3710023814874808f1df6079c8e2402981223e34761825b01fa3c8415787f11002381402c8029009239bc41d89f31f3920ee01480491cde096c07e8f2101223e3415787f11002381402c89ef04e31f7c41482711f260dfe3d68fa08053096c07e8f2101223e3415787f11002381402c8ec3006e02f46c98d97107639bc5038f9d0d1a12142698f6d1ef6451c271837f0051281e02c80911f1a0abc76189f395ce20bc3f089ef80523dea41dc25b01fa3c840488f8d055e1fc44008e0500b219cc761883b1f3a2b9c413882f105220cc3f088d705222eec3678323027e1ce4a3189a983d63e4a41dc0911f1a0abc7618037017a1a3424284d31ef63db4033c06709c6) (ReplayFast.packedGroup 6 0x7b47bf42519b6e0a04142838b0c9a193c19782a305ee2f2a0b2c68b06324b2c141800d00160e541c588fb065e195c17b8bcb0541019e0148f5d009e3e34338805726f647848f38f21008a299c76140379f42019c70280291eba013c7c6802f006e425443f8f7b0a0e39bc4e18f9302ca09c48bb867104a23e6434a86cf11b21f84a038ea9046a4dec7904235905200a47ae804f1f1a19c41398777046905960278f8d05560592128c0291eba019c702802f006e42540278f8d1ef6270c7c9827104a23db48bb86711b2a147c3a687ad1d524ffc7ce805503461ddc7a58ec3191600ac3d9839b11b60a9e7e18df084e3013c7c680291eba019c702802f006e425443f9177105219c439c86c91ef6141c39f89c31cde3e647c98fa1063a1bbc3d6871f1f3a1a2c3bb82731e4109460278f8d00523d740338e050ce21a641288f3705620ef47c2827124523dec017924884e31a6402d88d511b2432c3f0849123ce159c8d442519e96019c702805b009e3e340148f5d005e00dc84a887f0ce20afc1388f991ef624b428389c304a10a460278f8d00523d7417c83191e420acc5084271857e019c702805b009e3e340148f5d005e00dc84a887f0ad63aa48e0888f0fc63dec0148f5d005e013c7c685071386501c128ce6f1f260596159831f1e4100de0338e05009e3e340148f5d110e23ac01b82ab05620acc36486c31e963cdc79081651b2a3ebc7e1832306720c541ca8f9925861ca43758f9280af016402b8f3723963bea0b2cfb11ed9023e0278f8d06460ce441f8f368057013c0158f8c806f235c3ef80291eba013c7c68671006e1b3c34c86951eda05947cc40378fbe013c7c686c1011e3db40b2803683df1cfc7bd416580523d740338e05005e013c7c6851f1d52501c7bd408f910e00a47ae80671f623812033c08f1eda019c79b804f1f1a00a47ae8f4b1f6a29c47cc8e6f03de3e148f9816483df019c79b804f1f1a3d2c1628ec31f6a3e640478f6d0d3200a47ae887710f2432c2a390df1df63aa410090b082cb3aa47bd873f27d5023e0338f371216159c35d93a300da098c0148f5d009e3e3433882c114e247f48ca8faf1d520ebc399808f1f0a05947618f4b23fe3bec02e82ea83630dcc96d4165807e464c01281650b2d023e1608faf06461aec8fe8ea9121643cc2c28ec31df6057402e8f4b14e239bc05f80291eba00d422d8d95132e458c790813f04b21f2a033c04f1f1a023c790804103620aac7a580bb1f3a07bc7b6806f016e083403341ef80523d740478f21009e3e340d88d3d1f2607bc7378f7f10f2432c15580411e963a0477d869b0a8e3e148f98a2283df023c790804f1f1a3d2c05d8f9d1c9e019a0d8c1b11f26023c0f5cd3d1e4106c60478f21009e3e3434d80291eba19c40d886cf11ae42547bf8e6f03d63db416681571d3d07ae0148f5d009e3e3434d86710b1e06c602781eb1f19023e0278f8d0d3600a47ae82af0362235c91489a9009e3e34157808f1eda01bc0f7837f1f3907be0148f5d009e3e343cf8d271f0a3b0c7a582d7235906c60478f6d00de00a47ae804f1f1a42547bd83431cde00f40ab89b281fb00a47ae803b009e3e34157869b0ce2221c44690951052236443f8d33114609cc91482f90e060dec3bb87391f2648f47ce40bd8cbe1c7a047c9871ef600a47ae803b009e3e341578671214228bc0ab81551cde3aa41a1915f0e19013e0148f5d009e3cdc0478e05139e03f405e8f2103623b0c7a5820703de163405c806f02ae3dec7b68e6f21f2457c44041ef809e3cdc05e8f21011e38140d88ec31e96081c07e89cf00523d7426e8f7b1eda43e4443887b212a3e4c4408e6f02ae3b1a0d8cf4b009e3cdc05e8f2101fa023c70280291eba06c47c2855910f2432c0f784dd023107be4e784d68363013c07e89cf011e38140148f5d09ca0eb472791f30dca3dec3a983530eb2194c4e88c5a817b03f44e7808f1c0a00a47ae868500823a147b681b11f0a139405e8ec31e96083405d80b70dc63e7403486a903463aa40f6c2a71f3106c60d880bd1d8506c67bd808f1c0a273c7428f6d01fa013c79b80291eba43e4443909508ea14142838f93255239ba07ec0291eba03f47c284bb1ef503f67a584a5011e381402780291eba0b741d686e501fa3c843a98e4f23e60d4c3ac83591ef627447378f930a0e0c0c60140fd811e381416e80291eba1a147df899d1ed9023e0148f5d13423d2c0278f3700523d74128808f01fa3b0c0d88f210d0a0b4c76541b180b219f415690e281fb023c1288f4b009e3cdc8c68f2105b207b407e81b11f2507b616c86811d9503f615680291eba19f402c802f1f3a155c6de890f0f56220c0f381ed06061f4c77d8e6f04e6058402291e8811f09447a5804f1e6e01640148f5d011e3e4c0f78271231a19543408f211f3a0ab42ab8dbd121e1eac43c81ed060620cc77d8e6f287603f2138cf99011e3e4c37580291eba19d40278f370d4209447a58059005e096c22d8d931b2e07bc8c68f21055a09c47ce85571b7a243c3d58879110607b441988cd0fa60a44149876304e60ca4a2d885b20cd09c60278f371e9607bc8c68f211f32023c7c986eb00523d7433a86a104b6116c8be8761119a21e49028f7a83df013c79b825100523d740478f930cea3b0c91c805921c60ab47908e7b1cde)) (q (ReplayFast.packedGroup 6 0x1c13f4301800e384a17bc00726610bae00393c685bb001c9a441cd800e0732169c00726c90b260039206858f001c9a842c5800e4c4a0e9c00703a50b060038300857b001c89042bb800e4c4215cc00706590ac6003911a825f001c09742a9800e4a8a151c007253d0a460039050850b001c91a4271800e487a133c0071ad90996003833484c7001c45d419d800e0672130c0070cd10096003802480c7018c8b84251a30a1ee20f7c26b070907ae308927a83271e2c00041658c42449202fc75d0eb24ad2027c71f12d9007e3298e5e80333a2c7fc8509201100467168521207e1314721400784c6006479c8d9b00be013c48a892b02ca421421c800725aa0044095844b1d5626ec4a7832b04e20d544b5401192562454008835512a500466cd9085000e24ac1308f230cc6197432a80110cce007c38f81051f2a1eec73886010c1e07bc18188f9130a24f4977895482cb0064027892b04c23c8c33186550022007c21a871f020a3e5473883031302008e2848f7c8033013c02f8023003205944b689790cba198c51a88ad086e245432a82630cce09843e08eff25924b7c0a9917d0a4e0b7c26c916082cb013c02f81650326426c0f58251136e250c4c889b1126225f2128c93d131e11520f5c98b13a621b44098dcd129d064e027805f02ca26ec49e89bb129e3b8422a886d1026262c6e689d282cb008c48a86630cba098c132826704c2541c1a5835528aa10d44b5832102a61cdc4f44023922a198c32a871f06aa25e200cc04f122a198c32e865500461c7c941834b06aa1cdc00c4023922a055c0aa826504c2008c2088399145a0c846a38d431aee2602011c915009e099413381eb122a055c0aa86630cba19540088023211a094484288ad0a4e166c00c82d70152064c0ca83b2803324540aa805f009e059400c8952832724540ab908d0022008c16d80a90325094648a8157211a017c02786630cba1954008843104a20a141a780ad05b602a424287370022008c0c9c193124a4d5a142c97712e61c0c4b44251922a017c0ab8155009e04fc331865d04c639a47988ea5017e20dc19d8737069e25cc4b480e91275017e02782ab00be197432a86df04c609847d142358186194ca0940198a4e47ec32e80110032456c26d80b724f6128a0f5d50728a9017e02f891503d60554155804f0cc6197400880190f82183c85e820d016e0fcc26d84310732149c456908483db22b429341eb809e098c13094fb1be1059648a909b1ab2541c1af41199faa3edc1568e1e80bf0aac027826304c24c2479180579f1e0abc79c404f922a0d4c4cc804f02ca245413182611e723c8c02f82af1f361d4c7c7404f809e059408c891506b20d6c1a9826304c21d543ad875d23f607ac0ab89ed2a2a3a6474b81ed03de08d4128827100ae0cac2848f0d06062602138c97b290e2652128c43d087e255a11ac91506a6251449f850900ad07be4be894301d226c20f6c011004608ec47b826304c2081c7d141eb8eba267c0b2404f922a520c6ac816502320d6c130804f02ae543439087550ea625d479182af1f1d059648a835b12f1046648a835b12f224540aa804f84c6098402740fd8d364d82048c61929dd023e7f29005097a3fd2033c5cb2179015e13182611e363cc475282af06563e243a98f90809f37c43ae8922806f141c2538dcb22be22e2015c15d00ba1f0a014c05d017e1f2a000c0291eba013c7c68001097a3dea000cf4b009e00dc014809109d63dec7ae8e05005e00047c6802b00ae023c46b88d9212a1f8443f93970686022c7c98e6f0a72019c9ff408f812238140278037005213ac02b802b1ef63d7401780011f1a48a439c873f0e823e647c98fa101fa1f7c3ee9095105220cc8bb8291011e08d41af82cb1e4103f60278037005202442758f5d1c0a00bc000808b0a3e4ffa05dd4950a29024600080291eba013c7c6867101763e4c7bd87410a0a02447d28569007200ec7378ec31e420c5c1668ad107363d2a048c04f1f1a1a6c34a80911e6d02ee69e8f2101763e647da8f3701fa013c7c6803706fe3e743cf8f8509b6046205dc0291eba34f47908001006e013c7c686710d2a02ec36788d711aa425441490cb214a284417c8f7b0ad239bc01e8157113e510c0808ea9003e437c6958f6d1e6e136c35d82c123022a047c282a5088e1e7c2e983231f3a3b0c3948687040e34dc37486690ed60f6a05dc04f03de3e32000c04f1f1a00047c980bb1f32059470281ef03d905960f58f370556013c7c68d9505663d2c0b28f2083db00047c981eb1e6e00dc155804f1f1a00a47ae806d03da3c847a587b109b608347b68f7b11a639bc44093eb10f23aa48658337238252140328efa83db000469e8f9283d7013c0f58f8c8177013c7c680bb1e6e07ae15882af03d6381205dc2ab009e3e346ca8f4b02ca3ed479082b31c090006155803700523d740278f8d0ce2000479b82b1055e38147908f4b0f62010405d820d09b623447ce8f6d1ef63aa43a085050e1a4fac4438e6f212a0c5c894847b07363b0a000c03700523d740278f8d03da3c841598e050f623ed426d8f991eda00047bd41ed9e960aac0148f5d009e3e343388d9503da45347cc873b0dd60aec0238e6f1efe142c15441ed855600a47ae8d95002a002c039807b1d523db47a58db704a20c5c1878e6f27a2) (q (ReplayFast.packedGroup 6 0x4b9ca088c9d0e1a31c46208883198a108422990b505c60daca4c489f9516228c44f8a8a915b038455348a39a22181429b858d176a5284089834d18e1225e67388971515227e1a688431a21225e574865d1a211de61b683e50ef24c1c0e18449141a355a41fc897107d226e07d80248d831b0439588e923cd22669a187e0912f348454587c10a823df2448d09b1769220e30186051a0d163696f818b0b1a4232440c5b5186d21f63649289283e1e8243dc89d29bd0246211809090ef528497781130846301222fc5bb08bd21a63bb81792189216e07187030615215e303860516a1210e386938b16c920fe86a8a8a9077020c3649427056e0e043d347158e3a1c5413047018eee05e4a3546c58d8a1c043a448378e461bf43a2482586d62b2205dc44b05da10cc3f880bb049a04bc16493e920b502ee0dd81850175208e83b946a902b22d49be4805a9a2414c45f86191a7d200630887f10866099c11e80150add1fc6219947c862b0c3c18a841c8fd71fac07180e116351fae61780df16a11f6e30c87db29a11fa605c8e0c8fc310ec66247d182d600921fdc43f1769006e308801a80570fec015402987f600a237fc3fb0dfd00261fd80088f9f0fec3e847c387f61f0a3e5c3fb10851f1e1fd88ce8c970fec32547b187f61f3a3d5c3fb0f8d1e7e21985d281871b1c3d2401f803e030a3b5c08528b91d8e81b933520291d8690c87c923611d7e21785d28ea714dc688470d887a31c2385c4f300f214b2382c4fb27cd1bbe58780008dd316dc68c466992b22a9a333c6c910ae4b422e9c6111dfe08f402283b588920ed406391ea8b1b03cc2b74521a90e1c0c0748dcd08024d9ca23445f82f25352202c43d2169095ea58871b27e21dec15e82570da21d7a1e8c32907a10fee20283fb137a278c2e98521126e522c9b9892113364e544ea440592ca0fec2c68607080a19a41fe845e880b0fec2c68607080a117e333845e8cd3199c2c68619137a0fec2c686072165199e334858c8ba7163433389bd0ba627aa290c58d07f616dc29046e3884a06bc30d934486e315441b843fb87f61632361c0d30d6b05b4a8042558c4a0aa412a46b1a0ee1c9a350ce0d06b233f2348d2f521d5195633a86de88b71954856845b2a011a2e194908c8ceb1a0433f896c87f7278c2da83fa8cd316d44f146678b5616d44ee4663886649f232ac04d236a48544b646158c4a118222ec19f0b39116e692896c87f711741fd89f0882310843bb841108a50fee1fd860313c50fee4de845b12a219541fd86150c3225949738461126e198c490465588b625441fd85e30bca18644d3865512c9198e4ea865d8a6e292232ac42125be4c3c84d816d135e266c74193b106d621b4429945b0e4e26343b98d7c88c3184c095824f286a4c5407782a888b7116c4f5445f88c2117c10e86190a55194e2a981cf0312494a327c1bd038e0ca231fc9170c0304940908024849b112c097824c8ba7278c30b860307f5166e09293008807112494b43fb88c2117c3188403117e0ff41fd85e88b2f1124519440388c2117c8598403080a14aa22dc45b13c5140e21b8613279e54040268db3090e1a244b6445b88b625421ddc28d0775116e22d84610c2610dc2c686170c06140c45390d08b1b11744f8456382f2158a2b6c61d2a11143e28788990abd11764de845d13a9104644d84108ac71ddc208455d8552492a2acc40b1dfd006e219904f01e608f407d801a8a1b183c3df863e88bb117495389f8899f1e540004491890211fc00590c288e701bc059445d88e61564248845b08c2117422f89e30d8e18242dc84cf1122219c453850d0aba1bec3b9896c88e711cc4e3455988e61562248c473138e14c44a884912312167c239845b08ba271c36384cf0ac62a62248c49112a22594239845b0e1e423496f93150892112c06989c7133626bc298856d131a4a3407989210ade163449b458f855217422c6c085264a41122b7c18505a515b63818423256e4dc4426456b82f2203a248c4730922156629889c6892312442ac456390d221ca2acc47312ba1ce422d845d1ea23d84477945089231244490847324d61ce422d845d1ea23d844778f730d8e1b244c9897112620d544bf45478c1e0f4a281d2af0479001e3088433209e001c11e447388e62594281950a892314e424845038b3e172c2818547126d155e3bb94908a8f26f44f1852188b611843058177102a4fea281c5c508e625944a889eb0e1e11244d784dd8f2a064a23ec49517c64c6c43085510aa61d44a3d82bd08fa0ac226bc4952051135631086110c81124622d845f26fa183444b44738c1e11ca23dc6110c7911d6055815888e742f42e589370b8a167c4f5861b08e622dc41290cd137911ce230845d035215e2208c5630bb215921e7c7730f4d0f2631a87fd0e090e4e4118392877f22d43ec43bd9e763d0c2558f3c846b183c3de401f846a007a0dbc1850651065602281b703290ed631081cd0a290ece31a86330c320eb62da8bb28743088458185fe872b1c6c00992b4870b53dc644437f85e603421bec433047d0d86209908686873acc19dc33b06862a540bf8ace868705d40bc8b4886772cac55e8177190d0ce60a893d2800f001ca1d4335800e5382197c00728c90cb600386b08037001c00d4329800e26fa0a6c0070299095e003825684ff) (ReplayFast.packedGroup 6 0x37da404cf4f1eaa12e46fa4005807200143f1c5c912a106fe1129390800b00e40f3806d0ace44544a884a5092a20f40df83af03964b3c2a98f871ede3bf40328005091a222c89b91ab1d8a066c02280a51ce2381c0a3839102825282109c62320c500160028065101106fe41e8951092a00e40368567037e4b3c2a98f871ede1f8c1f6821292a74b3c2a884950b3223d498d41bf892a159c0df8f871ede1f8c1f68f4c8fc712940f382ab015e381c02d848d111e1f8c04691bf004e066c7624213842e084c052819a92a329d441e8f7c8f6b334c6318cf3272a2d321fccd0d16be338c9ca8c6c807301b43148197007225143e08ec48073254424a84a500da065c314856712aa1f044a98ec51ede0ebc1be88871116425489b80391c0e016c8c583f91df900e625284e109ca3d7c7c78f7d007214dc43f43f98c5225444aa87c100da0be425281971d8a12547b7837d110e0fe47cf88e123c64c2c31489530f82366c17c89571f2a1c541ba8f4d078a1ed24abcf7d0a6e1504324437d8ace122c24686a300ca0df21fcd0951052068c1fc8f5f24063c8a4aac6290f8223347c349518c521754036895092a70fbc9d24951832e29d47b88eb9067616cc2df8ae2929f511402183bc928b27f450c8a0502ea294a4a1d0a3242a0c8249fc43f225d090621980250bce062c1204683a1461a0c706491587de3d0245cc6191a9d21a6908859c8bb7478c4b64565892a22e21cad30f07dd0df600085871df90a7e2e486db015e512a036c565127615945438a6b053e45a451593e5087e232c43a912f14ae4b9c31488e50aca29ac14f8a2b087e2a1c8b493e5119621d48978a570efa1dec46187d50ee6140c53f86050c2610cc5059231047a0df43d18a5f03120e7c2f3878100d90a7e2b28a8714fe181453586290b1a282c14f8a570bb61084527843d225e42cc43685df114e21a214fca6b0b1a282c31488e50ef61df414f8a8f0a6a292214fc653072a0af448a82b1058107662f3908c80f716d453c406d83b20f74036829f00f61c542cc92b50baa45bc275493d8b6a299249dc5b5150d24de2da85c1140924c61b683e0924b03cc492492d8c6a27ec29b8d1492570ac42a991af17c51ff631a87fd029d249607d82a8924314f4a5f49178bde034248ac0fb121f00fca804901a35e16722edc2ed0896088447285db28aa488c0e78d7091ff16d468648e98aa244d2469c4212761226e4658875225d179e079889a8bb710cc11082ed088e429c1a687c11b5e4ad438e877e8acb176c30c85650bce22643d788cd8b6a170457145e791324b9c2f348998c0623322f3c7f10bb6159421f86290c32179c9798631061a042408988c11196067c43388a710ea44bc64a8c490a6e04cc64d92df211a05b40c280d3004a127c44c85c9191a11b4a7848998c463e1c2ca87c10e6244ca2f3c43f0c3216d46868c9b0a6e108485a45658bb618641108cdb0a6e181431988bf20a6534462c82ed0aca2b2c85b8cab0682111c44c45658bb6186466d86050a6e18cc45f905329a2316417688c1114e219c973843319c616d43f88cdb0c0a0884641877725be42340b6818501a603cc8628565004a179c236851319a61bec2e488bb12da4ddc88c9420916f0dcca2a489984424b7c44c94568cbb10cc2f6855306fa08f407d81988bb722dc2ed8b9f154a19745d645db8e0a22dc469930f0c4a18a41f785db0b823d347a087c122961c6c96f908d28ae25b49268553284216722edcadd15c62b0c56085370b6a10842ed48e59b5e4f6c4b648d3916e336c29b930f11a60dec46ac3ef1e7d234e3828c82825f1894225905b0a2a073c09748d18b6a2e5a467c6030c0a2e9a45bc8b7173e2eb45d985370c0a0ecc46088cb10a621d496f92e702da2e2c21092b2919b181468648bd8b6a2862459c52f1165126e24d84e891771724012832f25c522e689181c926351c1632993d7058e0ac40ea82a921f61c1245bc7f10adf4c0c2099305038a04c4169856f25b522d669c8e9d12da02f632880bc9147005c0058198913f07a476c489982c6515200ec01d02c647da44bcadf1a2e2b9215cc62720d20ae21fdc1ff2495024604892a707f521de3bd8291057a51049f18497228201a42919501108713ec16e483ba40235ca3c4d2b927f50fee6908d1115160244673878910762d949c5909b07f520ee41d8d110c1e2ba403385031a32247c680483b907e344429c8877193a346422b886f0faa2034438884110da214c3bb85bb02f21c0447f883b108607d41b4878117fa111c0cf829707c121de22b886d108e14e421b883f0442210c223834106da310420e842305c2216a421cbb503ce33140ef81a71de120fe225870e8f1334846888a8b19ce210c0488ce70f1231c22dcc5b908da10423c4ca8b0f122ed4089883788ae21c43fc94748f13279c29c870f08924234662879501a6000422b87890f0a21b443888470ff21f5c6aa88370d8a042408887cb24962234249883f18821c0c974483fa5be058438784490b1a50cc7b047eb863a39c2048c0911a3d1d4e2dd81790821024644b8ce7107e2a2c44f809110ae1fac3a98b6518822a9c40c889917691d4e6888b650e1a521c6204091913e2a2c048909b1a2231040ad83fb027b1814211813c81231d4c4518877185e2ea40488c6490ef181443b8bb49147)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3601e890e8427188c93940a78c4600141b1835d0eb61d543ae82130a52004c8a082cd00d247d416b84310ad2410c3228523234a3fb413f84fb0fc623b400f88f5014e4c9c21c8d0d15ba336ca0e8b5691eb445431485d51dde2d1c6698a6d184a413462d48ed9b0e54022b4c495093a02cc01f83a913ca4cac148452987de00141ae82ab06c61d743aa875b0e7214a408188d51e863d147a38e5d0d2a23e42b48f0f1b563cea294c213000a0332109c00506c61d54293849d0c4614a427c91fb0eb609fc00283630eaa149c84c937907de084c7928f3f1e8e0caca4b8a4a84ab4b6412a48d9810e4992456c3191f2909566b193ed04a9227e33a86dc911b2a3c29a8a7e84a34ad430982508f27227c78245998f261662445d4cb1bf109461288714883310640b590fa906312541cc84c110611b9e32886e684ab358c9db825491133ed4a0a483da21a4b7a3c9c5510f251e3e17780d08183154406044c18c46207429392110b3a1e3c26048318c46149c90891590b39207624a91ec8f1b07440d840c18f1a03023f1c043220517ee78a8fef055e3f320f1c1e31be50fe62fd83f88edf089441846cf81fe4f2a339d09925b24a5415092dd23a9192630c881d29a115962c291ec89831bd439b43f98ede10721bec0250bce03421bccce3067b320c4128caa85eb49846b1421387de3a6a0afc4cd0982388a03dcac315c651a454f4039839e0de2002c03914d6001401c82f51ef900160af800480db16d46714005807229ac41e800500da01ec0098039085a445410985c9041a08241ab837d12b9084e41e807b0072084c6a589211ee101ee01c8a6b00da001441e8039158e259439c82f90ace004c24a871b00f60bd629b8cda80f712947b88f751ec213842728f511ee619c434c848b110e223447088d90c921b3c00f82ab277500e603d834d0ace0fe417a888b094a001403d8d9b068212547b78039111223b4443882905da0c8c036842d06f60be41a4897106de17247c38975067a3e6c34f85651f2a0c7418c87eb0e663c8c01989d7065e09b4755833712451596375872a867b23d419e927085eb01ec0afc34d107901ee03d856502be0fe42e48acd1ef9057e2b2800502be095c17a807a8acb001403d815f00da0fe421680130e3625ac2e4820d04120bf41ab837d0aca4f1475083bd14ed159624f88ac86fb4c0c98284131fa20e8a0afc07b0fc601b400283f900f6167ca648629107a222c252914b1ede0df4443882902be25c498791690c6223044098a0b143a4fec543415f86f60be415582771e4609bc50886731ebe137c7c7407b80f63e1c1fc893a80f7255c03d815f042700143118013014a084c3aa856482bf0fe400294a3150e29dc53f846d05fa3d4a03dc957107a3e1c1fc888b000a01b445e807b02be527c2da950f150925d624a8599033e071445e949f084a18644b9c43f268925c61f88f4c92af01b41fc8005126e3e1c4ab896b926e004c50e8a0b150e01fc212926492cb004c1ab80b892af0fe449b883d1f0d25561f2942885fb11fc34682fc915b02d474f803d229d1de62e08adc87f322b41a6862907f222b43bc8669000a1f046cd8341125a4e2c5d6492d88762e4248dc5df29bd22b61fc87790cd2109445690d3170d22b6334886d10264df45d643f9925a0d343bc83f9261e1094741845487f324b43bc806d10da21cc409889d26fa41241ab83f9123601b41fc8779261e4ecc5fa8cbb18d222b47e585b5051a1724796495385524b6a496d09b0ef218a43e0892d1182204c9be9049115a00140af888a925b01b41fc85b5125924ae2de8cf2915b34340bb8adc8ef32c04456415f8b921254111842d038a40a44a985ed06da358c3bc815f125525462a0853716a922b603688ad0a6e2d5a456c06d0c6a1ed62da8b5e89af181c3018b3e88fb338c64193af1689104663f8b2902ee2aea002c06d222a10440029169127618c446088cb102621d44ab895514fe287452b817f2a2500160368411222a00141a6847d12a2257223ec06d000a0d34208911512ba16d44564411800a01b41a684d7082212543da81c50b9240a423e85ed24f11ed60cb8945261e0fbc759441180da528c2088a6514c629445098a610a5e40449d74411a9462a1c53f8a1d14ae293c53b846d02fe10f420844d7800a259493c85ed12d6135c3da496ba61e0fbc7a64965800a0d3403687b512ca25ac4b885c9261e0fbc79f853719aa2cf463e8825194525c623e81d7038a24524b5c59f158e071423e496592d6254688a83f912a2259431a86310a6e177c2ab8b5692d7167c23e81c511991ed603687b51a96248431a88c1102625a666d8c830fb22d123dac005069a01b43da8fcb0c6a259646588751182204c1fc8951275e256459347b58b7a1ed22b2c5c90ac925765cf8cdb18b2256e29b87da92a32ccc64a9395189119866698acb19062d142df8660915b34345d988ad16bd0d167b08f73095612e47a880431bf1084e24a862308fa0aa40988fa880c3010c90a4039891a43e424580611e721a7c75583451f35001601c800512a2172441e821312b63e1a109c1c50b92084c4a9495b80f6527c30c895b1b52483a4adc8cb10ea16d44ab4959887a44ba28bc5170b01255e5328a53127e289a4aaca13275e2942445ca751ef92026404888b0956499a445cf65098a) (ReplayFast.packedGroup 6 0x29c03d805105122eb416e8d0c851310f421f8b80814f025c03d8051091a11bc1bc86130a9e088c28180a71b5e4ad438b821309f652d2053c4370c26153c00284950c46029c2248d630512510427586db0daa1d443ab83f320fe410c3de846304c10de6028807b012e11bc0028379222a15a2246c8f5012e01ec028846f8c2a107e1bc8b57079f507468642dd8c0616d41e7409795ba01ee151852f00a201ec23780970c0a2e942e081d18c321eba04bc05108de06c403d8605054614dc04b800522d211742118a46836310f421f8b86812f01ec02885c1092a13cc30280970c324c8c186845d0c6204240cf841f118620749bc81f305ba1f543a68781268e1ef204bc60500f611bc27980510afa19842e08b8715fe2ecc9418b7f0846245c22e886d10de177c453880d08be2e2c246801300fe025c40781d102da06c419495008cc301442e08b8715fe2e4421b835916fe108c171891708ba21ac2f185e510c60da41b58b8b091a004c03f82cd015a203c1f8816d0d1d15f6a0e8bb289e70a8c29a852f1a0a0144151853508de13cc03d86050b820f3c5dc44f3887a10fc5c2446f80f60a8c29b852f00a211bc53b812b0c2a358c6268b4d283a33ea237c46f00f60a8c29b805109e615f42f4c43d149d15f602880050c0a0a8c29b8a4f148e115c21194b310da117450e88a70bbe153c52b845f150d153e002848d014e004c22482891ac513ce09593790e5e1cb440e8d630c2a3a0c279874f16be09fc1f7819716661d4c0bc85051da513ce302941d1b12521c64d8c3d0e3609fa237c07b054614d429b8051111a04ac30a8d631d063474a0e8b6880f70a8c29a860500f62bbc0288aa508de10fc30c88cd216511be211890e80f70a8c2978ad508de0a8c29b80511572282c09586151ac620749bc857d0e5a1cbc21a871b04fe1ef4560877300f511be151853515dd119e211845c88c31864479445d8b8242ca1bcc43d18d1095e30388f280a3014466d41f38c4621a2028c2a30a5e334c12b83790c0a2b2c230846f1b5e08843098461256a1c5c24682130bf212543118379203e18a462c8b9f158e11140288109049220844068c8319c61dfc0bc876708ba07d2028c48d19064ad421b861326f20b74196874b033e119c123850319c620840288179101a07ca246d2b50e221c5c30992791b5e188c281887688df1254311901f18b22e7c563844526460c343188109033e230c9bc92110faa1d342ce896d0f024d1a12bc605054614bc1bc846108de095c56286290b82537212bc2a308c20de4297860508de0a8c1bc8605159614bc80f846118b22e7c2228b4519c605dc24681090492207c4098dcd08fa095c611448d99c62d1410d89b9092a188c2b3881d26f2149493c872d0e5e13cc27d8c230a52373407481971022393475b8d611d2617a40828117022a153c013848d0f9e223a237ccd318b22e7c5638445264604243aa937886f3336c151853714d60a8c2978cd30256358c30a846f08c218941118495103a4de490886f50e5e0de4294c43105221ee2237c2a308c214bc29b8a6b19a604ac6b186150c4a088c24a881d26f2484437a872f0e9a09fc1bcc3791689118666d82a30a6a33b21e7c30d2646067c084883085bb188c24a937924220cb42ce42a385ba0a8c23042f58c0e181459142dd98b20a8e4768a49147e23b416e844505ea407c31988bf20a622e408b8109216e1f6c1e78739203e18cc46187d5101a23044538853102629ac66d8ac719560d646118dcd168a0a8c641846f19c513063a6896c88df109c3bb81790ac61e8c3d3838903f24b4401d846f08da1a5c46d42a38c260a8c397872d04fe0a443a68dae854718a415193790baa370a1e7c2f5203e18cc45f905311da0b7485b8cab19b61114123819f1172042446187d5118a1f5c67684c119a60f3c4b58c22879f33b466986c70b82336c31487c10a520f3c33044c1892a0e64260452999c6334c17e902285bb0bd45cf41d1833e07440fa83290d690a8e97886130442188c28182a30bfe13ec29482dd0f1a0ca21e7c3cf11c923b61e488ec92bb21d44ac490f956623e61ac800491db2b2c17a8aa50c32200e580863289ff057401440099006002217ac2f509fe11865248ab8879318143018ad685eb118400284ff11f2245c476887110e61fe444e8635126e0bd41e4457d92ca2b72230c12b1ac6189423084ff14922a7c561890f1b3113fe4ae930f12ed0a8e2a885f90a964f3424e857d0546370480a84ff206d1c7e3e092b51b5e1a1c38f865f0de6471a4bbc3c914d525763128461168a2b2c4ae85c10c6a230440989c092eb373461142f581c60bd24aecacb000a25745a28ac70c6a230c40694eb158e067c4b8d11d19c525ae381941692cb2acca598a9e92bb4a0c00249578e061d1248bc42321a51ff631286530ffa03d407786010552093a3fec6250ca61ff431f82a90c021f8a3fec42f032208e21e4c00511ea245c611895701c62b2c563863507921ff44608be100fe02144098cd325fe125436d8b450a0613aa4abccdb122f001474188f91aea243e439889d119a18d247cca49156523d6002836291db292456e47e3a0b6105448b943488e70b342394569986a2d5c53f881919b514a616e95008513184c21b82230c460b348a082b12a0206fc27c801c808f0a2402580472a01)) (q (ReplayFast.packedGroup 6 0x18be1b683e304ee0e8ca1b8dce8a5714ac545862f1a322c04497462fa906056a094c0c900a204a42edc13f012214ae302852a8b83185c3d7412980a2032409486050a562a2c5b28c412966373463888131182170437486348b8314d41a98d2082531814094852b8c2e16b43d7412995162d94094843d08cf507468c4129869631c2064c0510252119c0948a6b0c0a014404885ad261a14dc31780c90a56308c07188c50ff218a40a7807f134a173c81c452b8192308c6418427025229ac29b860500a202442d6930d0c5e23143fc90e717c20d4429b86050b5a18bc46287f91846439c07188c110261f6c46187d5108e26e462c82e30e5e0c2c37d896d0ee61e8c3d387870f061bfa064c60500a204a404885ad261a29ac29b862f11861f5446088a710261c6c2958ce30a9a1704110896d0ee625242b08cab02da0db41a095010192112418d45c1968a0e44416452b8e3618142d6930d0a6e18bc46088a7102625a4641896d0ee64bac67142b988920ae2233c0910b5a18a43e094ce8573184c98a82b925bd10063c58bd486f3137452f41298c0a01440948379261a339c67685ad0a6a18b446088c510ce1f5c2008627025653ac9418c230e06255c390908d25be034c909870b0a251006028812906f24c3467385ad0c0a33b429a862d1182211c0648b9f29da10041fa834b18461c0c84680d306150de61bc84670b5a2d14a6988c3101a520c65581ab12e1119e0288ce686f31814028815b19ce16b431888c106f203220e6d08d262a119c07781cd29d114063a7875525690ff698a883c83271e540c98caa82530d4c094860500a24c342e08631118620341fe8ce725064b7c233816d107232aa233d08d01de4b7c21b8613044211242cd8329029a007438885da87fb181402880c886f3204c1a587da82532d14302805104364c342e086311182204c4538ce719c615340bb93c9105a157c1fe85010a5503266738c59173e1114a76405181922b743f78379000a1de406480510fca218a028c05106f2001409482210c2610dc8468da115360bcc233465b88461084606437980a2196c3bc812901920de42e09283111e108c60b8b790e5a48c2447c7e508a621ac8298cbb1ace2eb2431cc35175a108c30c845d242e180c65a47e5887610fc5c6471f887e485a1bcc12900a218a438f877901922eb430c843f06f11de60648cda82531de409480c90fca285c0288a49124e254484d873115ee4de430c81091fb51f96064877900a215a484d8bac8ef304a400280c900a2298c60e8b3d0c0e409c40988c121361f945ca4569884a181c30c843f0ad242ca094c05110c6112c0949423033e1de2434c423084a2c5a3bcc0c919b62d5c3bc842525ee3432431c0c919b62d5c5d6877908c310fc30384608fcb18643f24821884e0dac0bc8c068fdf426c02840c980a2426c064466188765072064c66101922a92347c7ab0fdd198630c80c90c0a1a3c41080050cc218cc4658875109b2b2c418c573156520863478619019201445658aef1b52232c43a857306962aca3b5c1bf28ad1a3e0648821000a2b2c5058ab30b7f108ca7344678f02515a0ccc7ad1ef103262df876b0b7e0324515853714922e7a064c5bf000a1814064853708cd03262df88bf20a6186485b868f044200140288613086e423498a92df1b422a6c06481990f0229246554781888e43c2233c61914d6291c21f84668d1f16fc347876b8ed618648b4853710c51dae30286310c6614dc49b468f8b7e001446088130d1e232c43a85bf000a1dac21f8a991aea2c823b5c5bf1182204c00287da8db71b6c5f045bf80a221343b585bf1062218a2dfc8690b7d1dae3c0876b109a2924418c53517711e063b58831109a1e0402888cb10ea11bc8978b8b025a188c39892b123f64bc427d814c90ef0bf4a71476b909a2e7a2dfc6350b7e1daa434c52f0ed5218e55086348edf1dbc0cc484f8f861f72426c6050c321f944188619117e414c85b88cb10ea213c2b9884d1835213e4188619117e414c85b8caa906320843c080510c521c7e223822106961c7a3c6c613256a2c2c2944569884a15a46a44781909a20843c0884d0f1a20c2426c34b00a120c630c86050fc920861a980508f1b2304465881310ea1f6c54c878d16411f6e4ba8b448f1b37342b98b448f032ee43478535128d1dae5d2812d0e624de23b4c5350ed2213495b47698c0a227444a92be8427188c10987690bfe14a415e849d22651d4e24a84450492091c084819f0a4e207419681f28e9b3734074942a8e9710ac932472f8b7e27243b5472d8c0630b238bc0e315e11b8e0cf926e8dab0b3405942bb83ae1e3415d46b58a5e14d46824697a2223692347cb7f1b9a2bfa338d4f9143a03a452346618a6a14dc50445cd96aa14ec5a3437da1f60df22bec4430dc50f4600783d08ad3181c42745638cfa2a22053c065014d153e2d094d889e716ec2b1448d8566231a237c43f1259118e3088066883f0014048433980d20ce216ac2d51d0904763388a66814f1a9c08e409783ce173203dc4a7211d0146028807b08de029c04b828908c50de644c8378854710d438d87bc814f0a8c028807b014e107c30a8fcb14fd107e20f8adc88df0a8c03d80a705bb33cc29d8d14814f014403d8097014e0a2416e8463975a226430c837988ba108c47c8c3485bb) (ReplayFast.packedGroup 6 0x33aa41ec20f015250fa15ec83d057a0a44493c35318e50af6a4080d7124e0af43bdcd13290e2d9a15ec6ef1b5e1df43bd86ef05222edc48b886b20a6433415e8d1e924f249c06b42bd8c260af4978814c924f0a44377948108462edc6899339290e347c5b3875b12da1df43bd82bd0e160b023a6c42b0e99249668487a11a1d1bbe377883d83ce33ac41e8d12921f065ca1e8eb28ddf249448783f318862ffc5768c9f0dde2d9a492c90f008e0fcc5ff8c432112327a487c35b052123e6054906491eb10ac96b48ed8c160db41e083a502da1dcca52404f8cbe013a148c29119d522b60d394b8912f16c444b421b8876108c227821b10d908ae2ee8b528437086c0ba836b04551bbe0ba826b11da3aca2eed41d1a110e1e3cd929b1159030e2d780c287071e543778cc686e316bc8bc430782ba05f401442fb8ef60dc2115c853102608bc1158383070e177418182fb060d23b685c8f0e85230a44689482d905a1d123c6d079225d0a466918c43052214845b342918f820a44476878d256a36bc58593831b5e079c5db861525be173c6e8900b1ffe16c447a48ed8f1a520c5db478d9a461f04476843f0522079c64f8c430a4235d443590531aba347c5708623092a2d9c95a910f0f1923d65878cc0808f10dc30992bb008d23b621f829111da23ce3068d8891db0dec3918b6691b7172427448b7907a0d64148483d85220d4c639883d2966310a090c1210152061c107483d852220f406b8b6725ce327a41ecc4316ce0d6c84680d305c6108448b886d108e0c141358bfe8c7f0f9441e42918522344a1bec0f90c0218fc0e0837c90bf049c01242859ab253ac20a81bb03820b24142929c8e471f04391457b884a29f2148c29119d50eee3c581af0af6217c1dd48ad88524dfa44ac093004920f61b68cf68523348c06b883d069631cc9418b67087a10943e0845506aa21b45ff88130d920a447c780d30dca02ac23a8f7d22f614244568922907b20f469144dd90a6137243ec8751ae920f606b883d0a42310a41ecb671886184c84692df20da1c0c069816d193e215468d4187830e063c012483787ba495416f4723a56a48f46d742ef85de4a7227ad3af20fa2a621d4c5c924dd0ba61d487ad229d087e27a87230dfa0ba410f47a18a9a16942ab45718f4e15c43d040098012060a40dd0550ae51f363cd881b04651f1e24a864507a51ea613d80248f0b067c1634765a9d604ac78091fb244e47b2369c5c509cd1b0608281588d3b182495244dd90da245a06bcaed254e035a195c40f2759087621f9486821f10f41b58e49122d035e57680d715de2b2c56e8ab3043a043c381908d01a60bfc55c410f95960cac56e84dd107e0c8c5598aa514161c0c21185730a72038c4368871108e219c3fc87d710b614440a5814f0e924a243a282e7021e1b0226ec83f086e4234069822115662a94381857310d621b44389053108e1f5ca238309282e0b8456a854715d242445618781158209ac41e432b843a2b72148c60d15e908765598521153d035e5778291043a035c946836485232b2c10e80d715ba183c44a8ab905222aac45b8aa50d92115c880886f0a8e167c3ea8ae90f4a1e2ca418ac285232ae421e84a512662a7c55586d3272a115c36480e701b621ac436887120a6204c42087d72a26151c574861b0492091c08b802b0fba022415a832b0e861424841421d95de2b7406b8acb043a4a3421a8ab9141614e41488aa50ba62b0c82780d30ff60424925892509ba0242148d28d1416044c148409d8ef60624110809d0aaa13e42ff429b8b8a4e6a148d28d106e282a12ed46f0ff508761aa88da8217373c14d829081af2bbc56e834911e623b456582210036183c191843505f224cc5528a0b1556115c364821d087e14e4436887110de1f5c3ea92890e8e1b1443e86fd0d3a1cac47588f10f8e1ea43c2876515860d0456084210f9a097408580d70ff523ce9468add11db0d2c84d8acb153e2a947308a0a918f480c1904681886a1c7434087bc912b225456a8531118e236e45b8ab8918f0d543729450916f2b2c54f9395141522561a4834b0dca2254a288ad49087405c81a84c31c751b4e5658939153d027611082910ef6062424b86d30aaa13ac2ff809d108522562988539140522461768447116d223e7f48e8b0a0e3fe2431c3f126d520f61a78aaa907306ac0d48b8c905b1c849da47ef9536510c0ee47e58fca2cb40bc8b4e8fcb05d40bb8c8e8fc31504512474f91321d3a168c4430f160b423a7c051019234443a788cb10ea115c66d47afa50607323d1c44919911e1e1f78eea8ef309ac72c474f8c2e536a397c4230e5b14d4977470b82a642322edc3e327bd16de04181f68b5b0c3c4f2452b87e23baa27ec77725d504a617987808193032402885db025111760d8912e825304a4064860500a214ac27e845d0c2e16b431888bf1196414c43a90cd0b6e426c5bf93f7172116de74185b68dff306c48b8c508b6f185c2d68631118620348598423183606aca17445d95161f8462084230dfe114c22e886f02b6203496f94eb02da34640cf85b703e91bfe3f08cc508a621ac8298d6711211ba62118421182913f630286e92506024452f86170b5a18c485988bf07ee216427e46e988763a0c1a58a5e829b4234077814c8a57014429580c888bb108c302870d08b9))) (q (q (ReplayFast.packedGroup 6 0x4845cf43b78f122eca194c329060e339c9738adf0c32346458093e486530c1c973874f15450c1e973805085eb186417a94de85ef0b4c62442f58c0e10fc30c88bf1182414c4099047049241241838af485a70b4c0908b8718b21cd49738619087e095c59342d38b6a31b214fc575000104f6a08859a8243048409e8c58839b1e54000878b18f1064e30381928243048409e8c8280e701cc98041938a822372090c13d039a064c09082f50c522d146558607291653ac986879519ce336c2d5878b053e1f0467690410a6a081431682f71182308c42388f4853f32aca458ce70f160d6c3778be08327073409e819283871e2c52f4193853e0d8c002842d083e064c224836d260e0f940e1854927be0c0495083d4853f29ac14f82d3083e181c88388bf1182204c1ab8be1076e0ca465543b78f16216411483b707ee0e44118429f85a6308c97f88131182181c883809106ba0a7c0368634853f14f414f8cd28653112498383e528190b4e9738b44839b04f40e0c74f159504f609e81cd189104f60e6813d03821f1430387ae838307343a78ac0837704ac3138d5929d6102c0dd81c106520f443f182d286fb198c6dc87f1030a17bc1be47c5a9d606ec0e0877b06522cca3d7c425087a1dec069896e8ef7356420a94eb1ab64a743bd41cd827a073439a81212916166e3ca800118a21e2c63841cd827a18a40e682f50242166c3e087af1672522c5b287950b561e2c820892920151ebe314859b0f82073421e860729161f446908d2f1e9a034c1f48bfd0d923e3c09584750dc91e4e30b85ab04ad166e0e6812105ea166c59c948b16ca1e2c2d5879506b61bbc58947698b5616d45ac459ba9161e5400082bd29660d642b7cc410f16306a15ecd110f1632ea090c44906da4c1c1f281c32782166c09041cd839a0af49418792857b1da40e6c1cd25061d3c54f805115be1d3c21e885f15d1073631480510e9e15bc54f8ae9039a16ac3ca8ac30b9e1e2c15e4793887a1d3c0288add15d22a7c57786050a6a185c21290b48ed31e4c3a7805115ba2acc54f8aef15d2108c381908d15c6034c2d087688f271d3c2b7cadd29662aca17bc42d1ab20a1420987c485eb41b496680f501de0bda09ec13d18920bd409e8a4e85eb04f42b7841f0e6a4b9c17a91071182204c593937d18d11cd63a78ab88adf15bc9738ab90ade4b9c3a7456f8ade2c9c3d7853718d115be2b7874f152515be3039405181104f609e873514ad04f639a8793027a107c2c6874f157e14dc89c413d8e6a1e4c21b86130c4e088c314813d211a4c546d092ed0e4615bc065923302d224d209ec735087a014404886170e9e2ab409e8abe8f2710f43c9841f0c2e16ac12b8b328f271e4c59947358fd6225c492800525ce0244a64843d124e109439a4927a5ce2872492c43d25ce291c53f94871439248ea6482572166108c50748f98b56024244bc7eb0e9e282a42fc61704ad1fae3f5885f25ce107c88a8b01220d217e3f5841f0e9e2c0493a854f0a6e2b5a3f5c7eb25ce445442f8b5f0b6a2c8448b8873113a535c5ab485fa09a4e5461a482f8b7a16d467d47eb887a1d3c1e48051012216ac30b874f2166108c55947d18c2e1094303843d0f6f16ac85947af8c0e302440c94cd27723a0a3c9c607272a413460647358c2e42cc2d08a868bd753cc39a93328bbb027c10387d08977217c0ac425b82be096a25ac40d24410f5e007800b03c9057e1eb815f10850f5e25d84c70992389a150c2d907e50a4671d94bd096a38ba12dccf51c7108ae7ba8f89097a3d5a02bc15523de149a011c2910696249402b85eb03ce0a44011928304560fc412d85dd07ae3f54312909925ba0a848d380770b3a002c70f8a410f2508ae11589250522008c94185eb0f5e4c3c0f38b670b9e225c68d8fff02ee0e7c77247af80462494148822b086a17c418987b687af079c3ca8b0f0b9e225c7fe41b983720f5a2eec5dd04b60a349af8bdd0f122fda2eecc55164a31ac942941c84b7329c942825a804717ac0f3802300ae0fc44928f4c84b72cdca0e8cbc80af0d54148402385220d2c2f589250f5e08ac1b688f916ce177402b84151b360a4418d83131ce2008c7ca40579e9a366c115829106da17ac21a945522322f2c1e280011dfa06940d0837b086a015c3db839f073a3b1419081e902ae381a02bcf3904b60be418c87eb1e46039c06d87ab0f6220d441780630812015c4918dad1ebd249649387c0921f480c00f48f997362bec5d89481283923ce3cc80008bbb336414485dc912f079c44b422b84560d2c14848c7a66a231a306c36b0f1908ae2f587af0456079c1f788f8845733ac11587af0bd618349878b8315f6243c5d8460d8bd6079c496943d032e173c306892511e524b65978c97188e243e21e941c8c1b17ac0f385cf032e50f4479860d1b120ffc21e8ac918d523ce2f581e705222d842d88ecf06aa0fca115c5eb0f5e10fc115843f121e2d6c4798c96921f10fca0e8b6691f3079c0cb890f1d662b6c597449b8b92126a45bc1bd11f117ae45b8cea85ef0b242f685eb0a2a093c20981250c020bdc0b548b7916e344a493c35905211ebe94182908ef7027c164429198860a4467546ef851a53ac9d98fd3040a3f7215ecffd06b60fc2148c2bd0ef61bbc14887af0ffa0e0a3bdc2910ef610f449342bd857a) (ReplayFast.packedGroup 6 0x426c090864b0bc617945908b39021e2c9a325d09b0242192c210845510f621ca325c43d164d1186a4184610c96338c61e8cbf1a1a10eca43464ba136048423093af0852204c43688c10c96153c37f870d08a51bfe987812111a61bfa230d09b2916520c2308b648c97192ca458ce68c97004c66d8c230f9a320a2bbc78b1671118623094eb033e2c8459c8b45164e245c840886a86d70dac1c3452987ae13b484e810488c3426c090401388c207049738bc506f6004c018856708c20704973876905a6185c31888cb10ea14a448b8b448a5311840e092e7164111861bd80130062159c0908461175e3594465887505a614a448b8b9e8a530dec009812116fd11861bd8013006216ac1bd8461002600c46b288c110260b4c4658875122e2702230c37b002600c42b3818305a6185c230448f9162185c2a685770c0e14d4073821f0f561f3c44386c50e4a192c247877508da16f2230c44504ae308a1e4c5ab23790eb643e88ca85eb0fa4217836d199604a49fa9075004907466558443035e5444671415d8c264ad4388852881cb4b9c0e0401383824b9c84d801316fe004c072815d0fa1060e2d5888082bb004c191815d0cd230f44c482f482bb004c1e480e580262c842308c23002703940c1815d213603941d68b9f03a2426c5cf8baf002611bc40c8353293d074684d87170026056c31888c1102637345d640138382111c0e8835300251c5e237948717590576072815d0307426c57f415d82ba426c0728bb90a422eb20aec0e521362e7a08dc66906a62a1a072c7b501ca1c5c5af40e58f6a0c8c1bd81c103ce1f6c3348607087e18646ba89c510d621b48298813208e09244ed805d02ba039406c818302361fb43ff47db8f6a16d430386ee8f8b10fc30c85b504ad1ed65a28ce30b6a181c30c86311182204c8ef47178c0616d4377c423224d1526237845483a30a5c83540138382074400992e70a92528c2d587b5151515260e894c90382004c21886ef0646152430c8631119621d438b87c50ae6284a3e2c6190c62232c43a83230f8a366453547c594b2296c48982f48e2f28f45078a4312220bd22a4c54903a3070497381c103a223e41b780130f8a1c5c6a547c58382004c0e887c511f20dbc334871725151f462da8b1883a3070497387c50c321f4497e81d116891f463e28b210c3219a47c147c5a1360eb45bf8b9f280a2bfa377c36d07ca1bba183c5b5060d1ed61b78717865e040c39946ef844e50fa2a4d09b14550f5638b918f16f1004e37787b5127a0f540e0801307ca1bbc3da87c508864b9c26b86190206376c08488b90a6e152459e47b58dde29ac0e092e70dde0f5430c8fce8ddf0f5430c81c125ce10fc0e8859f0dde524c211845312e621b40cf8813042205b482488bc8ddf0f5433481c125ce1ed40e843d583824b9c84d83ad07aa1f443778457203d1bbe84d81c125ce0eb437743d59f6623441ea9405293d1bbe43688130ddd1f461d68631119621d422b8b75123228823e2c5b5194917660d78972844f0db49fa8129030d004e1b380131e9904a611381288b7b180c2a7854d239d0f262da8c1e83830f241bd81c106960f24002837b038216f41a086290b9e2b7c6c245bd8792107c3a785d8879301442de815b0e9e0f2456f8acb0c62232c43a883115491ebe2118b208ea7111c14e89308e6b2e7c1db8afe8ddf2bfc515902716fd0ab62ec8ae8845b181c97d822c851f0164156905f051d198e8f884e51f4518d677388c08c5712cc81945d98ace1e5488280008b83184c0b4896c8b332f949fd8b068b2b16642ca45bd86f6426c0e042d1a12206bc82988bf24ea441c2ec862b05a10706018874f0382159c56f83c90b8115d63a78ae8876718141d9853722d2527c3184549986a29fc47f92fc860f16f461340c9813e2252018c03105ee0484183854901922ed49738b652176186421e82568193032457445498062339a183c03102422ea466b830716a2109442b8d0707a316d48934307a5ce1d3c56c403180620f4417b8051001215d418385490c0a256c31a8663086218642da87350156004c37787528e6b16f42da928b2966309a377d05310d6245c61e46638c32181431888cb10ea245c33184251641198e30291268c6b24ec2228619124515d601883d105ee0024183857506b215d488a88690c6a24ac89346358862186402880ab00261d4c829886b122e30d22bac619000a21a4a778a7e87a300c40048307147e336c2a4806d0c3218c446088130fb500c609082f700120f44183803106b20c1c5d68aff29662dfa018c8cf006115a62de8d008a930d6420f43d58b6a2dea018c00500610eb6303860315f10ca63198da90fc100c65158aff209a2dfa004c2f702420ca41d683d519ce111430c85490ed2181c2b48425138a1154435886d20a6204c124904715ea045408b815d006216d44ec80088a93339c30c844504ae2d921fbc1230a490f561d6812106520f541fb81d10b6a347228ec5b516b90fde17b84450c3201440e887b5084a4a6422a85350a7621ac8298249208e04240cf83a90a39074688a81d087ab0eb4090832900da0f5417b40e781ce05f411643d580a2135c222932302120c3430c8631118218a4671819f0752204c3e08cdb0fb621dc66943ad82420bdc19483d117720eb421e8bad15fe14d421291dc87a3)) (q (ReplayFast.packedGroup 6 0xa467180a50026064c010802903a228fc11b850309ae407c18385c914d6038c31888c110a6211c641877703de125436d84e6860f18c4460830719c614dc0718c830eee50c42368cd2860f229c5288a6514c21ddc297846d29ca1b0ca184237805228fc0c982370c622304429884703a2029400984d7173e29ac071895b19c6320c62c877706a207bc5f040a5805207440c98b950c323354a6f88c1114e008421b8613005233540098c7d0eee28fc96f908d1b4205b40c280cb014907460e880210052337424d8d4a83a311f40148a3f0042064c00992df211a05b406983070936074430c86311182214c43388a707a2338c2878c7b0eee4b441ad8bd687a30f44670853b19990f462878cd118f61c0c29a877721f90c1e01092df211a06dc049850308fa00a451f8193002608dc31888c1114e135c1e892df02da0c1c63d8ccf296e333223ec0210052064c0098b9518fa335430c877729be230496f885302da4b445ec835b08f9029605285608a771814297862d118a1f5c4b544618eee17aa1e8c4990767017c27543a98eee517a183d2df211a05b4069850f19c508de30b8619173107465cb850f1725060e0e88ce680530c1c0c183b30c3208dc30283a9005218cc318853729250c1e1d9823707a1060e01083b3087e186411b83d10c0a0ea4210818309360c1c8594183884210fc30c818321650ea611b83a887a3004c32d83d118590ece11b819316fd08de1d984610c0a08dc2df893b0ddd0ece0c98461046e115c439889d076514760e59064846f00842308605046e108c28e8619087e126c41790b28a3b008496f908d046e034c0b684610326126c5d9850f1749126e96f908d036e024c281849a8a1f1814297846d0b661474460862d0bc2177c287451d90ce229ca78446188c2226447f86ee87a3180c1e844d7804211f600986290e4511860c98bac87ab1ac49d843ad8c2e1eda11bc237027e02440c9842307aa15cca738873113a0eb21eac15b119e2eb429b8802846f0f540c98013046e28aa1eac0210326108c00983d508c2220c01080130c521c8c28191270b3e15a484692df036e024c02f84f088c3004c44c819300420f5421184458b56449a1eac15b119e2ebc31888c1114e4b7c0b68bb5077f2e2ca5b8bb2875b153c686423781222a1c2a788cb10ea10fc8978a56814b152c2a682370c460242010c0a50042004c6418249867a338a119c44518b102965a28021877e029411986190042042421f824920a621ac33483ad002644bc51d43bf846618640108109087e206a119c19316fe064c1d680a50bc6118411943ad8042189c30c8109087e0924829886b025a0eb48979053117e186400994df181d0eb621f8917225e0bda052c0210212004c38b8619087e0924829886b0ae644bc58a40218326004c01083ad07aa181c0528b75147a30746058619050314dc1df40a5832600841d683d50206004c5cf861914d6037c97c8e4b124214dca548c7d015e02945ec82810ef10f565a283ad87aa0eb4334819308c22dfa1d6c3ad07aa00840098a57087e27140bf8a86875b0f5401083ac87ab00840c9847d02060f54590842329ce2d5a1eacaf707aa273223ec02114390eb60c98013143e08ce19e8a26846306f401240218042338c2da802109ae004c0c9847c8113213c044411b84664d9c47a40218c4e0084118811b0e220ea60098c14823708c41d4833d02363434a598c6c875308c400987c5193508c65af861929be1794014c43f1135008631386190dfe445401083ad005208c46198c3b275e204440990531182411c2a788b3033e30fc9378c2884631c34a878c2c80531bfc3139115004210fc0148231290e342a118c021222a0cf41d64029875a109421f8619027e15cc290886b10da4a644e29053102614ec0b6817f02f605c48238249046233bc4e5819f005202ac10a83a90646341c1af909107ce32d21d6c42500260eb4606872d18250eb630c8013075a18c4319851d0b6a326228ec5730a4214ec4358c8f190a414c2d090470dc63242010d1150e5e10840108b170e5a2c7a010d1150e5e192c1d6851d222a186431985731b5221ac6a885cd20a60084937472f80262cc4596872f16291c4619e8c3c8e1b10fc0bf89c4875b10fc1d646278326189c2f146ff8b3e064c009870d0b3e1c443138619087e095c2cf87110dfe189a38bc19315fd1c462cf81930bc6186421f82570bc91c3626b847da03e18c4460881308f91bfe5e2864b8842449a313c19315fe0cf45d945e580262cca2f1c0131715066e0cd822521250efe1df86328a7b19c453f40c38f16030a163cc41290e3442162c44b04464b7c30982c5086e06146d082f3083a488c49a88b4832714f40c985e3032614f484d822325be184c98a908d086e06146d080cb0c4e0b1c0b4893506c5178e06693048a7b06ec0c944618c0e501219ed3af102623042da891b0aad0b8e3bb93328327064c171860721360cf46718c3d209a31b219ec19308c22a1a171cb5f032711842f1864b0c06004c2f2881710261fe442588c10a9e320c214909b067a02446b18c5914d6308c08482e301be064c0a587f5060a33b429e807f04d6334ca268be0867b004c19e464b8bc6118484d8121275e204c436817f084a192c869883b1811192e2f489c48bcb4ebc52b8d731829178e5a2862720c6) (q (ReplayFast.packedGroup 6 0xc430b8009000a2eb45158bb9173e2054194400580a200ac0108013038202fc30386290012001401882ed085a0dec3e08d9b030619a4090405180420704018801300a200ac57f80bf05a22ce205fc2250251008605f8051004200ac52b8b33190619a484d8b8a80430394466802081cb00842d5803080db173c75d4021817e014488a849b0056044401080310c2e18c4465887500da234c073834d01c9039e0288b3902f632fa072c0510936044401880ed222a185c31888c1102601b407380e5268600aa073c43f0cd226b45b440e5821a2eb2028c49b01ca0144552909b0055014607280e7027e01440488add0c0a186429b8633117e414c8488ac3119621d40e0802b109a0894a2b413384421e02072c1390056008405d8bad005600841a681390056008405d80310c0a185c07385370c662e7c465887501ca2e2c21081330a9104e60738899027200ac1a68020827304e4018802b087e04cc09e813f0042001431487c121764ad418681af18f2063418e9500827b10fc30b8421135a17646644139804200ac1a6813f02724b9c641413980420014018802b220e42ec45f88c320a61f548488139026632fc3bb9209199104ce01082ed0c52111c099864d0f82094209cc02100560d245f041338266184c17684330442111c11290a728aa09040e9829d02720d82073c0bf01cd04860158a5714561e041688a5e81cf039c50540318042002420f402b89360484018802b027a04fc20f8193157104f6018818102e50486090849b006200ac12b8ab8824300c40158567027a00c40158121152605ec55a418180122ae20b9c031049227fa0adc17902ea2d7a018c49b006103b6543817b143900c60158121006203b4088d115017e014454f8add141608dc14040ed817e008420f911500a200ac0769411005602fc010841f00a204843ca9107000223042bb88130852353415e40eda8220de2036c617017e2d14671839102fe16841164031817e01440488617113200ac09080310842095c21e8adf216500c612b8aca805702fc015803109362a92018c02b1766008420f854f119621d40158457173d00ae018802b0042107c07380ed05ee07440368c6c81db008420f91150791039e010841f150e153c465887508ae29aa015c02b0063126c56e8ab9100a282a015c61300620084151877300a2186444c90bb0c62232c43a802b237a0c1a015c6191132014485d8631119621d40488233061a06b4991822909362a1c53f8a6b123a293c29782ad08ba0454238802b0ffe0602018c0311772039c12480ec821b1f6457f40e78062087c467805102b60ca445f88c11026229c16e82d317662eb44b088c50fae1fe42a080e504720384698814b0222043440980e70d8a1c940b942dd9716233c5d687d915fe50b41df421f945600c616e82d30062087c17794d120a622fc2a78d1c85df2a3c10fc2dd05a600c410f888d03824b9c50e929914d50b7616e82ef0c3231a463a8da9119621d4183c2f708ba3162177c8051a2a22644a542dd94d629fc3028a4f00a22a2c88388cb12ba295a094c42d07ca04a4113836d07824fd43d4421fa9a2150482988bf24e905ce10f85ab102605cc3d8848f0f061f2a036c5a100d90ab62a7854d0b42473212bc58d0041014602880050041092620f80208477032c0b442398c062c9c57f8b570c921dc42d0841f164108de30b8ae8842b15dc5b241b5a25242e411d417b8a9a16ac2ab41718f1632aa08bc17502f22cfa07cc1bd24a103b60288574817f002424d8acb0012126c05f805115d20704560842115ba181422240bf8012126c552800900a2126ca4182ac811331642208caa801300841a5823905ba03e431487c1001202fc17b80890062320c30c8607084a328420285351929022617b823301f2090c05584a50c0e079c09f85ab220e4c8c18688c11196045c08a81ad102621d418389b919da336c671853501ce022472140bf801208cc07c8239046e092407c842906f6186416e80ab0c0e008417781e7027e24fc1be887312e634bc12b80bf06aa22740cf805d0b3e27140b6817b02e208541f683af036a201c3f387ab01da36a44fa4237801208cc07c83ad0491002611c8021067a08dc25d800908aa06c45cf44bb846e2e2a22ac33d004208dc07c8793173d0eb6214860707590cf607c833d00422ecc142c28501ee1dea1bec61920ad0c1e07c84250362115216ec2390c521f0416e8f7c84730d6401040f980420d64183802101f210cc11c81850fe209c407884ba860f2d145b4837d060e445430c84210a962d5c29a8405164d0c1e0108aff0256520ca4582850a7603dc29a8475060d0df65b4837d0c32258c5ab454b869600821bec021046e2bfa183c021046e0df429d860516ca185c5a685a90c5a232c43a83068a7700841be8b56844f0f94113452f8b4216f2147c02d051d143e90c88c685bb1ad416e425188660942073c60901cd057e2cf815e8577112415d44e79b6a2b4a119c43f04650896112889089af0bdc62342ef85f20082018c37b00610b4e1bd82d281e303c4177449b83ce1d3a23ec623120109461108250803b089400e43d185561a82183cb4508424ec459c4237869604820e8cb57100a2c9a03bc077215101b6214860302fe01b2052c3d7041d01b630c86350c6100a60b081e4804300a4611802900da) (ReplayFast.packedGroup 6 0x2449828073260502d69638c2a815f004c04881eb002102663818b948023004404d801301220884309908d0cea02640578daf2616478c05a889e815f0044057896d0eae1f02057c01101324c2c3ae889e8133004433a84370c26004c04885c9013236bc98591e30265026600980910b92004433a87c10eae1b4422c896d04c215443b3913480234b7c0088207041602bc22d815f03a1004696f8013012202646d792b50d0e004410481fb039900460098091013602646d792b50d0e478c057908d0c26088400880b5a96a033406582128023001422d81b300210266057908d262a026c0a18099288602d204cd08d262a4b7c0c2814301320094065809b019a1f040fd82090c26004c048822110c216243aa8690828702bc22d809b008e004c04887c10306085c0e481cb0382050c0ce41c185be24d41a8930b213d060e00980910136060a0cec005225a2fa20c1d08d086e184c11080cd1b42032c2fe40af886e184c00980910b9202bc6d792b52616478c3438133833a23a43bf40af802602442e492df03a600143e08739094a423406992df030a4c5404d80470026024445d80c70a064c140f7807f015e0704a4089350ee61eb400281331e8a3c3c79d845310da21c40c187f9267a053a0e0c1c11e1d07be846931525be061445d80cb0b92184c11082170b1613ba0e9c207289500460088a7283a30014681415f84b6057c0e88843097e40820e8c4cb0df107363bf85510ece474a0e0c005184251e46404183800a214c4238a55148a07bc51b414384b6057c7fd84c51fc104ce0029466822750846be4111800a2ffa079c6c7219d026e04d80e78c22004c93d8090813700c400280e7000a008401892df030a42342f380d302da140c00980910b1a4cdc4728773013603cc62f84d718ce16e463540f3800a026c99b80f317122eac5d885b91745026e24f809b11b503ce002849f193e00140898421127e53bc3fd886d0bae177c6898d1b0a66229c2b08d030b3e026c27440bb88420f52009c0132136001407992e1076203cc97080bb0026044417a863e8177001407992e1085e004c17680bb02660ec4088c37b022204e2079c0f30026050c0c185670f7e07040e640f383a203cc0a186110ace088421b92df211a03346d081852886032c30f85ff29561492079c1d101e504d664d8c951942247c64640f38306050c00980f32592050a079c267002e1fc43088433047a413c0798209041604d444f8349062e44b45e641d188c6050a0e0c447044210dc96f93151b5e4ad40c286870efe0dd485382f3004a190c8ae93f48307050c95381c10306050c009883f03a22e440c98bb283a30ee430d8421199225cc6a48cbf10de1ddc23187d519661b1c2b841c18306050c009883f173e32ac2308ce283270b8c94888d28307050c93b81c1177207040c1814324ee074496f908d02da064c5bf8b7302f62eca0e8c013088e49dc308822108660bb411e834902da2ecc3bb81d111fa214c10f946a83a316943bb920916e507060c184210382347496f816d1a9221b445394b70c1234520e0d08d03060704009844702861844110843305da099c11e829d069205b40e981d1043f0da4a2a41d38c361084543905708ae04246868bf910e20d1c29c86c90fae45fa0e8c43f08421ddc3c64183830642340e0c14306ce064e0098ccb086e111c308856704420cac6d090a7019606362aa948c8307050c308801304ce413c219823d19c616942b38349053a0884223843305da429c18b8d7d26161e4432a947f0416081c7058be08287050c0b94181800a0e0a0bdc7770b4a199a0a2c0051a35050e009814301760b120a1c0050026159c110803102f633ac5db90d518861084a408437008e186c1dc8d75198e21ac4369053108e45cc084873106a22ffc1358f150006050c0a283051c120b846f5417b800a00c400980e7869a4352009c01302f64b846248181030605ec0738362830705ec400818182f6004c0c0818302f6004c9708b8b0c36044c7ed4183a5c2320a0c0c17b25c2004c52b417b80264b9c0b9c005193d04f600283b0827300145414129800a337a090c005192d04460888005076228a44058a5c8223001463b880b17110436925851500e7102c9764013802601ca05ec77707a901ce0028c7300e6004e00992df030a039c84684370c2218842b38221100203346d0924b019617fc2e080bd0aa9039e3df84d480e7039c01080130842159c039810d017e434c43787d5000a4a0468d410d819a4c1a039c00525be05b430980ed08420dec2b382a30ee64c2c1ea91a1198e03b430982a30ee64c5484680f305924b7c0c285e702da1084224807307c20da441190d281db001486a40e7802600c4310861101ce10dc96f928f0a1a4bb41fd40e78062004c400836281cb16bc9cf40bf800a2efa010c00519d5004e010801300a300146394021a54e0082018c00515190086009802118ea31b4231845b18c6247c6344021800a435452640138026008496f816d06f62ecc4ac886d114e0efc015c60917590086210861b29de2a1c96f816d12b221b445394b70c1229fa009c013000a4a9c675401399c629ac002908d01a600845cd861b00250086281846319a6336c48f8cec8027001466c8ce918aa14e41c9400988161452002c02b21360084009802b069a014430380210382))))) (q (q (q (ReplayFast.packedGroup 6 0x1094456405d827e01741fd848e80bb3474092842500ba4ce4577412580ba1e8465085a50a9a202c0e481250862182c212843f19920f944768227188a09dc13d8d2f1e82034c2e592cb2146007c68a4227a9663452092c05d0f423284405861b086210946648c7507ca0db41a58227107a067c4b9405d97720724092862100ba3414202c5cb088101762528bb903920494310822308f2159c02e94eb1ab20a14202877b0eca104c205820508e104960e48bb91a3a04fc5778125083e067c0d587a3209511e624d813f04520fec23c449ba5920722247c1c90c1e42f423cc1c908f2328423a8b6888f3159c1bd847900462a7223cc1c925be035c28182090416172c68a8d1d1a0a0dec3bb846d1fca3f7c70a930b22c2132c7f14475a5c2035a1fdc12516d24b7c0b6894117710cd6650817916b904965478d1d0392520c0924265885a18ba092c62124d6079c2b38cc916d231d4308928d188a140c26e882119420534092924b00f20fec292852702fa13e49de41ed83da032a11dc093013e080c104815702aa0992024c049246d07b6a458285066a49ac31082230e72356409594eb080a06ec3bd87650826102c0ff82050c8208ec0f687bd1616447c4a641eda616478c25181ec82e305c4673447183fe08ea222ccd3019611149468b4d050a118e56a845d8f1233ea222cc2b19a6032c07280b5088a11665a6908d08ab034c17f444599e6334c06580e501d20bfa220c60f0c7910163b290bc87b70cd43108611036e062c3009434874f1b1c3648be681cb0f6c072926b15720e9c20284408287050c3214441a9d6067c935841f164d1016202861524d631c220fc425297110162b3926b2906166a1fdc60f0ba244021d3d26b18b108eea62823b074d03960dd828529160f6c9358c5918d231c4604802307f6039463143fb8e06356420584130ef6522ca75833524ee129429885a308da1d9490c8763226240649ad820527190f6e9358c6c867f089c1e04077a7e601dc8f842338a7251c2058c1d3068e08cc19f8083027a135c0ba8eb31be602c48aa43d58ce2037c5ab43c99abe34b40f48d68877f04f416243b98f4204a21d8c13d00610eb60658364862b113418a43a98dbe43649f14201840217720b4c4310be2112431082230c1e0db432f86570de61bdc3c88fed0bfe05a42aa83db1262005c1f182a4872705b40334005800a50f206bc00501ad0e160028384870f00142a14383800a53d21bec00526790de6002948086eb00145754371800a4c621b5c00525090da60028fb886c3001452e4347800a293219fc005156d0cf6002854486530014534430d800a29ea183c005189d0bde0028b3685eb001463b42f3800a32e2177c005195d0b8e0028ca685bb001466342d3800a3422168c005171d0b160028b88855b00145cd4295800a3362140c0051821099e0028c9284b7001452a4257800a3202128c00515d909260028c18848300145be4239800a30c211bc005187108ce0028bc2845b00145b84225800a2d0210fc00516a5084e0028b2e840f001450d41ef800a2fca0f5c00518cd074e0028b24839b00145db41c9800a348a0e0c0051a2506ce373908a835b2bfc5b290cd153d06761f98183812e3aca0bec07900d613aa0b2cf6b1e9e349c75b41519d723af42588eb6828f3de46938eb8818f031c0a88b1c82871874a75812b0aca190206cc61b0352169ca1c40c3884a4ce205ec06f0945023628c858080b737cc787802d05563c94353805b1e76023474d84e31e7d02367878df31e7e1a9c01684b321f22214443813f028e20a472e8049018e1bb47a28677067e432202dc6a7095a016c9ce8dca80b70aac0618e9b0d4e4e64256867d00b600b43ee882710f22eec0468a1104e611e407182f902f2397405e8eb2818712b433e805b005a030c23c80d90fba209c5dd808d23862844139813f03ce397417c817915363acc022886481b312b42bf40c38d4e4e7205ec04526dd019e3089108804700140118067018649dc935860f02ca257c05e8c9c8187019c0d98c9c80cf032c02ec05d24d649dc03380d901860396307895e81b349dc0b2814280cf0174935806701b22ccc2118c49192a434c99f88f481b30594650405d80ce060c02e80d901ca2ecc3cd8387115e0ffc43e40e5887e521c3d08d0c81b32bfc21f8d7510d621bc42c87d529e62ce45af85a50eee1e9c90480e50d7e2c4c5a680a907ce172c10c84f1116e4d4a02ec18300ce2ccc5c5873908460be421f861b0afa35d4435886d10e2414c409884122e6091c084805d035a268c64d860b1d92276c0be80d301b21eac23a8159106a323403f80a90d8e2f341af82b506460a541b84183833a4a9c0c1419da54e328209ac00516cd032e002802280cf0014011860f0266032c0ce8ca100ce325464686c70a6204d48578f72833b0a140c1819d036734645b284f5176906760d9834b033906ce00280230c1e25644368067226242f4453859f03662d7c5ab8b4d0c120ea20d9c79b19f6343436385311ee60d54920419d964e1e8463641839a4234743d08b68817b10840a180c31a322d94662817f0179030e0618b3903262d7a061c0c312b231441b58c6c818721b443788a70faa1e6c65f80c319f5050e6908cc91a3a0dac5b440cb982a032c6204133800a4a9c01140cb987a1e8459040738026) (ReplayFast.packedGroup 6 0x1eb4216801906da076c019831d03c209ec1aa83c3078a0f1c000871d00063cac72d8ee91e1a3c9c01b8f291f7e4a1a019c0331e3e19e478840338cfa19ec7ad400386b207bc00c871d03c20f1c00083c50786032c946809f063210b41b687ad0756497c0b681db01ae0c7413d837b075e167c1aa82f9027e08ec03f8155022e46b426d81f9094a1714406800310de115c66d8289055e209c13a84090066397a157c8332196018c87c82af1ec90a267788eed0a0e394a11dc6a505124d8411d8de685133c5472c8def1e22141c6d184bf06d237c49128f1284771a949b08dd31bea37e4283803703d637dc7df8df083df4b5406541e18032032c1ac8355069607847a28f3f06da10b411d81ef1a2a046428293fd078107be3a0873d1e863fcc7a341eb97b22c243c48bee83c300641b6842d01960c641d287ad25a9076e90183ab0d1234d20c1cddf1bc612f46f240c38a0e0da200cc0cb0186027c06b827b06b20d54946801907e204942e28be108ae3cfc43688130b3214c460041258f2a0004083c40117f900661aa8359013e09ec061834b2766041c00c83f10ba2198c08cc3170632243a00cc5c50dca0fc47d1831706320062083c35504f6041c08b809f07e20d2c9d98fa3020e09ec1aa809f01860d2c9d983f102ae045c08c84e11a7a007a08ccfa31a7a428c00f411789ca4902083c355013e0fc41a593b323e20d5413d834b2766027c1f8810701860c5c18c801e820f03c49018e0c81e3137c92040c3808209ec2cf809f01ae030c078810705e6328c94685c5166a32d4656842511b1041e02080c301e20d541a58673013e041c43181ea820f09ec02080c301e20d541a58673013e035c1ac928d0b8a0fc43728107172a2bdc5d382892839041e06b81a71dd6076c9fc40f1813e035c1aa8bd916de07bc5e9928d161204945f740c3813e035c02081df01e2032c9468107196e2cd40618b8c820f027c020835501ae03dc0ef852a81ef20e40d38ba881e3027c06b804106aa0d2c5ec8c5319462e540d3828d27663ba2020c34b06aa0d6413d804101964a34078809f29d6520c0f080d701ee0c5c0ab8d590816104c962812b07e2041c0c1811881ef04ac2cf815900fe2d5c66d842524ca3432078c0cb0082356420a840b29d6520c13d809f06b20d542c285c50a1e1b941f88d15077a1112020c117013e035c6ac84390816104c1a5948306aa53ac962812b04f603c41ac83f101964a3402080d302ae03dc18b82a90f2a24e410a900b03070fc431d808f1c1a041e1f8810705d2060a047d2410d020ea2020c35901960d54a41809f01ae045c94683f11ab210e420a840b08260d2ca7592c5025609ec078815923b2223c17585850552151c18d803f00821b9419082e90f5a025c19d85fb011e486c298838119410bae3ca82eb042a24e479d85071e7d045ea4194eb01e2045c07b82a9062b1e5424742e987e20e8a08bc315013e035c09594eb290609ec07883550552032c94685c502860c6c1f881592326045c02082e908210c6e13d94eb0b0e03c41548d59082a102ca4183550256027c1ac85c502861b941f881592326010419087ad1dae3b543cc8ed0862b027c09594eb290609ec1ac8355069607840ac914309b6149c8ac848e85d73fdc74485071fcd0a16372815e84f70d641aa834b23120eb2138d1890195080606581bd8c3e10120b5c60f24f5027e04f80ca81e71a3411a409fa312032c2e580f306b20d5404f820102d61b1c17e86e503790806100834b0196172c07981ed089a171c3ca860f06b20d54372928d013e2fb40008171004609c413d839d071e37c46d8831b25b2056213dc43506aa0d2c11a831d0632056496c8df084e34fe48969473063234a2100c0cb0b9609c4669835501964a342e385cb086a09c45f683590dca027c01183e506da44b41008317063211c2138c0f30d8e032c2e5843502d60f941b6820106b20d54372809f037908ee21a93ef046905ae06580f30b8e4a341aa802317c21b2c065928d0b8e008c67180cb251a171c011859f251a339c5a28903190503ce1a5835506b2027c06585cb0dca4a3413d828501e633446708bdf0b8e339462b8b9d077605ac6544201a146312a0b5c7a104020f9465040f38b961b942e380f300ba2fec366816a84034fe48968faf214620220decdfd1ee612fc7aa416b9bfa3dcc25984bf1eca3d547d790a31be103ce02e8cfe813f032c307927b04e2027c01180f2813f05ac055809f040206f41048478837b0804065860f047610d40aa81570156027c0498355069611041bb85f30bee1e3c064937505d6529c0de831507450806065815502ae08341fd83770f1d03ce065860f06aa05540ab8093093603cc1f6820d08820ddc2f9878f01920dcc100449b841242f211dc23b2201123e0b8800081e7027c05584810196183c93d816b04e2126c21a815502ae0d641aa848f0ee608d469e80030dca03ca24dcb3b199a333c3d08c7a81e7320c1c080f31da1123e372841f0f5a023c669447986b20d54372843502ae16b417489431a7a11c400f944f17e911c600f8cf2883f007c66d43778bde3ef20b5c0cb0c86080c104815502ae183c21a86410f761ee42f985f50e3a0c4c06880c902d6529c1bb877e87f7027c0499375040208342f685f30c7a032a13dc5c7044f2d0c02e8b62824b)) (q (ReplayFast.packedGroup 6 0x17c4387860f0022159c85e92ab2086161c0a38165037e2a3c0d1c53114fd05960008365055605941c68195232e53020b2c02706f60aac13c8165071e1eb47a38f3b1e1e3d1439e837c82cb00cc0b28f111e263c7c351848b21963abc43c81a282cb059413986a320f6209a0a3c41d03823cfc7a883f107160e341c782ab028e3c520e0d27101ae07040ea80b905b60b5c33241d5804e0dec40486e50556531c13c81031e2a0be4340826d04c2209c34986af2196075471793a91c21075604084931ec107061c691971fbe3fac2568e16837f14cc29f8d1482cf0aac3f44039844610740b3801d0c1e18949878515254e073c01c92230ca2197c4544167837e007438780110c4a065c947885103ae059c01c83ef07f219442c985c50a1e1b741de8342837f189432c85150073075c01c4129804210f4028401d803a0704094801107f9007609c81c101da075424a8503076607cc09c81c101da075442e8613086e04fc09480110c4a088c16682b1284a154c0df847d09f224d4a10844905760d5c00e41f38272070407681d5092a184c21b81291ac607cc9bc942109820cb20eac1c1027203b449a801109ce17540e080d7027204fc094930b04564c3ca10825b03aa074404286d51c31096e00880d7038204e409f86251ae2165423990991c323c0c04282ee845704a40088394838308ac0e0411181060442115c0210272426c987836b271604d20f0c67326d504e6065803082530ec43fe80210256358c0088375026a0944a0e814481474b9c0574011a916028c2e3930f045604e4008812908ae21b440981e08457522c05185c7006104e605185c729160ec2051c0a30c4a1102051d48b0146004409c930f025104e69b9822b02720142115d48b0146076e0088134827310f421280a32916114c436881303b6096c9d7813883b710f4212845310da204c9ca81c583b6182c16940a38146071498283010421028e982807f06de522c9b9813105620cbc051837b027a0e141c18329068e115c366887110820ad4145828d12aa0d820f0c13526fa0702094c257044a0b8c41281288233046417b41db884a4df4117826702fe0b4a0cec42111a635ec7928f4710d60c9c9364119a6fa0bca08bc7430a121d1a078c6c92936115a061cb3d167e2cec36494ac813f40047f785091d0d023e7f8808f200e1d04801408f9fe2023c39f9000811f1cf47f8407780c612c472240638082015c26384af1c65015e26584c90c55010614894bd099a12dc81540378bda39d200cc6bd04fd000e04f80d7006e000c1aa809f07e60064020827b06b20d2c02b81551112018c888852680af015c00180cb251a027c1aa80c3032e00dc32683f30696259c9a793f880af000c065928d013e0d540618197006e19341f9827b06b20d2c37284e50d0a259c9a791f0806f000c1aa809f07e6032c9468019008209ec1ac834b006e1b9427286df265e171435580d707ba030c2328076806f000c1aa809f01964a3400c804104f60d2c09f8057011e03c4275803681e30d5404f80030196035c1a5827b0082006494680571f5e0fcc0cb80c312ce38342c28465050d030e0cb819c811f0d2c1aa809f04f6010400c80cb251a000c02b83f301ae11fc2e28197090e11944b3405787e6055c0aa888900c6437402b406389b647bc03783dd016e1614232405787e604fc79d8f251e7a0ef472e80c31e7d00de0cb880906763ad475e8ddd1d6e00bc9d08699110a221c15990951d5e046443f4003885a032c946827b013e0d641aa834b05f204fc0f081ef000600dc02b80630622007c0478e691eea3c6c7ab80f1094a1b94115408f81ae007c0f58d1506f604fc04786e5022e12940ac917b11161cf419e88a110523fcc7ac84091e39023e00f81eb1a2a18ec1bd859f0f7a1dcc1cf86c90f4e3af4047890502ee21d422b8b3c81e3493c19e408f9e32403c7aa406386b2006406581e103de000c02b8037013e035c13d863b06da10b41bd928d06aa0be419080d302ae054c078839f03b644645e5841d000210e41e2808f1be207ac11d80630dfa2c4449c8bde84773bd41448dfe80c7018c78a85051e21018e33b826f104e20ac41988e30e1208ec79580631de108ee28287411ea9076e1cc8dc7079103c6216823480af10b41ce8234806f480c065827b03de18ec21693cf000610b41ac834b06420bc40ed92bd003207840ed83cb06aa09ec0f780f100060ebc17c8057006e3e4478e8f8b1e66380433680fc806f078413d804103b60f341aa81ef01e2000c0ac812704c608ec01b42638b06134c9a6423b81960564093801903c2076c1e5835504f607bc0788df100820f34001842d06420bc404f80d70c3e04fc29185f9047610641cf823484770dec17c8027155e0134131827505fa1a4c252888504763d9a0edc003085a0c84178841506aa09ec0f780f1013e032c06b81e10c7600641bd804105f21ef413f82fd073e452488184a50b8a125c005802708ca24c48a6803703b609d411d8ef5051307a475f42759de607a475e423b8dd619b4032870911be239c86587d3230e09d478941db9dee07a476040658e821cec7bb40379ba6379c6ff8df91c0237f46fb85090e7a01941c34003813e035c189831d04f607bc00c836d085a032c94683550f5a076c001841d1b3e36046c18d430a0e07aa001c31903de) (q (ReplayFast.packedGroup 6 0x21bc406839303e904ee21781d10c22004c329823d262a05b422b886f101a1e140fa40df8e0614e43a2401381be2b540098b4d08ba334a098d2a71a09037e0988a7703a2004c5a680df24ee2e94669843f271633ca098ccd303a234040098b4d01be49dc5d2802306da0f942188cfb0c16000c21f8425185615cc435886d20a6204c8a9822f033e05b441e401381be334c68081d1086e174c5d28013023a2b52090cd0501cf039c679401383a204845f686111a02004c089906d07ce02a484692df008e323467d864f036e1ddc14c88371e9104860e886111a0210dc2e98ba5023a2b54089906d25be30ac6468cfb19e605b43bb8609296e4a6c968411da85a250208cc18302323b742658ede8233131425f8ee281cf10fc9c58b4d0a72039c084825c81cf1ce421f938b169a03b409f80e701ae115c43887f9023a0464098411d81ae2fb4041811c8233115c437880d10e21f5c4368867108e21ac829843f27162d3429c812102320d2405a413188ae21c43fc843f27162d34a3b8c628243069c659819f0a72111c1a482970bb630ac05a86e9105a216a08ec5392365046612382450bc2175c28980d3028207c4a804113a51a026e970809a800f088430f860f0e0a04c43b5865d235e146c003410f99662b546698b4d0cc233ea07bc43b1965037e2678d010f1632ca058c0cb076101ee09a82dd006204f40b988250289016630891b1047a4f2c0348252800b00141288139027e016409e807b013602c405dc0bb04ae109410940bb884210a411240b180b204e409e813f00f6026c05882f3052a087c133843b0af60b4a058c13900b204f409f807b013602c417a825704264df483e93b08163072409c805900f604f409f809b069a02ec058813481770b8c08c8307102621b44ac40b19a9a204c43693b1004101ee09e808f07da01ea047c13f015d01660028139016204fc1f480af055602ec081808f05b20b2c16b82bf1cce39646e98e5b00b21a6c06f84cb1cc5037e016914526b102ee1ab81c8816304e405881c8811f04fc04740b1827e04f4057835700f704fc081808f1cb9001609c80f7039202ec0028613022604f406581e707de033474d4005817603dc0e4813d000a008403d821305020bd421d948704cd01ee010807b05ee092406f8e5080f7072401080cb01622c840f3813d020601ec72e8d451a820fac1a8810e8163008421d821b283a08da002c021027a04840f3813d01960d5c1a683eb26da0dac6bf80b1051644bc436881310a600143aa8181033a00741684005a9621dcc08c80050e4d044e151877302260ab4168837125be04f40b682c5017f1c9c83b912e817703dc0e4811d028e02ec09d83be81771c6c0a3896d02120dec3b992df017e05b415680bb05a1051e0f3813d07de032c1ab834d0162060400e82d103c208b208ec0f703ce047409e83ef032e3acc0028146821f043c10d81d2828f095c090c21302420dd4a0e411d839224d43b9811d0277042409e80bf8196079c1f78131012202fc3ca85cf0b623ff2098c62507fa093a08ec241055a0b441b8842325be04f40b6860d0589044e00e8180811f53e4047823881ef032c16e8021006204f40b9842108861c7c22980310bae177c436813d114e05cc03bc45f0289018e00e809080af04f43ec825680830104031805700ee38c2075c0f7107232da074c6511b39029e30780ca811f01ec18680e9040d01ee07180df043d013617c83d50a7901162938007811e009c00580070892112c20584130022007406b86250ace04ac12587c7008a19142919131047a17e42ce86b90dce11fc02680eb02260aac03d8eb31d5a3adc75a8eb107de029c1bd8279104e3abc33e827280f7035c373847f067609e403d83ab1eb21eb49538f570e7a0702089c0b907e2259a03dc027055609e41d587ad27061a4c355807b1ed23d94789873f023901ee24588870ac63c6403d8f1a81d73ae47b08f771ea23cfc19d869f09160fc413c88870556158c78a404d8256013495381b3037e0d12026d2a703662a3c0d18344808b0074003840b011e011477f804d007e1f1c125812b0892112c21c801101ae189429185f90b3a1b9c075408f800e104c0988113011d04c600e86250a5a13ec2ae4113800e1124205801d0c4a04ac098824b0562154c2ce813b0ca618440898da082771894003824b0562154c2ce8449003a1b9c09b844b0f8e1f24008812b016610e406b80eba54e422c40480eb19a6051c5a6941d19dd03ae50a8a6f283a2982047c13112a60ac2003c007003a356484d840f081a088ca2a92a706c500e665081750669006623f933520b9001e42881d70072004400e80d70c4a149c3229043025604c409d91a5000e1f1c07581f3003202e412a808f03aa20243e490a305fa059c04b815083ab0c3c0b38bec811f00441f840198022007401c885103ae073c31290430a4e148c1bb87c70c8a03ac2c381f3027646940958131000e0ac40478313057e00641f7408f86260d5c0478a8f1a2a253c0ea41f38a4e04ec8d29241061e45ec16d82d900b507565a58cd1272a31820e0ccb1169633443308cf882cb16ec67d40eba2620072003c611000e368202dc05b1e7900e684d801d0446107401c87c701d62a5c99a838f0469051e741938b169903ae01c8223083a03ac00e92a70f8e18949ec85151ab2) (ReplayFast.packedGroup 6 0x70ca7e8d74803b039404a812b020a00741134105820a032c8b69315211a4b7c07781430b1d04ae0658621033903960658621224a426c0c080cb012a188422085470b96089c30881050e1e0ff496f8503029a05f41678288815b07c46fc40958196520c0728095087a1884220859f0366073c39081ed015a35d4438886f0fae1f540e087470f4a056c15e40ad819653ac12e81cf02821ce484d81b32222455c31084410256060411180ad03b611a424386110dea051c39b41ed839e426c39c948303664564001856f0001073e39c80cb0a8e00720d9c0cb0c42110409594eb04ba149c2c2807924264b7c0ed85d0820b032c925904b02a6156204ac28b0e72076c082801d819653ac0e7801d1ab2102c095909b0302188422085850c7601142928019036613ec04a8120820b0a2c0ed81ed0e72520c09594eb21360604082815905ae05c43ca8f4a83b71ce40659483025653ac84d8181015a076c0ac825d020b000c0a091b902090a2e065916d21361ce40c0862125be4c54846870b0e1e050c0ab83b501de492c154816128661744a2b850309d639ec144c2d9013a3e02143c15b0472021c71e8e3b16161b82142c4250f5d0a0613c8df882770fcc3728e1a812f1f940f39335050202140438945012e000c142813b06b64ab401c4285810e025c0f38085128a056c1ad8038850311fc32684810016490c3f281e704fe08b40ad894500720d6c1a9809707e60a94341413b82762c8213fd2431bf108fe81b902d072e3c220fec23f1c8d07560ea81fd1eaa07447b241fd840e07747a741b987ca0db4107883d0152102c0dc405184fe01440fe8031211a034c98a80b1256a023c39c896d0eba14041a883f328da3d147a18f471e7e19dc34a86eb0e5223ac47087070a0a440c79d427f83fa0d3402841d59ec23d440ea8f72849b0bb422383410edd04be1a6824d025e0c920edc5c503b5074e6fb81d31be908961dc822484f7407481881d71c8109e67b982371ea109be71b81d11c7d04f609e808e84db187c134922724b509a692c90ec84cf1e2c664426392160f72130c4210ad509760658621080a07b212dc6b30a3e128c12bc4ed02b108fe71d85091bb1001639c8004843b125436941bf88aa08fa0d6c11706a6345208bc353022e33b400183532136045c6228b69043a2ee208bc003022e308c2188703069e2d145f0841b0f020b843a64117a1360d3c21881170e06148457f8b13087e106c6ba878110d621b443882e106660cc482988470fae512412a8269037e4de40d6411780062c84218909b069e032c5e08b7f087e115c364893910d621c482987d7022e1c8412e841b04ae1e041989379037a096c620425d9642115c43688132a2605b445386fb0a1606643b98c3d01e250642cf85a501ae4cb4732425782b6095a12dd0cd01ad095e11c874884ab056c0e087488433083c10c81210a5211a420b91af02b1093e8f892692259092e2119338848f171c0114233874e070c5fd4213884a08ca02bc057041a46220edc81d217902be30f83f680af091ca08824707ca015c05580af017600c40ed8257058a084c21f844f10da204c9be826683b700840ed83790af605120edc0570156091c1f281da80af091c1f280cb006202bc03f805708ae21b44098135038b4df40e240578062089414a80e100ae08b49c4424981d245d2123c139027a0fb2045c4a50115091625284768023134400842418986004211cc6cb002108de2628010845b14cc008422b8b86004210fc53f0021086e25f8010840f12f40084081810200420f9c5af002107c625c801083c712dc00841e1896600420eec4b10021075e256801083ab12ac00841d3895200420e8c4a700210726265801083871b3400841c18d8e0042026c6710099015e9be805682d305a405841bf87ca0cfa0d9c7510d2d068e176832a828706141ed401d82860072044ce830111067689280ca81cb03940654199814e3fb204ec0a70139060e30891b1007e23da0c0c35f00060d92050c5831b66057a042c085002101360268c34811b0234251409581420254012417597b62c140bf8bc68087010c07940b78432078c06b4017801e005c05b41678d761abc090415f82be13c40084165850a00420adc531002105460ad8b328233004408c89091bc1051e24b93e30d520482079d21501e612120a0c00b001e3b6c0ee40a7814e183c1d8413b82ea05dc607413183862a2a043c0870021010627780410021048627580e79012004205fc7390572001205ac46d00230044669401383323dd2008c01103a202d463180130c1e49ec56a845710da204c67980bf18564a345a68425279233ea05fc12129661c0c22c4011817e29dc00981210022039c5d240bf816a318c21e8a7702422b5467980e702624e2c5d280bf169a059409d8914826329dc009812101ce4c3c5d241218262074205ac141087e048421182f903a2004c30e860f19e6051c68280b524f62b54a438573169a21b4110843725be11ec423816d211a02fc0698cfb0616215417087811919051e0e887bf0c1e4aac009414183a22e9441f8b4d0026112c9818462824330ac84d8ba503a205049478120828329dc0018c2a821f0d9400d836681ef0c24185802d05ca1a3a05fc0f7196633ec0878c8d0eee05e405f410f88ae32cc2cf81e703a2043c09d8ba5034e)))) (q (q (ReplayFast.packedGroup 6 0x3400a88450006308a00ac019002a0174001801d16fe2e2c00680cb0c22079c846843725be011c01180d302da0bfc2288b870ee60d3c3de83f316e62c2c73e876c803300740148b9f003a00a40018b7f003a032c014805d001a140c00c91d102ae054c0698611029a000c17f8b87175a0d3c5b982870932051c32a84ea80530034065806702da25046718cdb0c12153467685030352186c00c91d102ae054c308814d085e16c42b3800300521ef401b855f016a431c00180cb00ce062430882212676197c378818c806f336c45288ab11621f5c2bc8255091213ac30f910f267500a667186090a9a33b40b685670ee61df483988a5115622c43eb857904aa1224275861f013a0ea200cc01d0006006404c805d00472dfc3818bac8033032c033816d001a000c4a08c2319da1c0c66d4015803a2e7a006c27101ae003400a8037009607bc06585c70032008c10281ff038e00a42e580032482015c090811912163c5c0ba864d0506383202bc0290196172c23f9219266a1a340ac80cb0c7618e42e387bd033a03a4206840b03020cdc1ec404b81ae003400a80370052032c2e5804b03de18e431d9241024211fc90c93350d1a056406585c70f7a06740748181066e12d2027c12b205e38fc0eb901a8097012c06585c70b96242c00192df04160f7435b91a101d21e44953804e8097032c2e585c7121600a4001807909461adc98584b5254e2c2c11a40298196171c2e580570126080c9218029009607541ef826280974c7c12483dc8053055c01483730e660322014c0cb0b96171c0aa820300ae00a462e9116806f005400680cb01ae000c1b683e5009602ac04980370b8e080c104924303720d4c01480898dca075201bc09302ae05540658003006e0ddc04480c9030e03e2044c3e506da03441bf8415081e50fc0fd94088097035c00680cb08ea012c1f280cb042e071c05b818706ee02bc1f28217016e063c0e582010111012e06b800d07ca032c00a85cb0b8e050454b836d0dca06040738029888e242c0679116802b003406580d700060d6c05483e70052005423a836d04e2172c54b804b02420b0c1679329086206641d1925503fe0f72025c0cb0b9602a401483e71216012c82c80899216032c00180790946187c0c986b7024608c41ee407980ea095a025c0030196242430f81248053171c28e401983fe193c8d8401581ae00341f380a90196000c00a80290b96171c123876100320484023890b05bd006606580d7001a00a42e585c707ce0d6c00180188053005405480cb0a3a4b24011401584e20f9c1ad80030196172c2e3801500330b0c99480290d564c2c00c40298dba45840748019846a10349054015869e000c1ad80cb0b9600546768c8319b6308c62c8ce302b6046c05a90170ec22d1200ac1c119d9003606580d7002a00342e38029062a083406585c7040a172c2cf801d0006008c1f4846f00320b1c5908b0d042a039200cc01d086211bc3ca80cb0006012c307801900f2022459c8cbb290e306a044c1af0f163c2c78382371bd901e65d98b73175a2e440e180b50f164092025d24126d2425a014c0d7002a003410592de801b032c00680258c3a1102006c01501ae009400680a905b2057c2488040801b007406580570c860034240815f0eba0592012c0cb037a035a006c00d00160f5c108818707d9005606580d7003a000c04a80a9011200942e58637042e05841eb81e5002a01c496486c0804b022406b80950152032c0838029009611d4960800306b602a448580cb00520074025807925be184431c802502b206dc2508047113e0b7a03cc3d70316083a014c01d042e02dc03c80288097007406580a9014a242c001860f03de18e4092890909460b7c32c8219009600940c941258016049c0c941078112035c04a8107003a02a4052835b02420b3c00e80a5025a008c001801d086204940b6820f0a524eac0ac812703c904b63ca817104f6336c0ad8cec824b007400182850f2a1524000886d042a204c11795130c163432083d2df01ae041c04a80a9003a02240528121058607fc0c2868b0e1601f2083c08901ae025405480cb003a085c05b816103ca01c4483409996ea02645ce40958196035c0448095254e02ac37280930006490c09281d51216128c7d1864d24b9025609980d70112032c04a85cb020e1b9400e80a50241041e099818101ae02240b593550266060406b80cb011202542e58003020e187c09692c10325041e06b8089012a04cc0c080cb0b96242c0018639025a041c0c9c15904b62dda083c0890f2a0254065863b01ae172c09986e5003a000c23a81b51c1a041c600819b03262dac5e78bdb08c22f1a0c9c1931799066e372823317e2056c81e419397aa064c5fc416b803a000c107812d02b24b7c29441418f7e07ba012c075024614640c38025030a066a052c4810f92029201dcf150c8e00ec711412b8256404c0f08e288257086c13740958112032c06b801d042e02dc0b081e500f20254321875d0081025606b82170112007405b816103ca01e404a812b0dca0102095c50309d1025610b801d016e05840f28071000614a40ac408981ae05ac065401d819618840ce81b301ae007404a8d1502564c3c84d80890006050467641b3a91604aa0a0d487283a30ea095d483019618840ce8095099e04161338d2081cb) (ReplayFast.packedGroup 6 0xce06b802d027e42341f98033022237ca019c33926024f4a016c00b211a00b407d8d3a805b00c40178611211a0ed41f5801b00661e5c129910d0479006e018802d00360c5c12740338c221884086402f805e01ac38993d3236100be310924b0a2a01a420593d4805b4a3451c4027843e08b468a400d85b2003479f4025802e3d4200ec01d1c21008e0e9824103c63d3a00ecfd703ae3f6200cc5170ba1005e6fc81d71ec1003636b86d9001a3454116800b151d00566fa81e11e9d003600586d902b6087c53f400b802a002c673800d0016005400e8bb4801b005c012800d01961844884801500160d6c00c8bfc801b009c0658025002e47440ab815301a610bc01186112212003411082710b3e002c00a81e7003a000c09f85d1005a30fc5de80f10d921dcc281896d26d20c7c7a182a7024100b60c0816d0b3e108c6a4886d10de211c40681f503f2067c0d081a7005a2fec661829d0e3201f41cd84d91be100b60cf84230646014c1bd802d053a1c643a9807d07360e7c88c84d909a600cc1708333060a511c032828f1e5d00b60f383f101d626ac74d870301ed009e0068271001600540f380030ba2310406580250c22005c884816d23a2055c0a98023001a09c42cf800b002a108c6a4886f101a07d40cf81a7004e330c14c879c804f0d3c005801518e210bc0658611001600540df87031a21005e0058015193a009c00b843f001a032c012861104e2167c00581e7000604fc0bc912f10da21bc4238853114e20340fa81f9034a00bc0da85d107e63cfc787802d04d6022c3ef84f30e024254a448407240a511a017c34f0556003400b817904e2167c21f912f10de20340fa81a5034207e443688a710a6211c4388027084604cc005801503ce04fc2e8877709e61c041c4802f0cfa101c12f808b0fbe42543d5824509ee0374a2380c50e0604546374027801600540018c40804b009c012800d003a0edc012843f004e003400a800b08cd009e00a800b16c900960058046802f002c00a8d188017009401a80cb0b8a00340f3805b006e345400582d7002e47941f881170301007e14080271bea081c6fe400b8016032c2e28003003e00dc994805d0f5a0a040908583019617140138dfd040e38a43cc8e2a80bb15b40654037803e016c065800d03ce0d6c3ad805e803f016c005805d003e032c2e2861d044200d42cf800d03ce4c5496f843704fa25b40ce83fd119205b445183ef05423284985816311f6048405083e108720a046768421101e009e0e48036803f0174013800b00b6032c01a807905b204842c2858306b6183c2e2800d03ce02041f7819905f637443be801f0792054c28b82c08103079c1f181970072024a03cc00d03ce032c1f883f3212e1efc0d6818080bb009c0058157003d009e01a80cb0c3a067468a400b806a032c2e2800d215e490c851848108fe002c3268761004e34541ad8353054a37c40f540278196171423f933500b6017485187c906f61d84326866b0902009c90c9243215e00d40068003012a01e478a827f010e02040f48273104e20a446b8099091a3a4404b903a8133167c11f80971cae1614746409784b20c0c59080db02de1f0a03cc0cb0b8a003403c81c903ba025c2c28dd30a1208ea04bcdd70a1238d203cc0cb0b8a003403c81fc812b032c2e280939d723af40e48ddc80bb032c2e2876108fe1a343e490a3248642bc01a800d03ce0fcc1ad8ca1012e017475e81c92255017604b87c91d71016e01a80cb0b8a003402e90af24862a5c3e4848108fe4cd490c800b0c9a1a34049809f012a385c76681f100b502560e48dd50a123872049c00d1a2a0d6c1a982a507a22fbc5e481790eee3b5202ec03501961714001805d1a2a024c0ab8f3f1e76397410381d11e863cf461a875905aa3eea049c0cb0b8a024a02ec0cb0b8a0174049cdf301263cfa02ec1571e7e3cec2838e5c80b716147f540358196171439c80350302017416c82cf05860b6c0e0805b11de015c6f9809384363cea02ec0cb0b8a01740e0800d006e1f2403ccf7304ea07842c28f6480bb032c2e281c11e861ce401a818105ae032c2e281c11bf900d639c80cb0b8a0d3c372800d00ba021c11c803503ce01e43b080170276048424f8022802f00340f380cb02ae005c0c140798e720d3c372800d010e08e42cf80031bfa3dcc921815b018630743a58cd4806b003402e8739019617141a786e50472021c191859f027e115c6fe887110de05540ab9243108220347518e671eaa0adc0fc81f7006a096427f405d819617140e0805c80bf0fcc05392aa80bb032c39c85c5069e1b947b98739019617140ad805d019617141a786e50ec242347aa8157043637f202ec34f03d6003202bcf3f05b23dca025c43f2839011e00a8ce6804b009406540379eaa086c13c40238c22053200cc0cb23a2055c1ad87bf126a017c281938f02ba48740b38e0c802b04cc00a800d003a000c00c8b45173e308c67181a9085652e200cc015001a0074001828526722bfc0068003002a0a1499c801d076d005600680150046092c6768019001a0054011824b25be05b401b834f17c205ec6714037801a092c62c92df02da4234069800d049616c42138cdb0e064adc67188490a9a1ddc34e40198032003400a80230496320a011c015003200340018023181600a69d390cc8047)) (q (ReplayFast.packedGroup 6 0x74023801700ca035c671803f0091007600e843f01ae02a41e7402f801a004c293401f80c200b40344005805e0012008c0110009002e005801e80ef084c0024039801601dc01c401380ee004a05dc00b0d9d009e03b8026817301dc082404d8016013205bc00b25a502d610f8004810b021400240b38016068a058c5b7000902be0058670815b01dc888406380c60e82055c00b032902a69c58004814f002c1c840a59a9a0012051c00b0165027e0708004813b14e4002409b80ee33b204cc0771a39025e0058102812b052c002409180ee1cda041c08300090236005810080bf01dc5dc404f80ee2da2025c07715f9010603b800b06c500f6005803d00810016005800514d500d62cf8046804302d47a8400580162a1c00e802100be002c010804f01ae29fc304808d000a2a2c01a9339219a4f8451c8423103e04c452388a704c9001603b800b01ae012c2dd8a8f01221dcc281845710de1f543d386bf000a0702048c04b00b636bc4b680790005023603b800b01ae012c2dd8a8f055603c43b98d7d00d1012e010804b01ad008601080d72136002c2f4941d14390086005808d148e025c0038020811b023403b800b14fe2a3c381908d010e034c17f8a4e811b01dc0058a8f14fe148450e401980160062044c01701ad01f600587ee802b01dc00a407580aa0ff2035c05528ad01a603b809c80c301dc0c040558016028a003c58d000d013e005805f087e29aa025c00b145628740258a86805f002c38180e305fe14e42118d7510d621b44389053108e219c3fc87d710b60354288802f0296053c3a480df05ce11ac03f80550d2a022c395809111e23574027405f801628aa02ec05b11ed0066032801880630194018401188ae21c44378893101a1f542dd8085043e07040fc80110f4d00fe0d485b102ee03641fa92f68037007406b400f801e00f404a401980fa088402d8019002e00fc22d81210036011200cc585003101660bc817f1521014600b85d0803f497c8cb401d8142005e02f801d00ee42bc00b8014803b017c00b8069003a124400f40278016009a00bc05f0016083403b80271e7d005600a8017003d00363568077001900fe02c803f1b4e4b4c919404f8fe6047a024c00b0121010687f80988047008c0248040804b002c07f84a312121934241815f018e00f404d401d803a013a00ac0150049007600e81e103923d92027cf61015a3dca01dc00b05b602e201cc039043e251200ecdfd03ba37da00ac01503a2086c6fb40178d5a0032009c6a90019000e005875b0006028437d8027002e44f42c88012802f0284001875b004e00ec00b8061003a02e200bc017266a3d4201dc203266a0a047a8913d002d000e3ad8002803348cc24e807480074cd40018019013e075200cc00300324ca40ea40198006022418c82f905560064001801d85b6075200cc0a1004e000c03581210cfe422c00d800d0d5e09ec29186931bd200743d685f9009e167400c8091104e20cc3c58292803300eca308f148007000c028849d0d5a009c05093350ba20a041068f3e80070284035805d00061ecc00580188027004c4798f72803302340528221019a368400c922a814b009c00681031ee6398c0e08d1529f22a3a046c027001a0292001c00d0142000c013808d014b01a405e80a4811b035c001802705f2003405086fb0f5a1c5404680a7017a3c549018280814f004c7b98ef10cde0234048890b017a06ac79580fd1bf102362c182fb0182235203ac0750119029699a82808143014c023409f8eae0144006407380a601ca04ec00b06cd001610e8004813709b4002409984d2001204bc79f000902560c180048087010c002409381e60012003c0070009023e876800480b30164002406780ce0012045c29b0009021e41f80048103174c002407d89aa001203dc547000901e61e9800480ef4a9c0024073a4f60012036d16d000901ae31c800480d3171c00240658b8a0012031c61f0009017e2e5800480bb18ec002405b8c220012029c60f000901460018b0a808f42f40024037a526001201aca57108a29aa019d131000900c69648004805b00142198611006208f2013c027005a29fa018c005006203ec8274031800a4a3404d822108660932006c6e5001a1b72011c0231bf63d8c0eb8f52800b04e400280ec805f021410f814e805b056c0138a8e80431e540988000800b04fc1d8800502e500462ad8010800b00b41288145000a00b41d8802102f200bc0cb930f0122169c036402f817e0082016c3b10062023c03d83b10062023c0108173005a0894031402d876200c404780bb005a04a409a844f10da204c0e2402da68600861d8802d017604d40108379089e21b44098173275e0512016c0210062023c96f9459005a01440b983790842114c43688a7039a53bc2eb85df00ee035a016c4370c2652ba00dd183001a3692004c01b005a044c310861100e6050c8d8823d01ea03bc1648008805b006c09e81bb0061006e016842f01ae00cc77f80670ebe06240c883f1001600bc01a812f06ba0c5c6f9801b049e011c04240358016043c019c0b1005b035c846802d027e00cc01a8085010600dc023c61107a6024420084ce806f00cc224870e806b04fc017862101a600d422491eb0a2a45b4084819f0b3e05243fb880d03ed00d61f58df2806700b4019800501d9) (q (ReplayFast.packedGroup 5 0x1c218800b0a06000c0408067031200140ec800f0032014409b8795001248cc000817d01720af435f800c801f002c0368002800b002c00180870081000e0018b9f0006017c001801308ae21b445381b11766002c0038011002e182404e8031009200145bf800f04ca007a007c1e7002a003a00bc0031759004e0058221000e10c4029801301661e02009c0031766002c007805f00062eb40f3809d0026012400ac1df03563bc2009c0310021003e0018b908017002c5a2800b16be002c027845710de203443887f910da229c0088007001e002c5ab809d00f618242dd800b0092004c2248597121a067c08480b1012a2c4c13280ae801f000c39a40078006002c0f380071766003c57b819700962bcc04e80591d71003e00180071716000c0078503000e2ecc00a83ff0e02214c9c24015800610842dd826108a601fc042886d0116229c024802b09f9003e0018b9f000f014c0f3800f086e020401b908d262a01d40359459011a48cc0318519000e01243ca83ef0f0e0a7c79e400f80a6005401a8017001e007200bc22b03ce065c0078049261e0fbc75980391e7d003e0058567001e100c009401580162d12007c00f02a207d2009c00b042a133a007c80d1ca9002e005807f001e004c3c480771a19002e0058015002708a4053800f19b60274731822903ce338c05581771d71002e212800b001e08a400d809f013a0c5400980971cc5004e005800f003602746fc8083084a10a400b82230026320c5f0834107c60db413b816902160b7a00dc42519b5005e0018bb300061e245cf40138026109400ac78908ae21b440980a51a19004e0078013004637e2009c08317c21afc0078cdb001b027402b400b801e01ec00b807b0016003400980448017000c007807b010a070411481e7176605dc00a800b00763af200ac0b51bf1003e04d87890131000e00a8003001e006c96f82430042159c013802d035200a4012402d80aa119403e816100b9009e01080290352159c02a8243004a077c23291131b761264038808f0a4e13e40168091015a121c0a340259de2008e04e8cda8043016c00ec0790091006e001805501ad003e001805501ae003c001c0030036007402480291689007603d801b002a000c00b90af16be02d4008802116790056001801501ae015402740158006013c02d800f00f2012408e809a801f079c00a800f014602dc0378437012600bc0ea401588b6005200bc1c1016a3dca001c003007e08a404b804d004e398a001c01d086a00fc01380530452005c06b8085006637e400180bb0086107a00bc229002e336c04f8073004e01240f98e8f004a00f4011403f80a6) (ReplayFast.packedGroup 0 0xa10112)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33140 : (runProg 6 (evenMask 217) (s33140,get4 s33140 0) p33140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h28 h60 h63 h64 h80 h88 h96 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R Z7718 u28 28),(R u1 Z3 1)⟩,⟨Z599,Z4738,Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z5414 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R (R Z6789 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z150,Z3639,Z150,Z150⟩,⟨Z930,(R Z4883 u106 106),Z930,Z930⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5603 u96 96),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2550 113),Z6955,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3861,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,Z5073,Z1113,Z1113⟩,⟨Z1931,(R (R Z5778 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2746,(R (R Z7345 u28 28) u104 104),Z2746,Z2746⟩⟩,⟨⟨Z480,(R Z4334 u102 102),Z480,Z480⟩,⟨Z1327,(R Z5226 u102 102),Z1327,Z1327⟩,⟨Z2220,(R (R Z6310 u16 16) u80 80),Z2220,Z2220⟩,⟨Z2999,(R (R Z7469 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7748,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4773 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5459 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z6839,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z179,Z3690,Z179,Z179⟩,⟨Z983,(R Z4930 u106 106),Z983,Z983⟩,⟨(R u103 Z1810 103),(R (R Z5649 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,(R (R Z4047 u63 63) u127 127),Z328,Z328⟩,⟨Z1146,(R (R Z5101 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u103 Z2023 103),(R (R Z5859 u63 63) u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2787,(R (R Z7409 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z513,Z4450,Z513,Z513⟩,⟨Z1353,Z5271,Z1353,Z1353⟩,⟨Z2243,(R Z6358 u28 28),Z2243,Z2243⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R Z7832 u64 64),(R u65 Z64 65)⟩,⟨Z722,(R Z4804 u102 102),Z722,Z722⟩,⟨(R u29 Z1564 29),(R (R Z5498 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6861 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1021 88),(R (R Z4990 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1832,Z5693,Z1832,Z1832⟩,⟨(R u60 Z2633 60),(R (R Z7198 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z354,Z4138,Z354,Z354⟩,⟨Z1187,(R Z5143 u96 96),Z1187,Z1187⟩,⟨Z2050,(R (R Z6041 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2852,(R (R (R Z7437 u16 16) u28 28) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z543,(R Z4562 u106 106),Z543,Z543⟩,⟨Z1390,(R (R Z5326 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u60 Z2261 60),(R Z6601 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),Z7527,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,⟨Z1042,(R Z5037 u106 106),Z1042,Z1042⟩,⟨Z1859,(R (R Z5734 u96 96) u106 106),Z1859,Z1859⟩,⟨Z2677,(R Z7257 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4249 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1250 88),Z5178,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2159,(R (R Z6175 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2893,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z562,(R (R (R Z4670 u63 63) u106 106) u127 127),Z562,Z562⟩,⟨Z1412,(R (R (R Z5372 u63 63) u96 96) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6755,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R Z7690 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R (R Z7726 u28 28) u64 64),(R u1 Z18 1)⟩,⟨Z606,Z4747,Z606,Z606⟩,⟨(R u29 Z1483 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R Z6795 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z163,Z3645,Z163,Z163⟩,⟨Z934,Z4889,Z934,Z934⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6990 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R Z1118 u24 24),(R Z5079 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1940,(R (R Z5797 u102 102) u106 106),Z1940,Z1940⟩,⟨(R Z2756 u62 62),(R Z7372 u104 104),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z491,(R (R Z4365 u63 63) u127 127),Z491,Z491⟩,⟨(R Z1333 u28 28),Z5242,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2229,(R (R Z6330 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u60 Z3008 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R Z7769 u104 104),(R u1 Z36 1)⟩,⟨Z671,Z4779,Z671,Z671⟩,⟨(R u29 Z1506 29),Z5469,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6845,Z2435,Z2435⟩⟩,⟨⟨Z184,Z3710,Z184,Z184⟩,⟨Z988,Z4942,Z988,Z988⟩,⟨Z1820,(R Z5659 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2602 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z4070,Z334,Z334⟩,⟨Z1166,(R Z5116 u96 96),Z1166,Z1166⟩,⟨(R (R u103 Z2027 103) u104 104),Z5962,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7414 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z519,(R Z4470 u96 96),Z519,Z519⟩,⟨Z1357,(R Z5279 u102 102),Z1357,Z1357⟩,⟨Z2247,Z6386,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7494,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3530,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z748 u16 16),Z4816,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R Z6873 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1025,(R Z5007 u96 96),Z1025,Z1025⟩,⟨Z1836,(R (R Z5704 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u60 Z2646 60),Z7208,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4162 u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1228 88),(R Z5150 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2055 u39 39),(R Z6070 u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z7441 u16 16) u28 28) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4588 u63 63) u127 127),Z547,Z547⟩,⟨Z1394,(R Z5343 u102 102),Z1394,Z1394⟩,⟨Z2277,Z6638,Z2277,Z2277⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R Z4854 u96 96),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨(R u29 Z1057 29),(R (R Z5046 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1866 u104 104),(R Z5743 u96 96),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2681,(R (R Z7294 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z4254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R (R Z5189 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2191,(R (R Z6234 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u113 Z2927 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,(R (R Z4690 u63 63) u127 127),Z567,Z567⟩,⟨Z1453,Z5377,Z1453,Z1453⟩,⟨(R u45 Z2312 45),Z6766,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R (R Z7696 u28 28) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7735,(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4755,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),(R Z6810 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z167,Z3653,Z167,Z167⟩,⟨Z959,Z4904,Z959,Z959⟩,⟨Z1789,(R Z5619 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z7010 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z306,Z3989,Z306,Z306⟩,⟨(R u88 Z1124 88),Z5084,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1947,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1947,Z1947⟩,⟨(R u126 Z2762 126),(R (R Z7401 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z502,(R Z4378 u96 96),Z502,Z502⟩,⟨Z1341,(R (R Z5257 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2235,(R (R Z6338 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7479 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7774 u104 104),(R u1 Z40 1)⟩,⟨(R Z695 u16 16),(R Z4790 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5476 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6849,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z999,Z4961,Z999,Z999⟩,⟨Z1824,Z5668,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4100,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1177 88),Z5123,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2042,Z5978,Z2042,Z2042⟩,⟨(R u103 Z2823 103),(R (R Z7418 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z534,(R (R Z4518 u96 96) u102 102),Z534,Z534⟩,⟨Z1376,(R Z5293 u106 106),Z1376,Z1376⟩,⟨(R u60 Z2252 60),(R Z6510 u28 28),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u126 Z3197 126),(R Z7515 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z87,Z87⟩,⟨(R Z773 u80 80),(R Z4827 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5531 u63 63) u127 127),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z6907,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1029,Z5015,Z1029,Z1029⟩,⟨Z1844,(R Z5713 u96 96),Z1844,Z1844⟩,⟨Z2660,(R Z7242 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z380,(R (R Z4187 u63 63) u127 127),Z380,Z380⟩,⟨(R u88 Z1234 88),(R Z5159 u102 102),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z554,(R Z4608 u102 102),Z554,Z554⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨(R (R Z2292 u106 106) u124 124),Z6694,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3327,(R Z7582 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z4862,Z906,Z906⟩,⟨Z1730,(R (R Z5576 u63 63) u127 127),Z1730,Z1730⟩,⟨(R u49 Z2525 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z276,Z3825,Z276,Z276⟩,⟨(R u93 Z1077 93),Z5058,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),(R Z5757 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2713 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z465,Z4275,Z465,Z465⟩,⟨(R u93 Z1287 93),Z5203,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z6266,Z2199,Z2199⟩,⟨(R Z2942 u125 125),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4707 u63 63) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5384 u102 102),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,(R (R Z7707 u28 28) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7743 u104 104),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),(R Z4761 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5449,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R Z6832 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z175,Z3674,Z175,Z175⟩,⟨Z970,Z4915,Z970,Z970⟩,⟨(R u103 Z1798 103),(R Z5634 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4022 u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1134 88),(R Z5095 u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2016 103),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2773,(R (R Z7405 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4418 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1346,(R Z5262 u96 96),Z1346,Z1346⟩,⟨Z2239,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2239,Z2239⟩,⟨(R u60 Z3054 60),(R (R Z7484 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R (R Z7802 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R (R Z4798 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R Z5489 u106 106),Z1553,Z1553⟩,⟨Z2467,(R Z6856 u104 104),Z2467,Z2467⟩⟩,⟨⟨Z192,Z3733,Z192,Z192⟩,⟨(R u88 Z1016 88),(R (R Z4978 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1828,(R Z5675 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4122,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1181 88),(R (R Z5137 u63 63) u127 127),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2046,Z6006,Z2046,Z2046⟩,⟨Z2840,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z538,(R (R (R Z4549 u63 63) u96 96) u127 127),Z538,Z538⟩,⟨(R Z1383 u28 28),(R (R Z5309 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 Z2256 60),Z6546,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u126 (R Z3207 u125 125) 126),Z7522,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4838 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R Z5541 u63 63) u96 96) u127 127),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3799,Z255,Z255⟩,⟨(R u88 Z1033 88),(R Z5023 u102 102),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1852,(R (R Z5720 u96 96) u102 102),Z1852,Z1852⟩,⟨Z2670,(R (R Z7247 u28 28) u64 64),Z2670,Z2670⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4210 u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1243 88),(R Z5172 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u88 Z2879 88),(R (R Z7449 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z558,(R Z4649 u106 106),Z558,Z558⟩,⟨Z1408,(R (R Z5364 u96 96) u102 102),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6725,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R Z7597 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z923,(R (R Z4869 u102 102) u106 106),Z923,Z923⟩,⟨Z1736,(R (R Z5597 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6950,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,Z3847,Z287,Z287⟩,⟨Z1095,(R Z5066 u106 106),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5770 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2731 u125 125),(R (R Z7304 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z475,(R (R Z4310 u63 63) u127 127),Z475,Z475⟩,⟨Z1304,(R Z5213 u102 102),Z1304,Z1304⟩,⟨Z2211,(R (R Z6298 u16 16) u80 80),Z2211,Z2211⟩,⟨(R Z2971 u62 62),(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4719 u63 63) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1470 29),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3395,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R Z7719 u28 28),(R u1 Z4 1)⟩,⟨Z600,Z4741,Z600,Z600⟩,⟨(R u29 Z1475 29),(R Z5422 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z158,Z3641,Z158,Z158⟩,⟨Z931,(R Z4884 u106 106),Z931,Z931⟩,⟨(R Z1761 u102 102),(R (R (R Z5607 u63 63) u96 96) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2551 113),Z6956,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3863,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,Z5075,Z1114,Z1114⟩,⟨Z1935,(R (R Z5782 u63 63) u127 127),Z1935,Z1935⟩,⟨Z2750,(R Z7346 u28 28),Z2750,Z2750⟩⟩,⟨⟨Z483,Z4350,Z483,Z483⟩,⟨(R Z1328 u28 28),Z5230,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2223,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2223,Z2223⟩,⟨(R u60 Z3002 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R Z7753 u64 64),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4774,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R Z5463 u63 63) u96 96) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6840 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z181,Z3691,Z181,Z181⟩,⟨Z984,Z4931,Z984,Z984⟩,⟨Z1815,(R (R Z5654 u96 96) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4048 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,(R Z5106 u102 102),Z1148,Z1148⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5865 u63 63) u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2791,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z516,(R (R Z4465 u63 63) u127 127),Z516,Z516⟩,⟨Z1354,Z5272,Z1354,Z1354⟩,⟨Z2244,Z6362,Z2244,Z2244⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7490 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z724,(R Z4806 u106 106),Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6862 u64 64) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1022 88),(R (R Z5001 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1833,Z5694,Z1833,Z1833⟩,⟨(R u60 Z2637 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z357,(R Z4146 u96 96),Z357,Z357⟩,⟨Z1192,(R Z5144 u96 96),Z1192,Z1192⟩,⟨(R Z2051 u39 39),(R (R Z6042 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z7438 u16 16) u28 28) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z544,Z4567,Z544,Z544⟩,⟨Z1391,Z5335,Z1391,Z1391⟩,⟨(R u60 Z2262 60),(R Z6603 u104 104),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3317,Z7532,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4850 u96 96) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5550 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨(R u29 Z1044 29),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R (R (R Z5737 u63 63) u96 96) u106 106) u127 127),Z1860,Z1860⟩,⟨(R Z2678 u124 124),(R Z7266 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4250 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u88 Z1251 88) u96 96),Z5179,(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨Z2160,Z6206,Z2160,Z2160⟩,⟨(R u49 Z2902 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z563,(R (R (R Z4671 u63 63) u106 106) u127 127),Z563,Z563⟩,⟨Z1441,(R Z5373 u102 102),Z1441,Z1441⟩,⟨(R u45 Z2304 45),(R Z6756 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3359,(R Z7691 u28 28),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7732 u28 28) u64 64),(R u65 Z19 65)⟩,⟨Z607,(R (R Z4750 u63 63) u127 127),Z607,Z607⟩,⟨(R u93 Z1484 93),(R Z5432 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),Z6799,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z164,Z3647,Z164,Z164⟩,⟨Z936,(R (R Z4893 u63 63) u127 127),Z936,Z936⟩,⟨(R Z1786 u39 39),Z5613,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨(R Z1119 u24 24),(R Z5081 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z5798 u102 102) u106 106),Z1943,Z1943⟩,⟨Z2757,Z7386,Z2757,Z2757⟩⟩,⟨⟨Z496,(R (R Z4366 u63 63) u127 127),Z496,Z496⟩,⟨Z1335,(R (R Z5246 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2230,(R (R Z6333 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u60 Z3009 60),(R (R Z7475 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R Z7770 u104 104),(R u1 Z37 1)⟩,⟨(R Z692 u16 16),(R (R Z4783 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2446,Z6846,Z2446,Z2446⟩⟩,⟨⟨Z185,Z3712,Z185,Z185⟩,⟨Z989,(R (R Z4951 u63 63) u127 127),Z989,Z989⟩,⟨Z1821,(R (R (R Z5662 u63 63) u96 96) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4078 u96 96),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1167,Z5117,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),Z5966,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z522,Z4489,Z522,Z522⟩,⟨Z1358,(R Z5280 u102 102),Z1358,Z1358⟩,⟨(R u60 Z2248 60),(R Z6406 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7495,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,(R Z4817 u102 102),Z767,Z767⟩,⟨(R u93 Z1593 93),(R Z5521 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1026 88),(R (R (R Z5011 u63 63) u96 96) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1837,(R (R Z5708 u96 96) u102 102),Z1837,Z1837⟩,⟨Z2647,Z7209,Z2647,Z2647⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4170,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1230 88),Z5153,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z2867,(R (R (R Z7442 u16 16) u28 28) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z548,(R (R Z4593 u102 102) u106 106),Z548,Z548⟩,⟨Z1395,(R Z5345 u106 106),Z1395,Z1395⟩,⟨Z2286,Z6642,Z2286,Z2286⟩,⟨Z3321,Z7546,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,(R (R (R Z4858 u63 63) u96 96) u127 127),Z894,Z894⟩,⟨Z1712,(R Z5567 u106 106),Z1712,Z1712⟩,⟨Z2522,(R (R Z6942 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z269,Z3820,Z269,Z269⟩,⟨Z1065,Z5047,Z1065,Z1065⟩,⟨(R Z1867 u104 104),(R (R (R Z5746 u63 63) u96 96) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2682 49),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z4258,Z455,Z455⟩,⟨(R u29 Z1255 29),(R Z5197 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2194,Z6237,Z2194,Z2194⟩,⟨(R u113 Z2928 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z569,(R (R Z4691 u63 63) u127 127),Z569,Z569⟩,⟨(R Z1460 u96 96),Z5378,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2313 109),Z6770,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3378,(R (R Z7697 u28 28) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7738,(R u65 Z23 65)⟩,⟨(R Z614 u80 80),(R Z4757 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6811,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z172,Z3656,Z172,Z172⟩,⟨Z960,Z4907,Z960,Z960⟩,⟨(R Z1791 u39 39),(R Z5620 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R (R Z7038 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z308,Z4001,Z308,Z308⟩,⟨(R u88 Z1125 88),(R (R Z5087 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1948,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1948,Z1948⟩,⟨Z2764,(R (R Z7402 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z506,Z4383,Z506,Z506⟩,⟨Z1343,(R Z5258 u96 96),Z1343,Z1343⟩,⟨Z2236,(R (R Z6341 u16 16) u80 80),Z2236,Z2236⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7481 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7776,(R u1 Z41 1)⟩,⟨Z696,(R Z4792 u106 106),Z696,Z696⟩,⟨(R u93 Z1534 93),(R Z5477 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6850,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨Z1005,(R (R Z4965 u63 63) u127 127),Z1005,Z1005⟩,⟨Z1825,(R (R Z5671 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4117 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1178 88),(R (R Z5126 u63 63) u127 127),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2043,(R Z5986 u28 28),Z2043,Z2043⟩,⟨(R u103 Z2829 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z535,(R (R Z4526 u96 96) u106 106),Z535,Z535⟩,⟨Z1380,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1380,Z1380⟩,⟨Z2253,(R Z6518 u28 28),Z2253,Z2253⟩,⟨(R u126 Z3199 126),(R Z7516 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨(R Z774 u80 80),(R Z4831 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5533 u96 96) u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1030,Z5016,Z1030,Z1030⟩,⟨Z1846,(R (R (R Z5716 u63 63) u96 96) u127 127),Z1846,Z1846⟩,⟨Z2664,(R Z7243 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u88 Z382 88),Z4190,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1237 88),(R Z5160 u102 102),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2122 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2873 88),(R (R Z7446 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z555,(R (R (R Z4618 u63 63) u102 102) u127 127),Z555,Z555⟩,⟨Z1403,(R Z5354 u102 102),Z1403,Z1403⟩,⟨(R Z2293 u124 124),(R (R Z6716 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R Z7586 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,Z4863,Z907,Z907⟩,⟨Z1733,(R (R Z5580 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6946,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨(R u93 Z1082 93),Z5060,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,(R Z4278 u102 102),Z466,Z466⟩,⟨(R u93 Z1292 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z6270,Z2203,Z2203⟩,⟨Z2946,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4708 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5385 u102 102),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2318 109),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3390,(R (R Z7708 u28 28) u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R Z7745 u104 104),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4763,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z6833 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z971,Z4916,Z971,Z971⟩,⟨Z1800,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4036,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1135 88),Z5096,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2019 103),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u126 Z2775 126),(R (R Z7406 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4419 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1347,(R Z5263 u96 96),Z1347,Z1347⟩,⟨Z2240,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2240,Z2240⟩,⟨(R u60 Z3055 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z7803 u104 104),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),Z4800,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5490 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R Z6857 u104 104),Z2473,Z2473⟩⟩,⟨⟨Z193,Z3735,Z193,Z193⟩,⟨Z1017,(R Z4980 u96 96),Z1017,Z1017⟩,⟨Z1829,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1829,Z1829⟩,⟨(R u113 Z2617 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4126,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1182 88),(R Z5138 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2047,Z6018,Z2047,Z2047⟩,⟨Z2841,(R (R (R Z7434 u16 16) u28 28) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z539,(R (R (R Z4550 u63 63) u96 96) u127 127),Z539,Z539⟩,⟨(R Z1384 u28 28),(R Z5318 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u60 Z2258 60),Z6558,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u126 (R Z3208 u125 125) 126),Z7524,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3574,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4842 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5542 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3800,Z256,Z256⟩,⟨(R u88 Z1034 88),(R Z5024 u102 102),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1853,(R (R (R (R Z5724 u63 63) u96 96) u102 102) u127 127),Z1853,Z1853⟩,⟨Z2673,Z7248,Z2673,Z2673⟩⟩,⟨⟨Z406,Z4213,Z406,Z406⟩,⟨(R u88 Z1246 88),(R Z5173 u106 106),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨(R u88 Z2881 88),(R (R Z7450 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z559,(R Z4650 u106 106),Z559,Z559⟩,⟨Z1409,(R (R Z5366 u96 96) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,Z7612,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,(R Z4871 u102 102),Z926,Z926⟩,⟨Z1737,(R Z5598 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6952,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨Z1101,Z5068,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R (R Z7305 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z476,Z4314,Z476,Z476⟩,⟨Z1307,(R Z5215 u106 106),Z1307,Z1307⟩,⟨Z2212,(R (R (R Z6305 u16 16) u28 28) u80 80),Z2212,Z2212⟩,⟨(R u126 Z2979 126),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z593,(R (R Z4720 u63 63) u127 127),Z593,Z593⟩,⟨(R u29 Z1471 29),Z5404,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3397,(R Z7712 u28 28),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R Z7720 u28 28),(R u1 Z9 1)⟩,⟨Z601,(R Z4744 u106 106),Z601,Z601⟩,⟨(R u29 Z1476 29),Z5425,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z159,Z3642,Z159,Z159⟩,⟨Z932,(R Z4885 u106 106),Z932,Z932⟩,⟨(R Z1762 u106 106),(R Z5608 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),(R Z6958 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3864,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1116 u24 24),(R Z5077 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1936,(R (R Z5785 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2753,(R (R Z7352 u28 28) u64 64),Z2753,Z2753⟩⟩,⟨⟨Z486,Z4352,Z486,Z486⟩,⟨(R Z1329 u28 28),Z5231,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2224,(R (R Z6322 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u60 Z3003 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7757,(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4775 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5464 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z182,Z3707,Z182,Z182⟩,⟨Z985,(R (R Z4936 u63 63) u127 127),Z985,Z985⟩,⟨Z1818,(R (R Z5656 u96 96) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,⟨Z1160,Z5110,Z1160,Z1160⟩,⟨(R (R u103 Z2025 103) u104 104),Z5954,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2794,(R (R (R Z7412 u16 16) u28 28) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z517,(R (R Z4466 u63 63) u127 127),Z517,Z517⟩,⟨Z1355,(R (R Z5276 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u60 Z2245 60),Z6366,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7491,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),Z4808,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6863,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z218,Z3761,Z218,Z218⟩,⟨Z1023,(R Z5002 u96 96),Z1023,Z1023⟩,⟨Z1834,(R (R Z5697 u63 63) u127 127),Z1834,Z1834⟩,⟨(R u60 Z2639 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z360,(R Z4154 u102 102),Z360,Z360⟩,⟨Z1193,(R (R (R Z5147 u63 63) u96 96) u127 127),Z1193,Z1193⟩,⟨(R Z2052 u39 39),(R (R Z6043 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7439 u16 16) u28 28) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4586 u63 63) u127 127),Z545,Z545⟩,⟨Z1392,(R (R Z5339 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2273,(R Z6606 u104 104),Z2273,Z2273⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4852 u96 96) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5553 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z264,Z3816,Z264,Z264⟩,⟨(R u29 Z1050 29),Z5042,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1864,(R Z5739 u96 96),Z1864,Z1864⟩,⟨(R Z2679 u124 124),(R Z7277 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4251 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u88 Z1252 88) u96 96),(R (R Z5182 u63 63) u127 127),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨Z2162,Z6210,Z2162,Z2162⟩,⟨(R u49 Z2908 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z564,(R (R (R Z4672 u63 63) u106 106) u127 127),Z564,Z564⟩,⟨Z1442,(R Z5375 u106 106),Z1442,Z1442⟩,⟨(R u45 Z2305 45),Z6758,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3366,(R Z7694 u28 28),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7733 u104 104),(R u65 Z20 65)⟩,⟨Z611,Z4752,Z611,Z611⟩,⟨(R u93 Z1485 93),(R Z5434 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),(R Z6807 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z165,Z3649,Z165,Z165⟩,⟨Z941,(R (R Z4897 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1787 u39 39),(R (R Z5616 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R Z7001 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨(R Z1121 u24 24),Z5082,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R (R (R Z5801 u63 63) u102 102) u106 106) u127 127),Z1945,Z1945⟩,⟨(R Z2758 u62 62),(R (R Z7398 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z497,(R (R Z4367 u63 63) u127 127),Z497,Z497⟩,⟨Z1336,(R Z5249 u102 102),Z1336,Z1336⟩,⟨Z2232,(R (R Z6334 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3041,(R (R Z7477 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7771 u104 104),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),Z4784,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5474 u102 102) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),(R Z6847 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z992,Z4953,Z992,Z992⟩,⟨Z1822,(R Z5663 u102 102),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4083,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1172 u24 24),(R Z5118 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2029 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2816 103),(R (R Z7416 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z525,(R (R Z4510 u63 63) u127 127),Z525,Z525⟩,⟨Z1359,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1359,Z1359⟩,⟨Z2249,Z6426,Z2249,Z2249⟩,⟨(R u126 Z3195 126),(R Z7512 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3533,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),Z4821,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5522,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u113 Z2506 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1027 88),(R Z5012 u102 102),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1838,(R (R Z5710 u96 96) u106 106),Z1838,Z1838⟩,⟨(R u60 Z2648 60),(R (R Z7240 u28 28) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4174,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1231 88),(R (R Z5156 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u45 Z2084 45),Z6078,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z550,(R Z4602 u102 102),Z550,Z550⟩,⟨Z1396,(R (R Z5351 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R Z2289 u106 106) u124 124),Z6666,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3323,(R (R Z7580 u28 28) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,(R Z4859 u102 102),Z904,Z904⟩,⟨Z1723,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2523 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨(R u93 Z1070 93),(R (R Z5050 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,(R (R (R Z5749 u63 63) u96 96) u127 127),Z1868,Z1868⟩,⟨Z2705,(R (R Z7297 u16 16) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z459,(R Z4270 u96 96),Z459,Z459⟩,⟨(R u93 Z1281 93),Z5198,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z574,(R (R Z4692 u63 63) u127 127),Z574,Z574⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5381 u63 63) u127 127),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),Z6777,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R (R Z7705 u28 28) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R Z7741 u104 104),(R u65 Z24 65)⟩,⟨Z615,Z4758,Z615,Z615⟩,⟨(R u93 Z1490 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,(R Z6829 u28 28),Z2382,Z2382⟩⟩,⟨⟨Z173,Z3658,Z173,Z173⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R u103 Z1796 103),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z4010,Z314,Z314⟩,⟨(R u88 Z1132 88),Z5089,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1950,(R (R (R Z5813 u63 63) u102 102) u127 127),Z1950,Z1950⟩,⟨(R u126 Z2769 126),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4386 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1344,(R (R Z5259 u96 96) u102 102),Z1344,Z1344⟩,⟨Z2237,(R (R Z6342 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7797 u104 104),(R u1 Z42 1)⟩,⟨Z714,Z4793,Z714,Z714⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z5480 u63 63) u102 102) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6851,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3722,Z190,Z190⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4972 u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1826,(R (R Z5673 u102 102) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,(R (R Z4118 u63 63) u127 127),Z343,Z343⟩,⟨(R u88 Z1179 88),(R Z5129 u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨(R u103 Z2832 103),(R (R Z7420 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z536,(R Z4534 u96 96),Z536,Z536⟩,⟨(R Z1381 u28 28),(R (R Z5302 u63 63) u127 127),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u60 Z2254 60),(R Z6538 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u126 Z3202 126),(R Z7520 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z776,Z4833,Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5537 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z6918,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z250,Z3793,Z250,Z250⟩,⟨Z1031,(R (R Z5020 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1847,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1847,Z1847⟩,⟨Z2666,(R Z7245 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u88 Z385 88),Z4194,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1239 88),(R Z5161 u102 102),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z2133 u106 106),Z6114,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2875 88),(R (R Z7447 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z556,(R (R (R Z4619 u63 63) u102 102) u127 127),Z556,Z556⟩,⟨Z1406,(R (R Z5362 u63 63) u127 127),Z1406,Z1406⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6720 u28 28),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3333,(R (R Z7587 u28 28) u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,Z4864,Z908,Z908⟩,⟨Z1734,(R (R Z5583 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R Z6948 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨(R u93 Z1083 93),(R Z5062 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R Z5768 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z4294,Z471,Z471⟩,⟨(R u93 Z1293 93),(R Z5211 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6286,Z2209,Z2209⟩,⟨(R u60 Z2949 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4717 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 Z1468 29),(R (R (R Z5389 u63 63) u102 102) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R (R Z7709 u28 28) u104 104),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R Z7746 u104 104),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4767 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5455 u96 96) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2409 109),(R Z6834 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z177,Z3677,Z177,Z177⟩,⟨Z979,Z4917,Z979,Z979⟩,⟨(R u103 Z1808 103),(R (R Z5642 u63 63) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4045 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1137 88),Z5097,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2021 103),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2778 126),(R (R Z7407 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4426 u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1348,(R Z5264 u96 96),Z1348,Z1348⟩,⟨Z2241,(R (R (R Z6347 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨(R u60 Z3060 60),(R (R Z7486 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R Z7806 u104 104),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),(R Z4802 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R (R (R Z5493 u63 63) u106 106) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6858 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1019,Z4981,Z1019,Z1019⟩,⟨Z1830,(R Z5688 u106 106),Z1830,Z1830⟩,⟨Z2626,(R (R Z7196 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z347,Z4130,Z347,Z347⟩,⟨(R u88 Z1183 88),(R (R Z5139 u96 96) u102 102),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2048,Z6022,Z2048,Z2048⟩,⟨Z2843,(R (R (R Z7435 u16 16) u28 28) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z541,(R (R (R Z4551 u63 63) u96 96) u127 127),Z541,Z541⟩,⟨(R Z1385 u28 28),Z5321,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u60 Z2259 60),Z6562,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z7525,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4844,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5545,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z6935 u16 16) u28 28) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z257,Z3801,Z257,Z257⟩,⟨Z1035,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1035,Z1035⟩,⟨Z1854,(R (R Z5732 u96 96) u106 106),Z1854,Z1854⟩,⟨(R Z2675 u124 124),(R Z7249 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4215,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u88 Z1248 88) u96 96),(R Z5174 u106 106),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨Z2157,Z6158,Z2157,Z2157⟩,⟨(R u88 Z2884 88),(R (R Z7451 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z560,(R Z4651 u106 106),Z560,Z560⟩,⟨Z1410,(R Z5368 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2300 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3351,Z7616,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨Z927,(R Z4872 u102 102),Z927,Z927⟩,⟨Z1754,(R (R Z5599 u96 96) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6953,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1102,Z5069,Z1102,Z1102⟩,⟨Z1925,Z5774,Z1925,Z1925⟩,⟨Z2737,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z477,(R Z4326 u96 96),Z477,Z477⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨Z2217,(R (R (R Z6306 u16 16) u28 28) u80 80),Z2217,Z2217⟩,⟨(R u126 Z2990 126),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z594,Z4733,Z594,Z594⟩,⟨(R u29 Z1472 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,(R Z7716 u28 28),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R Z7723 u28 28),(R u1 Z12 1)⟩,⟨Z605,Z4745,Z605,Z605⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z161,Z3644,Z161,Z161⟩,⟨Z933,(R (R (R Z4888 u63 63) u106 106) u127 127),Z933,Z933⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5610 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2553 113),(R Z6986 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3866,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1117 u24 24),Z5078,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1937,(R (R Z5796 u102 102) u106 106),Z1937,Z1937⟩,⟨(R Z2755 u62 62),Z7360,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z488,Z4354,Z488,Z488⟩,⟨(R Z1330 u28 28),(R (R Z5234 u63 63) u127 127),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2225,(R (R Z6326 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u60 Z3007 60),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7758 u64 64),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4777 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5466 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6842,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨Z986,Z4939,Z986,Z986⟩,⟨Z1819,(R Z5658 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4058,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1161,(R (R Z5114 u63 63) u127 127),Z1161,Z1161⟩,⟨(R (R u103 Z2026 103) u104 104),Z5958,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7413 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z518,(R (R Z4467 u63 63) u127 127),Z518,Z518⟩,⟨Z1356,(R (R Z5278 u102 102) u106 106),Z1356,Z1356⟩,⟨Z2246,Z6378,Z2246,Z2246⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7492,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z747 u16 16),(R (R Z4812 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5516,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,(R (R Z5005 u96 96) u106 106),Z1024,Z1024⟩,⟨Z1835,(R (R Z5701 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u60 Z2645 60),Z7205,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z366,(R Z4156 u102 102),Z366,Z366⟩,⟨Z1200,(R Z5148 u102 102),Z1200,Z1200⟩,⟨(R Z2053 u39 39),Z6062,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7440 u16 16) u28 28) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4587 u63 63) u127 127),Z546,Z546⟩,⟨Z1393,(R Z5341 u96 96),Z1393,Z1393⟩,⟨Z2275,Z6630,Z2275,Z2275⟩,⟨Z3319,Z7536,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5554 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z265,Z3817,Z265,Z265⟩,⟨(R u29 Z1051 29),Z5043,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1865 u104 104),(R (R (R Z5742 u63 63) u96 96) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2680 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4252 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5186 u63 63) u127 127),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4689 u63 63) u127 127),Z565,Z565⟩,⟨Z1447,Z5376,Z1447,Z1447⟩,⟨(R u45 Z2306 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,(R Z7695 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7734,(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4753,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5436 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6809,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z166,Z3651,Z166,Z166⟩,⟨Z957,(R (R Z4900 u63 63) u127 127),Z957,Z957⟩,⟨(R Z1788 u39 39),(R (R Z5618 u102 102) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z7009 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z3923,Z305,Z305⟩,⟨(R u88 Z1122 88),Z5083,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1946,(R Z5802 u102 102),Z1946,Z1946⟩,⟨(R Z2760 u62 62),(R (R (R Z7400 u16 16) u28 28) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z499,Z4374,Z499,Z499⟩,⟨Z1337,Z5253,Z1337,Z1337⟩,⟨Z2233,(R (R Z6335 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3045,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7773 u104 104),(R u1 Z39 1)⟩,⟨(R Z694 u16 16),Z4789,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5475 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),(R Z6848 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨Z993,Z4960,Z993,Z993⟩,⟨Z1823,Z5667,Z1823,Z1823⟩,⟨(R u113 Z2605 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,(R Z4094 u106 106),Z340,Z340⟩,⟨(R u88 Z1175 88),Z5122,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u103 Z2819 103),(R (R Z7417 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z531,(R (R Z4511 u63 63) u127 127),Z531,Z531⟩,⟨Z1360,(R Z5292 u106 106),Z1360,Z1360⟩,⟨(R u60 Z2250 60),Z6434,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u126 Z3196 126),(R Z7513 u28 28),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),(R (R Z4825 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5527,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2507 113),Z6903,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1028 88),(R Z5014 u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1839,(R Z5711 u96 96),Z1839,Z1839⟩,⟨Z2651,(R Z7241 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4186 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1233 88),(R (R Z5158 u102 102) u106 106),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u45 Z2090 45),Z6094,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u88 Z2870 88),(R (R Z7444 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z551,(R Z4606 u102 102),Z551,Z551⟩,⟨Z1400,(R Z5352 u96 96),Z1400,Z1400⟩,⟨(R (R Z2291 u106 106) u124 124),Z6690,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3325,(R Z7581 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z905,(R Z4861 u106 106),Z905,Z905⟩,⟨Z1729,Z5573,Z1729,Z1729⟩,⟨(R u49 Z2524 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3823,Z275,Z275⟩,⟨(R u93 Z1076 93),(R (R Z5053 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),(R (R Z5754 u102 102) u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨(R u93 Z1286 93),(R Z5199 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z6239,Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z580,(R (R Z4706 u63 63) u127 127),Z580,Z580⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5383 u102 102) u106 106),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3384,(R (R Z7706 u28 28) u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7742 u104 104),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),(R Z4759 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5445 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R (R Z6831 u28 28) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z174,Z3672,Z174,Z174⟩,⟨Z967,(R Z4914 u106 106),Z967,Z967⟩,⟨(R u103 Z1797 103),(R Z5633 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2577 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z317,(R Z4016 u102 102),Z317,Z317⟩,⟨(R u88 Z1133 88),(R Z5093 u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u103 Z2015 103),(R Z5838 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2771 126),(R (R Z7404 u16 16) u80 80),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z508 u106 106),Z4406,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1345,(R (R Z5261 u96 96) u106 106),Z1345,Z1345⟩,⟨Z2238,(R (R Z6343 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7483 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R Z7798 u104 104),(R u1 Z43 1)⟩,⟨Z715,Z4794,Z715,Z715⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5488 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6853,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3724,Z191,Z191⟩,⟨(R (R Z1015 u24 24) u28 28),Z4974,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1827,(R Z5674 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2615 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4119 u63 63) u127 127),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1180 88),Z5133,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2045,Z6002,Z2045,Z2045⟩,⟨(R Z2835 u127 127),(R (R Z7421 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z537,(R Z4538 u96 96),Z537,Z537⟩,⟨(R Z1382 u28 28),(R (R Z5306 u63 63) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2255,Z6542,Z2255,Z2255⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7521 u28 28) u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3570,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z830,(R (R Z4837 u63 63) u127 127),Z830,Z830⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5538 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6924 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z251,Z3794,Z251,Z251⟩,⟨(R u88 Z1032 88),(R (R Z5022 u102 102) u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1848,(R (R Z5719 u96 96) u102 102),Z1848,Z1848⟩,⟨Z2667,(R Z7246 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u88 Z391 88),Z4198,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1240 88),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2150,Z6130,Z2150,Z2150⟩,⟨Z2877,(R (R Z7448 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z557,(R (R (R Z4620 u63 63) u102 102) u127 127),Z557,Z557⟩,⟨Z1407,(R Z5363 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6722,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R Z7589 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z920,(R (R Z4867 u63 63) u127 127),Z920,Z920⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6949,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1091,(R Z5064 u102 102),Z1091,Z1091⟩,⟨(R u45 Z1880 45),(R Z5769 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2726 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z472,Z4298,Z472,Z472⟩,⟨(R u93 Z1299 93),Z5212,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R (R Z6294 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z2962 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4718 u63 63) u127 127),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1469 29),(R Z5398 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3394,(R (R Z7710 u28 28) u104 104),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R (R Z7747 u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4771,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,(R (R Z5457 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6838 u28 28) u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z178,Z3689,Z178,Z178⟩,⟨Z982,(R (R Z4920 u63 63) u127 127),Z982,Z982⟩,⟨(R u103 Z1809 103),(R (R Z5646 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4046 u63 63) u127 127),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1140,Z5098,Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R (R Z5856 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2783 u102 102),(R (R Z7408 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z512,(R Z4442 u106 106),Z512,Z512⟩,⟨Z1349,(R (R (R Z5267 u63 63) u96 96) u127 127),Z1349,Z1349⟩,⟨Z2242,Z6350,Z2242,Z2242⟩,⟨(R u60 Z3066 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R (R Z7807 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),Z4803,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5495,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2484 u80 80),(R Z6860 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1020 88),(R Z4982 u102 102),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1831,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1831,Z1831⟩,⟨Z2628,(R (R Z7197 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,⟨(R u88 Z1184 88),(R (R Z5141 u96 96) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2049,(R Z6026 u64 64),Z2049,Z2049⟩,⟨Z2846,(R (R (R (R Z7436 u16 16) u28 28) u80 80) u104 104),Z2846,Z2846⟩⟩,⟨⟨Z542,(R (R (R Z4552 u63 63) u96 96) u127 127),Z542,Z542⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨Z2260,Z6578,Z2260,Z2260⟩,⟨(R u126 Z3304 126),Z7526,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4848 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3810,Z261,Z261⟩,⟨Z1039,(R Z5036 u106 106),Z1039,Z1039⟩,⟨Z1858,(R (R Z5733 u96 96) u106 106),Z1858,Z1858⟩,⟨(R Z2676 u124 124),Z7251,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4218 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R (R Z5177 u63 63) u106 106) u127 127),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2158,(R (R Z6174 u16 16) u80 80),Z2158,Z2158⟩,⟨(R Z2887 u104 104),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z561,(R Z4654 u106 106),Z561,Z561⟩,⟨Z1411,(R Z5369 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6754,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7689 u28 28) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨Z929,(R (R (R Z4875 u63 63) u102 102) u127 127),Z929,Z929⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5601 u96 96) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2549 113),Z6954,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1112,(R (R Z5072 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1930,Z5775,Z1930,Z1930⟩,⟨Z2744,Z7323,Z2744,Z2744⟩⟩,⟨⟨Z478,Z4331,Z478,Z478⟩,⟨Z1316,(R (R Z5221 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2219,(R (R (R Z6307 u16 16) u28 28) u80 80),Z2219,Z2219⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7468 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z595,Z4737,Z595,Z595⟩,⟨(R u29 Z1473 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6788 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3412,(R (R Z7717 u28 28) u64 64),Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33140 ok33140)
