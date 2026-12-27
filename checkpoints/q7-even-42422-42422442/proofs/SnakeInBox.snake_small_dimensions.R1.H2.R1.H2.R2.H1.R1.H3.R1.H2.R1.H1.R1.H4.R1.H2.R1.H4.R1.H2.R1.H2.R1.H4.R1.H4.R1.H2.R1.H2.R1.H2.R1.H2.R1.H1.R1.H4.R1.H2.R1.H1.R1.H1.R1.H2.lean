import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35138 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211625) (lf 1098997069622706246) (lf 155653)) (node (lf 15637880999) (lf 1134992876326518812) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 1130531059214909452) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 972855594232954892) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143286557491204) (lf 1134992876326379548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169870) (lf 139651667968076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 1062939682415673380) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16309182643) (lf 1153029266276384782) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 98966985932852) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 9371810776238875213870) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 140754334285892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9335178535360133824700) (lf 972886381230080022) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221203) (lf 10201235480) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 112157702914124) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 8781316786604770230280) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 8781478938181588418608) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3539313) (lf 1099008065946943596) (lf 1335443)) (node (lf 1044936280432230536) (lf 100067235512366) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687899719) (lf 882790748645785614) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772246187) (lf 1153018271025725452) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167489035) (lf 13422362659) (lf 5167489035) (lf 5167489035)) (node (lf 62125695688749) (lf 6641611587432091074604) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663175) (lf 1130537658029604902) (lf 1663175) (lf 1663175)) (node (lf 138554908639412) (lf 1153051256509267982) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 810731505810817156) (lf 918839882200670272) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669463) (lf 7896125296833490157620) (lf 135802102669463) (lf 135802102669463)) (node (lf 761883) (lf 138004682965102) (lf 761883) (lf 761883)) (node (lf 141304359002337) (lf 8560081973902582349860) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 532509) (lf 7084360455804573614104) (lf 532509) (lf 532509)) (node (lf 4094074925) (lf 1144037459111051360) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 9002749773083725561864) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1108004267401068592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 1153055660864077932) (lf 13221568645)) (node (lf 59926672416805) (lf 123157382692916) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 882790749048438804) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 9076861010750892507148) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 918828892453707914) (lf 1335408) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 15034056904) (lf 1071953478740197424) (lf 15034056904) (lf 15034056904)) (node (lf 1112522164304265398) (lf 8707691946493453205524) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386017198226) (lf 1135017065582231619) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4362543159) (lf 100063075008566) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 140753327317100) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 1071975469576732708) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418740527108) (lf 1143997876692451352) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 1130511267736879112) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 1044953873154637880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 918817891968114712) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511117) (lf 123158187999296) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906181) (lf 1130504671606538262) (lf 128107668906181) (lf 128107668906181)) (node (lf 1144045712696983726) (lf 7305658328797149446158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 106505) (lf 918828892922937388) (lf 106505) (lf 106505)) (node (lf 93091568025198314593222676) (lf 963864885774172204) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 1107986671322202139) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 6493992586751244533782) (lf 2056435) (lf 2056435))) (node (node (lf 101715094462613) (lf 123152819290179) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845495992472) (lf 1008911876090396736) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 7231763262812585050120) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 972886382303821862) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 140754333794312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274567) (lf 1062968268442927112) (lf 7047274567) (lf 7047274567)) (node (lf 3359063) (lf 1062968272469459012) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 9003074066341757288518) (lf 1106053)) (node (lf 15637815461) (lf 98967589650476) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 1098963530625744908) (lf 1613893) (lf 1613893)) (node (lf 7584161893) (lf 1153002877862707212) (lf 7584161893) (lf 7584161893))) (node (node (lf 10268778629) (lf 11678277678) (lf 10268778629) (lf 10268778629)) (node (lf 97318524477583) (lf 16912449620) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601103884) (lf 140754334023716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727329415253) (lf 9076689875064563744782) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 98966986162228) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 7084369478396991160372) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 1130531063107223622) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902398014) (lf 1108004265656238102) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 9298167931624653324364) (lf 1466539) (lf 1466539)) (node (lf 15101305049) (lf 7231799291609604079624) (lf 15101305049) (lf 15101305049)) (node (lf 3359023) (lf 972885283463266352) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3424633) (lf 140753462034542) (lf 872488965)) (node (lf 3154468875) (lf 11677630510) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 1044920335231418382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727060930605) (lf 8560117989505461846028) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42334217805837) (lf 13691543628) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 8264925065921484406828) (lf 4362477613) (lf 4362477613)) (node (lf 1958087) (lf 828759098861748272) (lf 1958087) (lf 1958087)) (node (lf 7986667575) (lf 6789077440436839301140) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 1008911876090257472) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322663) (lf 1135006070466052148) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 17181925592) (lf 680011) (lf 680011)) (node (lf 141304291885280) (lf 1153018272636338212) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 794649) (lf 8264961083723387158552) (lf 794649) (lf 794649)) (node (lf 8389107757) (lf 698136016694919176) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 972868788104249352) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1153049059767681072) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 1153056760912593012) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 105565330604086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1477237857281671176) (lf 1044920335634071572) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1135037413527748780) (lf 9002677718788222386190) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3154239499) (lf 16912449603) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130538758212337712) (lf 14430134419) (lf 14430134419)) (node (lf 7986913337) (lf 972885281584218132) (lf 7986913337) (lf 7986913337))) (node (node (lf 1253401) (lf 112155823800387) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 9371954895824997842998) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956932425629850) (lf 140754334629998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 1153051257985663012) (lf 3178761) (lf 3178761))) (node (node (lf 12148121765) (lf 98966515908636) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 138003205914632) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645)) (node (lf 3457353) (lf 1108004267937939512) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 112163608428616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270217) (lf 1130534358420930582) (lf 14564270217) (lf 14564270217)) (node (lf 62129722695729) (lf 972874286065123342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 94568939651116) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 1144008871808729132) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653084887) (lf 891820488761327684) (lf 135804653084887) (lf 135804653084887)) (node (lf 14020088513050675347516) (lf 972868789043773462) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 119309428007063) (lf 138546787516483) (lf 119309428007063) (lf 119309428007063)) (node (lf 499739) (lf 963875880890449984) (lf 499739) (lf 499739)) (node (lf 14832738461) (lf 8781289765007005958152) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 1044953871946678310) (lf 3195173) (lf 3195173))) (node (node (lf 12282290311) (lf 7527082315773431414812) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 738675560435449868) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 140751984984072) (lf 7449927719) (lf 7449927719)) (node (lf 3440987) (lf 140751985475652) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1153055658313941062) (lf 1597573)) (node (lf 12416589961) (lf 112161729380396) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115941660810297348) (lf 698139315632504846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 972867688861040652) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 12080144436) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 138552827412566) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738501) (lf 882796796832153638) (lf 14832738501) (lf 14832738501)) (node (lf 7852433461) (lf 1071975468100337678) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 1144021519816441908) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7527136372163099492404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687688) (lf 1130537660177088582) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358953151) (lf 1153052356557783062) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 121506572181645) (lf 774702704428941336) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 1135030259721961556) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 8781325793804024987656) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375413) (lf 972886382974910512) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 9076861061328427384936) (lf 2483134469)) (node (lf 11745452171) (lf 138550143057966) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 1130534357884059662) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639757) (lf 972886380558991372) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 688195) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333678124) (lf 7527082324569524437036) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1958031) (lf 891809493645049904) (lf 1958031) (lf 1958031)) (node (lf 135805995245751) (lf 1153003977911222292) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615582834835) (lf 107215269527616) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 7379562420672666271798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1130537662458789992) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 1153022670682914852) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 9298077831044803428376) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 8707655911099364409352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 9076870037741356564528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 123157516910646) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 1098963531162615828) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 7305586271203111387150) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 7527172396562072010796) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200348022960848916) (lf 118759605100600) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693418338862825528) (lf 1044953870738718740) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910025) (lf 112163273179212) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 900825486107148352) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402717) (lf 140754334695542) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 9076590809066900946982) (lf 3244301) (lf 3244301))) (node (node (lf 15369412773) (lf 112160655638556) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 1130533257969762312) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (node (lf 3457357) (lf 1153051259327840312) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 878297595318222876) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 13422690376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 140754333909014) (lf 1679563) (lf 1679563)) (node (lf 1657386792527921200) (lf 1153018271159943182) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013723795) (lf 1135014320024813612) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 9297969756748374245422) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1044942876092203076) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719085) (lf 9002803823975835500566) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119309428007049) (lf 7895909108658213191704) (lf 119309428007049) (lf 119309428007049)) (node (lf 417835) (lf 9371954901322555981888) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 5534689829625983565832) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 1108004266729979942) (lf 3326245) (lf 3326245))) (node (node (lf 11879637157) (lf 9371765730346996776988) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151800) (lf 828747552983023628) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (node (lf 3440993) (lf 9076861041537218084932) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1099005866923688040) (lf 1597575)) (node (lf 828759099600830600) (lf 11543642156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 747682759824424974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 972874285930905612) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 1130531060959739942) (lf 14832738445) (lf 14832738445)) (node (lf 138554908754148) (lf 9003056021156922195982) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 864790092018352180) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866572952) (lf 127557845606504) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445881521099734106302) (lf 6789194542823244169252) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282651873420) (lf 7084333434206809341976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575925) (lf 1144052852273938516) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 7231862342004387381256) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 1044953872617766960) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 9003083094431732973676) (lf 4630814725)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 747682760227078164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 1098997065730392076) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 9297969755648862617644) (lf 12953460909) (lf 12953460909)) (node (lf 1679561) (lf 1044931880975925296) (lf 1679561) (lf 1679561)) (node (lf 135805189939383) (lf 8707655917696434176020) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782161559) (lf 918844288233209928) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 9371810780636921724982) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130534364192292972) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 9002902910864219226148) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1143997876692221976) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 1130500272620437512) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 1153018270757289992) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 972885284000137272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 109964048269376) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 738675561106538518) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 7305649321597894688782) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288457229) (lf 810742495423397932) (lf 3288457229) (lf 3288457229)) (node (lf 64325255864341) (lf 9371864818334892130348) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 1153049057888632852) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 138549404860500) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 7896125303430559924288) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 5460875831733246869512) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 972885282792177702) (lf 3162391) (lf 3162391))) (node (node (lf 10846928735012479320070) (lf 10469900316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 1130537656016338952) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 9002902895471056437256) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 1153056756886061112) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 828752501791981604) (lf 1663115) (lf 1663115)) (node (lf 16443662547) (lf 9076626824669780443150) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 107214061568046) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8264961095818015064110) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513900345131228) (lf 9076626829067826954262) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548467) (lf 1144024264971288648) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 7231790284410349322248) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 1153052357631524902) (lf 3260711) (lf 3260711))) (node (node (lf 12416589991) (lf 8265060165114212745244) (lf 12416589991) (lf 12416589991)) (node (lf 565315) (lf 1130512367516958732) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 9076870015751124008968) (lf 16577847527) (lf 16577847527)) (node (lf 3162467) (lf 1153056757691367492) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 1108004268877463622) (lf 155655)) (node (lf 15637733513) (lf 9371909845535072895004) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 1062926485121359884) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8707502790911056789516) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 11544059948) (lf 10268778631) (lf 10268778631)) (node (lf 97318524510375) (lf 14362001492) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249052438445024641036) (lf 1071946881670430756) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224480056519836713138) (lf 972886380693209102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 107214463991860) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 918829987132964910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 118760544624710) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 1153030366324899862) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1135019264605585484) (lf 1564843) (lf 1564843)) (node (lf 193520556818524) (lf 1153002877594271752) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440941) (lf 9002839867066505691184) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1108015265201700972) (lf 1597587)) (node (lf 1044936280432214152) (lf 105564793733166) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47833655336967) (lf 1130512367651176462) (lf 47833655336967) (lf 47833655336967)) (node (lf 9224444023324234301610) (lf 7231952416195958210572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020136461) (lf 13423108168) (lf 3020136461) (lf 3020136461)) (node (lf 4362477615) (lf 6715398563727063498796) (lf 4362477615) (lf 4362477615)) (node (lf 1958091) (lf 1130538757541249062) (lf 1958091) (lf 1958091)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 918841539252813888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 918833287546896436) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 138005085618292) (lf 778323) (lf 778323)) (node (lf 141304359002305) (lf 8781442902787499622436) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 794653) (lf 8264952076524132401176) (lf 794653) (lf 794653)) (node (lf 4094074909) (lf 9372081019704308629600) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 1153011673687425032) (lf 1892547) (lf 1892547)) (node (lf 3473723) (lf 140751985311792) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 1153056760375722092) (lf 10000375941)) (node (lf 59926672416781) (lf 12080513076) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 1130511268542185492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1067481769849749676) (lf 1153051256375050252) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980775231620) (lf 917571) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 9297978762848117375020) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1098975076504469552) (lf 1728595) (lf 1728595)) (node (lf 1144050110474928310) (lf 9002839851673342902292) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026202252887867526) (lf 1135017070347386952) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 8265105215404137693238) (lf 3825655833) (lf 3825655833)) (node (lf 1728667) (lf 140754334613612) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 1098997067341004836) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927599370608674) (lf 9372080980121890029592) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592311) (lf 891797947497889800) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1153022668803866632) (lf 7852564517) (lf 7852564517)) (node (lf 3375433) (lf 1062968271664152632) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4764917767) (lf 83568521404440) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 12885819456) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502109321) (lf 1130512368188047382) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946281) (lf 972868788506902542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288440841) (lf 918841537910636588) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740197) (lf 1008900882047959084) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 1130538758749208632) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056427) (lf 972867689532129302) (lf 2056427) (lf 2056427))) (node (node (lf 119307280507029) (lf 1135030264486920288) (lf 119307280507029) (lf 119307280507029)) (node (lf 516157) (lf 105560633147456) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 7305550239107557474312) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 8707755006783841157158) (lf 3490077) (lf 3490077))) (node (node (lf 12282355879) (lf 7527046286976412385308) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744825) (lf 698136016963354636) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1071975467697684488) (lf 7047274535) (lf 7047274535)) (node (lf 3424599) (lf 1071975471724216388) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 9076861042636729712710) (lf 1138821)) (node (lf 12416491657) (lf 100067101294636) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 1107970729880502284) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 8707538819708075819020) (lf 7584161865) (lf 7584161865))) (node (node (lf 110511187370117) (lf 11677491246) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221927) (lf 17046683732) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980293) (lf 792724804284579878) (lf 13758980293) (lf 13758980293)) (node (lf 8389566549) (lf 1153030365788028942) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840616371656237060) (lf 107214464221236) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508503) (lf 7379517383576880857140) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509721) (lf 1062958374113345606) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544365527102) (lf 140751985098774) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1946329101) (lf 139648178307096) (lf 1946329101) (lf 1946329101)) (node (lf 1466523) (lf 9371954907919625748556) (lf 1466523) (lf 1466523)) (node (lf 141302345474265) (lf 7305586267904576503816) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457327) (lf 8707746005082144538672) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1108019663248212084) (lf 1409359877)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 1130531059349127182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 13690830915) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 783720900679024684) (lf 62126769446957) (lf 62126769446957)) (node (lf 1630351) (lf 1130504673351368752) (lf 1630351) (lf 1630351)) (node (lf 69826975031351) (lf 972859992816402452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256632912558071889926) (lf 1008913531800387648) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 9298167918430513791028) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 1062977065811017832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291885248) (lf 972878685588095012) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 6510092313) (lf 9371765728147973521432) (lf 6510092313) (lf 6510092313)) (node (lf 8389107741) (lf 698139315229851656) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 9003074054247129382960) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 109963377180726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512069) (lf 1130531059751780372) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 6124994650483552600078) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 16913031292) (lf 3154239495) (lf 3154239495)) (node (lf 16308920467) (lf 864785693971841068) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771729391762) (lf 140754334122032) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986815033) (lf 1153029266679037972) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910037) (lf 112163272949836) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 1144014369366868022) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810525) (lf 1130538762775740532) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1153055656032239652) (lf 3211529) (lf 3211529))) (node (node (lf 11611185285) (lf 100066027552796) (lf 11611185285) (lf 11611185285)) (node (lf 8523341879) (lf 1044920334828765192) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 8781532959386884407304) (lf 15638241477) (lf 15638241477)) (node (lf 3490121) (lf 140751985377336) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 13422461000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 1130537656955863062) (lf 15638012041) (lf 15638012041)) (node (lf 13577312605488510992432) (lf 8781442890692871716878) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 107213927350316) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 9372080991117006307372) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 1130512371275055172) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675216444) (lf 1153012774138593302) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101715094446217) (lf 1144052856904466556) (lf 101715094446217) (lf 101715094446217)) (node (lf 516147) (lf 9371909865326282195008) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 9002650693891923230728) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 1062968270456193062) (lf 3227941) (lf 3227941))) (node (node (lf 15503515783) (lf 810733700471226396) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 747682759690207244) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1153056757825585222) (lf 1138823)) (node (lf 15637881009) (lf 11543412780) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115943859833552900) (lf 698140415144149006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 9002749775282748817420) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9597722763) (lf 13087703092) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15906480325) (lf 1130511269750145062) (lf 15906480325) (lf 15906480325)) (node (lf 68727329169461) (lf 1098997065864609806) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657349) (lf 878307492667850806) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 864790090139303988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687640) (lf 1130538759688732742) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358887647) (lf 1153056754604359702) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 846763051944411276) (lf 8264916047727113371672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 1144037459110920276) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 1153003977105915912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1153051262549065832) (lf 4630618117)) (node (lf 15772016811) (lf 139649654702126) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 1130538755930636302) (lf 15503909063) (lf 15503909063)) (node (lf 139104127639725) (lf 1153030365653811212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 1597524) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702701) (lf 810742496564248620) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 1130512369932877872) (lf 16040681615) (lf 16040681615)) (node (lf 140204310323415) (lf 6493992585651732906004) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118207768879251) (lf 1135014321366990912) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 972885282657959972) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1008889885857841176) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 747682759421771784) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 8781442887394336833544) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1153052358302613552) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 702645109250031640) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292621) (lf 12214730806) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 1130538756333289492) (lf 13490512009) (lf 13490512009)) (node (lf 17114718443) (lf 972859992413749262) (lf 17114718443) (lf 17114718443))) (node (node (lf 95667109314694) (lf 783720904101576748) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638579221) (lf 918828887621337132) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879316) (lf 138003206307896) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716105818168) (lf 1062968269248233492) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 3825410071) (lf 1135019267223158860) (lf 3825410071) (lf 3825410071)) (node (lf 12953526455) (lf 9298059838636526469184) (lf 12953526455) (lf 12953526455)) (node (lf 6510321693) (lf 972854494452875272) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 1153018272770555942) (lf 3244303) (lf 3244303))) (node (node (lf 8412526040113556504708) (lf 10469670940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1071941932593037320) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 972886380290555912) (lf 15906676901) (lf 15906676901)) (node (lf 3490125) (lf 9003083065844430651448) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355835527) (lf 810737553593761820) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1130494776941264932) (lf 15772262603) (lf 15772262603)) (node (lf 1990771) (lf 7231952417295469838350) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 810743601377476654) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 7084369475098456277038) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130531062973005892) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 9076590800270807924758) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828746454143238280) (lf 94568200896536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417819) (lf 1135012667536048192) (lf 417819) (lf 417819)) (node (lf 8523604055) (lf 6051198663690790535176) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 9003074048749571244070) (lf 3162407) (lf 3162407))) (node (node (lf 12416508069) (lf 7527136358968959959068) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151792) (lf 1130504670935449612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375)) (node (lf 3473761) (lf 1153051260133146692) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1108013066178445416) (lf 1204363)) (node (lf 1044936280432230564) (lf 138550008840236) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026930679425286276) (lf 1130494775464869902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 8707655913298387664908) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 16912449648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480269) (lf 1062940781927301158) (lf 15906480269) (lf 15906480269)) (node (lf 1135041812513980596) (lf 1153049057485979662) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6641530511650192507012) (lf 107214598438966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505339063) (lf 9298023803242437673012) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 138004280311912) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 7231916400593078714404) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414155484147122316) (lf 783709903683698712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575917) (lf 9371954913417183887446) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 7305649318299359805448) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 1062968271127281712) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9076870070726705397868) (lf 9463472261)) (node (lf 26941055131685) (lf 112162266251316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1130494775867523092) (lf 1646665) (lf 1646665)) (node (lf 130307497500845) (lf 1108004264985149452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 774704907278172292) (lf 15033720928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961004) (lf 9371756731943835041836) (lf 105564995961004) (lf 105564995961004)) (node (lf 1843405) (lf 1130531061630828592) (lf 1843405) (lf 1843405)) (node (lf 1144050111280365782) (lf 9002803822876323872788) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782145159) (lf 109956800512067) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 7896107283534492270646) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 1099008061853302892) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 1153030367264423972) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 9371909843336049639448) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 828747552714588168) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 7231952413996934955016) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 1153029269094957112) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 13087473688) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 112163071557696) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 1130494776001740822) (lf 14564270277) (lf 14564270277)) (node (lf 140203773452463) (lf 972867688995258382) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122889) (lf 864785697394393132) (lf 122889) (lf 122889)) (node (lf 64324987297813) (lf 1008900880974118956) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 9003074038853966594068) (lf 1040507) (lf 1040507))) (node (node (lf 31337759285257) (lf 138546787287107) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 918839884616663104) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 5534662808028219293704) (lf 8389369933) (lf 8389369933)) (node (lf 3277079) (lf 8707745999584586399782) (lf 3277079) (lf 3277079))) (node (node (lf 10847144912193109418018) (lf 138548935098396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1144019871287656622) (lf 1107970729612066824) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9003074085041038983332) (lf 9076689871766028861448) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473749) (lf 972886384317087812) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7305658333200028598407) (lf 89620667334684) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 123158993305676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 882795697320525860) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 1153022669206519822) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 819754099167117364) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 9371765740242601426990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130537660042870852) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 1153022669743390742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972878684850667656) (lf 105563317338136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548459) (lf 1135017065582559304) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 7305577260705321746440) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 7231952435987167510576) (lf 3309863) (lf 3309863))) (node (node (lf 11879637129) (lf 918820093407363100) (lf 11879637129) (lf 11879637129)) (node (lf 581699) (lf 118757658820620) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1153052355618258952) (lf 16040911047) (lf 16040911047)) (node (lf 3195235) (lf 1044953874094161990) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 155659) (lf 3178861) (lf 140751985492038) (lf 155659)) (node (lf 12416589989) (lf 1134992876326748188) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 1062934733606715404) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 6493920523659648335884) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370119) (lf 11543273516) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221931) (lf 15033172052) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249124496039062568972) (lf 1098968479434702884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007157) (lf 8707754993589701623822) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 963877534721294388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 1008901981559586862) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 138003206422598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 1044953870872936470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 123155503644696) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 1144026463994544204) (lf 1564827) (lf 1564827)) (node (lf 15101321433) (lf 6124994647185017716744) (lf 15101321433) (lf 15101321433)) (node (lf 3457325) (lf 9076626843361478115376) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 140753327816812) (lf 7158066364012550996100)) (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 118757658837006) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941613) (lf 7305739392490930634764) (lf 1941613) (lf 1941613))) (node (node (lf 5167620109) (lf 13422362691) (lf 5167620109) (lf 5167620109)) (node (lf 62126769446959) (lf 7084333445201925619756) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663119) (lf 140754334040102) (lf 1663119) (lf 1663119)) (node (lf 8523800663) (lf 1153055654555844622) (lf 8523800663) (lf 8523800663))) (node (node (lf 810733705035423876) (lf 105558753960000) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135801968418983) (lf 9298077846437966217268) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 138005219836022) (lf 778315) (lf 778315)) (node (lf 141304358772929) (lf 9002803831672416895012) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6510092317) (lf 7084369463003828371480) (lf 6510092317) (lf 6510092317)) (node (lf 8389107765) (lf 1144052852273938544) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 7231871349203642138632) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 8781695110963702595632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 1153055660998295662) (lf 11074117765)) (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477237857281687620) (lf 1130512368053829652) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1135037413930401964) (lf 1153055654421626892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918828892453707908) (lf 1597552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 7527136367765052981292) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1130537658700693552) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 9076626827968315326484) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870386017198214) (lf 1144024267454660680) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362543157) (lf 963870383332311094) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 1108004266595762212) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 94568469331996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 1130512367248523272) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 7305793433487435923464) (lf 6778560549) (lf 6778560549)) (node (lf 3408201) (lf 1071975470918910008) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4765048839) (lf 1134990677303123992) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 138551351017536) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 138003206029334) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946225) (lf 9076545759876487626766) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 401421) (lf 94568939421740) (lf 401421) (lf 401421)) (node (lf 101716973740181) (lf 9298167914032467279916) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 140749837656120) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 6494001593950499291158) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1144037459110920259) (lf 101715094462601) (lf 101715094462601)) (node (lf 499763) (lf 1135012667535818816) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 972855593964519432) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 8781541983078813581350) (lf 3211553) (lf 3211553))) (node (node (lf 11745419399) (lf 774704905331245084) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 698139315498287116) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986864231) (lf 1098997065461956616) (lf 7986864231) (lf 7986864231)) (node (lf 3490135) (lf 1098997069488488516) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1153051260267364422) (lf 1204357)) (node (lf 15637880997) (lf 105564659515436) (lf 15637880997) (lf 15637880997)) (node (lf 42336097181701) (lf 1130538755796418572) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282160193960349040712) (lf 6493992581253686394892) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490135177) (lf 13087653934) (lf 13490135177) (lf 13490135177)) (node (lf 105015105872015) (lf 123159664394326) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980237) (lf 1130500274633703462) (lf 13758980237) (lf 13758980237)) (node (lf 8389566517) (lf 1044953870336065550) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321931657363) (lf 1135006073083625524) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 8264961099116549947444) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441666201) (lf 1130533262130511942) (lf 119311441666201) (lf 119311441666201)) (node (lf 115457101795695841518534718) (lf 1153049058022850582) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 85837127663780156267462668) (lf 7084324427007554584600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 1144026463994773580) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 972859992011096072) (lf 17248821469) (lf 17248821469)) (node (lf 3178801) (lf 9076680886557006659632) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 140753864687732) (lf 2483101701)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 1062934733740933134) (lf 14430052551) (lf 14430052551)) (node (lf 68726792233005) (lf 1153022669072302092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 13691805772) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 7084360466799689891884) (lf 7583703085) (lf 7583703085)) (node (lf 1958111) (lf 882802294390292528) (lf 1958111) (lf 1958111)) (node (lf 140204310421719) (lf 8559964871516177481748) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777027746147745798) (lf 105564055928896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 1135006070466281524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 1157564759124213952) (lf 8707691955289546227748) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 794689) (lf 7379562404179991855128) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 698140414741495816) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 1153012773199069192) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 9076861030542101807152) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 12214501430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125765) (lf 1062934734143586324) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826572574767) (lf 6789077437138304417806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1215997189164187654) (lf 17046986878) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1130511270958104632) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 972886381095862292) (lf 7852597305) (lf 7852597305))) (node (node (lf 13745439023113) (lf 1008918473160097859) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 900825484228100160) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321749) (lf 140753864188020) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 6789194543922755797030) (lf 3293449) (lf 3293449))) (node (node (lf 15369347237) (lf 105563585773596) (lf 15369347237) (lf 15369347237)) (node (lf 8523341871) (lf 1130531058946473992) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 9002893888271801679880) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 1153049060304551992) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 117661166649416) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906121) (lf 1130538756467507222) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657386792662171696) (lf 9002803819577788989454) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 7084360467899201519662) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 118760410406980) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050138345532) (lf 6789194535126662774806) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 119307280490633) (lf 85772107743256) (lf 119307280490633) (lf 119307280490633)) (node (lf 516139) (lf 1008911877164236864) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 9076437670186895654920) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 1071975469710950438) (lf 3260709) (lf 3260709))) (node (node (lf 100617059360903) (lf 8264952078723155656732) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 1130494775330652172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 9003056017858387312648) (lf 7986798631) (lf 7986798631)) (node (lf 3375457) (lf 1153049061109858372) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1062977069904658536) (lf 1204359)) (node (lf 15637815433) (lf 117659287601196) (lf 15637815433) (lf 15637815433)) (node (lf 1026932878649893058) (lf 1130485979371716622) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925227) (lf 972868788372684812) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 15033303136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758931085) (lf 1130512369261789222) (lf 13758931085) (lf 13758931085)) (node (lf 139104664576181) (lf 1108004265119367182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339658901) (lf 900827140072210486) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 7896071253637961613364) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311374549144) (lf 140750777180230) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 6494001601647080685604) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 990878240020267148) (lf 774702706307989528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 138546787516500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 6125057697579801018376) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 9076689893756261417008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 1153055660595642472) (lf 2483200005)) (node (lf 15771984011) (lf 100067638165556) (lf 15771984011) (lf 15771984011)) (node (lf 14430036103) (lf 140754333843470) (lf 14430036103) (lf 14430036103)) (node (lf 130307900154029) (lf 1044953870201847820) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751783085) (lf 8264952087519248678956) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 118759068229680) (lf 16040648847) (lf 16040648847)) (node (lf 140204310323383) (lf 8707601874500905631764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615582834823) (lf 1144021520621748288) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 140754334580840) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1153029267752779812) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 83570400591896) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 1130494775062216712) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 9002803816279254106120) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 9076897059339120836656) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 878287699444989976) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 138550679928886) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906183) (lf 140747891441684) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773485231) (lf 9076473702282449567758) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1006739465) (lf 878297596391964716) (lf 1006739465) (lf 1006739465)) (node (lf 31339638464533) (lf 8265060173910305767468) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 206716105719864) (lf 140751985082388) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 31337759301641) (lf 1135019264605519939) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 9371846814931498893376) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 8707493781512778776584) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 972878685722312742) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 117658213859356) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 1130534357481406472) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 8707754990291166740488) (lf 16443547845) (lf 16443547845)) (node (lf 3375445) (lf 1153052358839484472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208417415) (lf 900805692213452828) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 139651399532616) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 792723704772952100) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 972878684111699982) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 918841538044854318) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 7379517380278345973806) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1062957274601717828) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972861642219094152) (lf 95667712540696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558540946620442) (lf 1144019866925006912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 6124985639985762959368) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 9076861025044543668262) (lf 3211559) (lf 3211559))) (node (node (lf 11208532105) (lf 864776895999770652) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231119024) (lf 882790748511567884) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 1153051256106614792) (lf 15638257863) (lf 15638257863)) (node (lf 3490145) (lf 1153052359644790852) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 140753059381352) (lf 1335435)) (node (lf 1044931881714614408) (lf 139649520484396) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026932878448541828) (lf 792718756098211854) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 9002803818478277361676) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 17046683760) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1071947981182058534) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554908754100) (lf 9003074035555431710734) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 702645114753925252) (lf 1135014320695902262) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107859607) (lf 900818887158333492) (lf 101717107859607) (lf 101717107859607)) (node (lf 761939) (lf 129756868862060) (lf 761939) (lf 761939)) (node (lf 9445881521099197104318) (lf 7305703376888051138596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237593) (lf 8264925054926368129048) (lf 237593) (lf 237593)) (node (lf 4362575901) (lf 1144031961552912470) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 972867688592605192) (lf 1876131) (lf 1876131)) (node (lf 3277113) (lf 1071975470382039088) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 1153052362329145452) (lf 10000343173)) (node (lf 59926403964965) (lf 12080283700) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259987013) (lf 792718756500865044) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 8781713105571002810380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918820095354028164) (lf 15033172035) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1466419) (lf 7084369473998944649260) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 1062946279485440048) (lf 1843401) (lf 1843401)) (node (lf 1144050111280365750) (lf 1153018271562596372) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 819738705199775878) (lf 963880284506996808) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772813337) (lf 9371846809433940754486) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971)) (node (lf 3416479) (lf 1044953871812460580) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 9298167903037351002136) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1130504670667014152) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 972878683709046792) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 972886383511781432) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 878307490654584856) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 12885590080) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 792718756635082774) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 6789149494732342476814) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288457225) (lf 864785690951942188) (lf 3288457225) (lf 3288457225)) (node (lf 93091568025198314593337380) (lf 94565516869676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 1098979474550980664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072827) (lf 9076861015148939018260) (lf 2072827) (lf 2072827))) (node (node (lf 3825410057) (lf 139648916504660) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 9298077853035035983936) (lf 12416622745) (lf 12416622745)) (node (lf 6241755165) (lf 6051171642093026263048) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 8781532975879558823974) (lf 3375389) (lf 3375389))) (node (node (lf 10847144907794593103878) (lf 139648446742556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 1130538755527983112) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1153030365385375752) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1153030369411907652) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 85767544659996) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 13691125836) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 1130512369127571492) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 972885281181564942) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 864790095440904244) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 7379562416274619760686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 1130538759554515012) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345000124) (lf 972885281718435862) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850651272) (lf 109961363914776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548443) (lf 963882476215369804) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 972858892499451912) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 972878686393401392) (lf 3326247) (lf 3326247))) (node (node (lf 15637815463) (lf 9298077833243826683932) (lf 15637815463) (lf 15637815463)) (node (lf 614467) (lf 138003205947404) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1153055654153191432) (lf 16040911015) (lf 16040911015)) (node (lf 3342691) (lf 1062968272603676742) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 1153049061244076102) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 95669054717996) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 1071941932861472780) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 9002677717688710758412) (lf 1908841) (lf 1908841))) (node (node (lf 13490004103) (lf 13087637548) (lf 13490004103) (lf 13490004103)) (node (lf 105015240155303) (lf 917588) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153036) (lf 1130538757407031332) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852679221) (lf 9002902898769591320590) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840616371656237074) (lf 1008905279020490804) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 9371954891426951331886) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 1098997066401480726) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 10201464856) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 1008918474234003532) (lf 2056383) (lf 2056383)) (node (lf 17248821471) (lf 6789077433839769534472) (lf 17248821471) (lf 17248821471)) (node (lf 3506477) (lf 1153022671488221232) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1108016364713328750) (lf 1089541)) (node (lf 3154485291) (lf 112161863598126) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 138003205963790) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930637) (lf 972878683977482252) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167751181) (lf 13423370312) (lf 5167751181) (lf 5167751181)) (node (lf 7583703087) (lf 7527055302971760164908) (lf 7583703087) (lf 7583703087)) (node (lf 1827015) (lf 828759092217905179) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 6493929535256949604372) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 135801968418967) (lf 1008905279020630068) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 17181638811) (lf 778267) (lf 778267)) (node (lf 141304224555201) (lf 9076590807967389319204) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532505) (lf 7379517368183718068248) (lf 532505) (lf 532505)) (node (lf 4094009373) (lf 698134917183275016) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 7305658325498614562824) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9076843016143592292400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1153056760509939822) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 139650057355316) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1477220814650114056) (lf 138003206012948) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9298226494919463764140) (lf 1153056753933271052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1107982273275625499) (lf 16309215443) (lf 16309215443)) (node (lf 7986913385) (lf 1153022669609173012) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870385950048390) (lf 1144024269602144328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639449) (lf 9371909859828724056118) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 1130538762373087342) (lf 1663131) (lf 1663131)) (node (lf 3383707) (lf 9076861023945032040484) (lf 3383707) (lf 3383707))) (node (node (lf 10773348927598900822020) (lf 95667980976156) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523358271) (lf 118757658787848) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 972885280778911752) (lf 15906709733) (lf 15906709733)) (node (lf 3424585) (lf 1098997068683182136) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9597689991) (lf 1135014318682636312) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 1130531059885998102) (lf 15638143177) (lf 15638143177)) (node (lf 62129856913457) (lf 1153012773601722382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 401417) (lf 1008900880973979692) (lf 401417) (lf 401417)) (node (lf 99517816152213) (lf 9371954890327439704108) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 140754334187576) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675347548) (lf 7305658333195195957270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119307280507017) (lf 138549404860528) (lf 119307280507017) (lf 119307280507017)) (node (lf 499755) (lf 1144019866924777536) (lf 499755) (lf 499755)) (node (lf 16980353229) (lf 8707502788712033533960) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1153030367398641702) (lf 3178789) (lf 3178789))) (node (node (lf 15503581351) (lf 9371720694350722990108) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728441) (lf 698140415009931276) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 1108004264716713992) (lf 7449927751) (lf 7449927751)) (node (lf 3359067) (lf 1108004268743245892) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1153052359779008582) (lf 1335429)) (node (lf 15637717129) (lf 109962706092076) (lf 15637717129) (lf 15637717129)) (node (lf 97926681079912863791333380) (lf 140754333827084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 6789140486433576091660) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803497552822404) (lf 12080930868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 14362214486) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130504672680280102) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852564533) (lf 1062968268845580302) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516071190675) (lf 1144013272338382900) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 7379562419573154644020) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622395033) (lf 1130534361642156102) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953199) (lf 9076861016248450646038) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103914386137229) (lf 7527046284777389129752) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 9372081008709192351820) (lf 1400987) (lf 1400987)) (node (lf 17248821465) (lf 8707538817509052563464) (lf 17248821465) (lf 17248821465)) (node (lf 3244337) (lf 1153029268558086192) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 140753998905462) (lf 4630585349)) (node (lf 15772000427) (lf 11677859886) (lf 15772000427) (lf 15772000427)) (node (lf 127008023060679) (lf 1071941932995690510) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016382146554406048989228) (lf 972885281047347212) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093899) (lf 1335380) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583834161) (lf 7379508371979579588652) (lf 7583834161) (lf 7583834161)) (node (lf 1826959) (lf 1130511270421233712) (lf 1826959) (lf 1826959)) (node (lf 140204310421687) (lf 8707538824106122330132) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546404981246148614) (lf 105560633008192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1144013269855240244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1130534363923857512) (lf 1810643) (lf 1810643)) (node (lf 141304291655872) (lf 9076626836764408348708) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1297089473536032792) (lf 864774696976515096) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 972874285662470152) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 1153051258790969392) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 117659958689846) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270279) (lf 1071941933398343700) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291503) (lf 7231799294908138962958) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222795) (lf 17046683715) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1130512370469748792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716105818216) (lf 1153030366190682132) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 31337759301653) (lf 112161125695564) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639157) (lf 7896107289032050409536) (lf 12416639157) (lf 12416639157)) (node (lf 6510321741) (lf 140754334679156) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 972874287675736102) (lf 3326217) (lf 3326217))) (node (node (lf 12148056197) (lf 109961632350236) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 1062934733338279944) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 9076680864566774104072) (lf 16443613413) (lf 16443613413)) (node (lf 3440973) (lf 9076861034940148318264) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 123158724870216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262138234951729288) (lf 140747891458070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1657386792662138928) (lf 9076590795872761413646) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161191059) (lf 1135001672419401772) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 810743596075876398) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 138003206406212) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852565098911132447113276) (lf 972874286601994262) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119309428007061) (lf 6346382606463792283672) (lf 119309428007061) (lf 119309428007061)) (node (lf 516123) (lf 9298167925027583557696) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 1152999579059339272) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 1098997067475222566) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 7896026204447548293148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595545776) (lf 792718755963994124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 1153049057083326472) (lf 6912794663) (lf 6912794663)) (node (lf 3408225) (lf 9003074065242245660740) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1071984269159415912) (lf 1335431)) (node (lf 15637880969) (lf 123156845821996) (lf 15637880969) (lf 15637880969)) (node (lf 918844288368394372) (lf 738675560569667598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449976939) (lf 6789194529629104635916) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 12214362166) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 138553498501216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906611405) (lf 138003206160422) (lf 15906611405) (lf 15906611405)) (node (lf 139104664461493) (lf 8707908115977032499214) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190661) (lf 100066497560630) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 8265006135112823734324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 140754334302278) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099734106334) (lf 972868789983297572) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282651873428) (lf 9297933715856727310360) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 139646433362004) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 6493992579054663139336) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 1153030368069730352) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 1153056760107286632) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 105565196386356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503777927) (lf 698140415546802196) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590605) (lf 1062968268711362572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 810742498443296812) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770662473870) (lf 138003206242352) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310192311) (lf 972874286467776532) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879239) (lf 918844280247222339) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653868811560468630) (lf 9298023804341949300790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1071986464089030764) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 972886382169604132) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1134990677303263256) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 792718755695558664) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 9076590792574226530312) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 1153055656837546032) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125705) (lf 140754333892628) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 6493992582353198022670) (lf 16040943791) (lf 16040943791))) (node (node (lf 122893) (lf 810742501865848876) (lf 122893) (lf 122893)) (node (lf 64325255864357) (lf 9298077842039919706156) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 1062950677531951160) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206715971502136) (lf 9003056024455457079316) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1677893641) (lf 123151745450051) (lf 1677893641) (lf 1677893641)) (node (lf 12416639129) (lf 918839882737614912) (lf 12416639129) (lf 12416639129)) (node (lf 8389369941) (lf 1152998479547695112) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 1153022670817132582) (lf 3277077) (lf 3277077))) (node (node (lf 30239724199943) (lf 123155772080156) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 1098963530357309448) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 8781541966586139164680) (lf 16443547813) (lf 16443547813)) (node (lf 3391829) (lf 1153055657374416952) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 13690896460) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 1130500274499485732) (lf 1925323) (lf 1925323)) (node (lf 16577896691) (lf 8781478919489890746382) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 95668451049518) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7896026214343152943150) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653501) (lf 972878684648570902) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 972878684850667668) (lf 98966247473176) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 1135017065582329928) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 6789068426640514777096) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 1153051258119880742) (lf 3227943) (lf 3227943))) (node (node (lf 15637733541) (lf 918820091528314908) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620096901296) (lf 891797947766325260) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257831) (lf 9003083039456151584776) (lf 15638257831) (lf 15638257831)) (node (lf 3514795) (lf 1153055658179723332) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3506545) (lf 1071986468182671468) (lf 1597579)) (node (lf 1044936279761125512) (lf 98967723868206) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 1130504671069667342) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9076590794773249785868) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 139654889193596) (lf 3288719405) (lf 3288719405)) (node (lf 8707854107422429315212) (lf 1130534359494672422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706416615604) (lf 9076861011850404134926) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733705035423890) (lf 1144021519950659638) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802102669479) (lf 9298059832039456702516) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 138004548747372) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 972874287541518372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509797401) (lf 6715425574329711493144) (lf 6509797401) (lf 6509797401)) (node (lf 8389140541) (lf 1135030259722092640) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 8781388844198808289288) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 1098997068146311216) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 9076897092324469669996) (lf 11074084997)) (node (lf 26941055082509) (lf 117659824472116) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598604) (lf 9003074034455920082956) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 7527091331768779194412) (lf 3691421747) (lf 3691421747)) (node (lf 15101173961) (lf 1130533260654116912) (lf 15101173961) (lf 15101173961)) (node (lf 1144050111280234678) (lf 972878684514353172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963853893275631750) (lf 109964249923656) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655861) (lf 9298077847537477845046) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1108015261108060268) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 1062968270321975332) (lf 3449251) (lf 3449251))) (node (node (lf 29140078338053) (lf 1134990677303492632) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 882790748243132424) (lf 16980091037) (lf 16980091037)) (node (lf 7315693605) (lf 8707691939896383438856) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 1153030368606601272) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 900803493190197272) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 117660629778496) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1130500273559961622) (lf 13490495625) (lf 13490495625)) (node (lf 17114718383) (lf 7231871352502177021966) (lf 17114718383) (lf 17114718383))) (node (node (lf 401423) (lf 900827139401121836) (lf 401423) (lf 401423)) (node (lf 93091568025198314593337364) (lf 1135001672419541036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1130537659237564472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089211) (lf 1153055654958497812) (lf 2089211) (lf 2089211))) (node (node (lf 84122774184073) (lf 1135024766928781398) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 9371864829330008408128) (lf 12953526425) (lf 12953526425)) (node (lf 8389369885) (lf 6124958618387998687240) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 1153029267886997542) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912192639614982) (lf 6420241642551826022428) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543153) (lf 140747891343368) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 1044953869933412360) (lf 7449944167) (lf 7449944167)) (node (lf 3539285) (lf 1044953873959944260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899151881) (lf 1134996726765027356) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943850287122169894) (lf 138552156323916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 138003206144036) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 9002893891570336563214) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 918833285130903604) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8265006131814288850990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 140750642962500) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513899808129212) (lf 1153029266813255702) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 237595) (lf 112160387203096) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 1008918473160163404) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 8707529810309797806088) (lf 2089183) (lf 2089183)) (node (lf 3375405) (lf 8707691961886615994416) (lf 3375405) (lf 3375405))) (node (node (lf 12416508041) (lf 9371864809538799108124) (lf 12416508041) (lf 12416508041)) (node (lf 680003) (lf 1044920335097200652) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1153056753664835592) (lf 16577781959) (lf 16577781959)) (node (lf 3178857) (lf 1071975471858434118) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p35138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16b42d091ab89de10e28d4c00d001204f28d3c009027d46962f1806103bd468e0d980e9029e0c1c0ef880f825e1d6e3bc8303901e1d6a17fc30306f20bfa868c57b085a13f2350c3d921a11a7622e85cb0c2505160a28b1b07522ab20a2c39f07320e6c55c4141828a00540a046498d42166434e46458c92165c32251a18db2156c05391150c5a09348cfc83f0f0b20743c2519d8d1a1a445b2519b8bb2074a8ccc6190cc1465e04980baa32b19dc34d51938baa1a6a8c7d18f130d464642b81a71135463e0d38a62a31b0f541965187a30e39d28c5c0eb027d46262ca85970cc1461e74686cd1d2546164ba81a9145941a614086db20d1460e71c86cd1c691cd639a87fe838b06c40188245038946060758120a2ff024c069517d8af615228bdc093017d45e636f86dd0e591b0e33b869e8d7f1afc2d086c2a2ef261c0d48a9483df06dc30081eea2eb27640ce898689130f44244516fa22245ba428c37b07061ec615c83f28f4b21441ba87b10f491e6e415879a93571aa435289aaa2e717e438786bca2e310042ea841ca2df26148b6c19d13ad45ae8b4916b035a25ea8b5c98522d306a40d38a60a2cf1af435d832b09fd459619084fe8333060c0cc51638e2a45861e88660a2bf457c0d381a112d9457e4bd819d1399457604980bca2b7061c0c180bca217442c7cc5159837208b401251578612077a3ddc3d107d91cd639a87bb084d455600b85b0a2a717bc213c3fb084d10562008414a2a340ac3668fc8a29f0fec0328428a29b015c0328dd8a2970b041ca51498d923f028a3c1b70bfa16c28a2c0f309ca132a3c7c8230f1d450e30681dd20da1ffa3c6c8330f19211642288470fa945061158290a27f133c89ec83d0fb320ac3ec50618db2418289dc40108c6010420d51398b621b8433e8548a26f012c20d513586860d245985133878a0f82898c60b1f4d20a641e86d30e7f1cfc414512f8aa21b9a207c3f9081d10961fd8424a25b1d9c895c8330f7544a60d881c48dd31b64374512780d2023a754c15702a2057475446e78db21b9a61bcc37175a052c5d54c3782ae054461b51258db20e9437451238be2184a890c6e10cf2152288fc2d50b7600d40e340998456026406940c581d60472060c0c10016031288ec6df0afa1adc38d511b8db61a943825115875218b437646ff8dbe0f4c2bc87250e3617e41d985630dfe1864092451f8af24452244c22b056a0a5a242c4850a3e122288cc54d0b05445e2ad862720c1445636f872522270f4c38e51118352068c4b643f78ace1bfa092c6dd0dfa1bfc33b85cf0b61047e08f800d02490fd61fb837707e91ce602584168e6f001c39c8736a21f025c24680bea21b416c3f650a1856a4282885cf7d0d963e82884c3d90e3d441e2e58414a20b16ec0e250ed880643b2881c4ed087143be19590eea2030b241ca50ff8d963dc287ec2c1065d43ee0258120a1f308e415d50f781d6050a87ace951d1a1b2c73a471f8dbe1c7a3cec80f0f3943ce20081b5009a00923aac8350ea9202e419880a98631284253c4a709ea1522617cc31185e1522878c5d9009a10623dbc7eb0f6d1da641a8768a1df19dc36050ed89de113c21c50eb81da0e523b8c4ed0d811cee39d8770813b061c04e4283850e0a0c1ca50e983960092873c4ab09520a5a872c5330729438e36f81ef0bfa180438f50e1836e07ba86fc0f102794376075813c8ec715943b150db895632c286cc5a70d35435e1158296a1a70d7c86950d586be0ebc869c2b907d942fe0c190bea1a31b7c2bf865f0e39433e0db860303dd43361d883f28ea3208c3a850cb87660fca85ec18321791d5e4078756900f208c40350c98ac615944fe47978cee1a623a2c7450f2d431e36e86fe8f6b20d43da47e1908e1f823c0c83b0f01431682e87eea1871f8442388368fcb1fdc3f250c18e7e1f8a85ac183216942fe2b490bd8762066285dc2b707dd42e63db87eb0edd42de2b3849ea09f15a482750b58ad642d238cc6df0e3142d61df8198a1671a341d286eaa1631864320509f856e427a852d0a50cd942be1158292a15b17cc309463b845618ec0e6826aa157172434d85a10c2542a62ca86bca14f1d0c42048398bf21af239ec8390c521cf440b8670a14b21144238814903720fc33687418e82206a841c3a72105428e82d8836a1430ebc1f6509f86be0fb282ac35b20a942761c4829aa13702d40cc5099837206ec1ca5097845609ba84ac4750a91424e36e83bd0c7a1c02839c6d920e542460ba82e502f51d1e3a3879906251d7e41d875ea0fb41f41f0508f83920ed4134508d8f561e4e41d8792a11710142038548a1130afc16f5087898a134a26fc4c509bd417e82f8670a10b18a412650838abe18a43765081858208ac1da8394a0ff1b641a2868d07c21ba483ed05d0f5541ee4e7897d147241e61db8115032d41de0cc8195076e048283ac35702f541ce2af86eaa0e3175420d506f8ece41b64198772a0d721441f087af8e8a1eba3fcc7350ff2164a834c70b109a1e2e40e878aa0cf0f641e8872aa0cb0a0440a8789908e1e22831c0eb0049418633686ed20bf205c82ec83b1071416e4238844a0b30de4197505786b241561d683eca0a70ed4135505186da0932827c18301721d8e1dd81988e871d0c3b141978306065a826c08d02f9412e311838f0a91) (ReplayFast.packedGroup 6 0x49d60fd8f75040e3d1c1088fcf24e6410c01d8067011e12ac8059275087a408c7f8858f092a130293ad25524921d9c787911f02be3b72939c4692045492e2f7806504ee47ba771d24b1dc543be30090eea4e30d541f6526f872a49b612c861d8c3a49821bac78506e949ae16082f8a4d308cc2d85167a2ce3c62933c2790ca149962cf863ea4c7187c930c095046d497e1e983f2a4bb15a4926525b87ae0e5292cc5630df1495e03091eaa4ab44ac8a95253860a1b02928c5c10821471e0ef91c70851493e02085cb083149361d88196a497136c7a25249860e473a923c5f3242549162b48194a48701b48a152418b96480a23ac475013948fe91d85b9006e20043da8410a44b0174912523d8bc6077291dc5b90c1948e68e391daa41b017c8d051efa2da454a8e9c5d1083146ee0b38514a36315940ca51a1a2a617bc13a916d8f821df40ee51678d963c9a8a4c6030871450e2fa8438a11f173c8475137880244da88dc60122cd04ae2f1812aa22f1b6488b5077830641da88ac5e3228544162da91eea1ff179c8e9480f80ca203a871c3a9234142ce87f8f54a13706dc871504b8dc6412a842c3a92109420e20092388eb705bc3ad431b8cca0c6a423c05723ad20ee20091ba906701948d8482b80ca483240ec6c722911ff60d891048fef06a48b647f58db2445237fc6ff0a3d1fae2b9911a8fcf15a484d46ef8db21bba0e1c1b1038507060d881c0838f06c40e3418d82fe0632209c3f9082507860d981e083b306cc0ec442987f610a20eec1b303b9076e0d981da8e0f1b6c383470d8db61c32384c6db0e111c1636d87048c770acc31d47dd8db2420a3e9c6d921651bae36c86ea88570fec21546ed8db21bb2385c6db0e151f463fb87f48f9b1fdc3ee47cb8fee1f4a3d3c7f70f951d3e3d3874e8f7f1fac3df47c9903a1f423e3c81d0f911e8e41587c68f2b20ac3ca473390761cca3d0c83b0f9914ae423852a8f33211c3cc40079066001a2c9c7fd0b2514ae3f3852a86eb1e8c1ba47338f420dd2003c733000d46f637885cf2379472e0b791caa35b01dc8d651db80ca476a19ac4030669466e0da919a838b16fc0e25145880e45128a9c06522a50fde36e83f68e73100439c50a187a24282889c6df2225441e2009106a1db01dc876476383061d8a864c561219103de0c280f68d071b843414237837208da38bc6df0e2d1c6e36f871a8e3b1b7c38e41938306064a0cac1830329066e0c1819a83a706d40e944178802105a20ec4010839188e37186228dfb1b7437e46fb8dba1bea37cc6dd0df110e62018438859b06ec16644cb880e132a380c6dd0e0141ce1d590728833100420c521f8afe487a90dc5ff243544761eb911ca19f01e486750f1880243c2849c567212548e624a841884e30e241c1832e84db09b41bd8270a46f03e40bb5235803602ea919c457080613b419a51f18ba247c2840c3d521011df63d3877ca4631c3c35f522f83160412914c5f92451450e0d982770cce450a39ac5e10e69470e8e1860ca45b1fbc3ebc83b0fad48ae07785488deb1bd432451fb836609f40ee441187f210420efc1b303bd47ae0d985e323f5474e0d991eb04fa474a914c70f0d75489e0678024a38306cc8e047e982d214523f1c4dd0a561f8c41587e8a44b178c8eb52238b72177c333860ca443055c040521f8cbe442290ec16f0a2947be334860c89f313e48f751ab80ee46aa90dc40300ee13ec21c51a380c2468a90cc4710a910c6e12185bd08fe0c6a90bc059029a03a440751f782d247da407c30f09b6203c8ed52158ca2204e3be87a7102547662e591d888371004023841a8f3f211c3cf8374a3af06cc8eb52138cee1aea908c5c7237d483e16c84cd0211483618391daa41705b4904c03d011d473e03291cf23b5481e0a989a6a39f473c3be5205875e09a2901c4010835480629f853909f91e362bd80ef09fd1dce3c68772a3ff0dec14851fd879e0cb41bc83ec8eb320cc3ac51fb860e077a8fcc53f09f947c6200804723e147de278832102810bae17582e5072947468e88080a2af06cc8ab431b8c2e18ba18cc319063609828fac4d90d7d04be074812ea35717d42018455235547ce2d185a5004946c61fd830f2362476c8e3d1c70f7d47c624e8418a3df13cc2a45103880617cc22a9102a3db179c32851eb8bce109a8f4c13902f520d602c8426865319ec1ca4325864a0ca41ca47fb906a1fec2c951e785e21a7a8f2c1b300ae455e2f69156a37f186432150f782c243da847d1bf0de208ac8478648a3b310048ec51e38a0a18fa8f0c18f0245477e0d985ed061e077a8eec3df0695476602591d8a3b706cc2f781dea3b3118420d51d784ea07728eac4d90d81474e3df91c703b947463a791cf8f4e1f048a9507180120064838426184c2094c1ca51cd8f6a1ef28e5c009002a1d6e1788120825706cc0a9830702561d6c0ef51c98d7e1b042fc851ea38f1fac3bd51c58b4e1982275c4eb09ca15228e1d12b0ffd470613b81dca37f1bc48dec6410a0b169c34c45038a0614dc28251bb8cee17542d8513b8baa44ea8dcc40120e146de02a812f000202028dac151010146ce1878822a36317ac26d8428a35f02043a6c7eb0e990cd62ff806d08710cce19983810669469601d917a825b016c096511f8362447a411c1b323491d4e4118752a35b)) (q (ReplayFast.packedGroup 6 0xafc3cf52b18742155405492af82060632956c73f10791f963f2884ea5571f2c42052a98d164082951c04b23a54a762d3863ea537078c14852938aca42f2947c56503313b9e1e7835507e1362e7738d8b00ca018c6c24d8b9dce369c0308d8a9dcf015402b80591dcd4a362e292a6a487057c8c5445988b2490a7f7c5c90b963fba93fc0eb02c6010c090527d8086048c0c181910a91418e0379062a4f317bc0ee492781da0b3230fc61f0729028649384b1014149462669250a38f136418291c6a47b176422d841aa4431e4416f51e18b4e1a7a8dac4950e71420e2e59136a087119c309503b8876184a818c67b0599408e02191e09fe3011c20b444d889a480a74fc5d9009a107230fc61f046d249e4938e9e9f9f00bc0404fad8b4e165c34f4f758b76177c3339297254d3d1e22d92029c8313bc22691489be7015401491b48e9f17640269202814302848418e4089cf1284096c4e709c21522050c12d206202846f9874f0876110c7f88f0f808e49f2084c109038d3b7614480d28e9f249c74f874f24f1249e05080db1be5112e225841a8e9f02846f98059207604b481885df0e9e009c023804500863fc47a38edd0b72249c8e1492b829a0202493c0a11be60164493874d2441249e09690312076410c3338fad0b721dec3b792a50ffa3f3c11c83eb057607e4139923d1ee91d3e0508df324fe40ec0508df300b204b481885df084e024c0508df300b21f043a7928d0102039c0ae815102ae069c0d48fad1f9e3c3c76e902300de03ac821858f07d6249c4958024a51b02846f9802d005e3d1c7f885d9092a1072096c0a11be604b40738faca517172c22e841aa373012c8dc51c18bd24702939c2d724e54a262e48612825b02846f9812d01c2390293ac5c5081d49ce2e181c688e711cc311500b85820cc2084d275021104b61098fcf24e640ec0fe8f750bd202846f9805704123d1c016928903ba09f474f84ab201604b48e85289814237cc016877b0e9a02040969289201504b60508df3025a10fc0238ff0a51302846f984ab24ff036c74f5273814205746f95083814203846f9412d814237cc21d843f21050286811928b0142402c036803b025a3f3c0b88457011d02860968fcf0142178494940a1825a3f3c949928b0076408c23480a1087a49fa050d02301423eb4939806b1eea019c74f922508d21dec3df8051025a3f3c0b8842909b24a2428b5273a51600ec811812d1f9e05c4939528b825a3f3c0ff8f7501423eb49458f0f00c2085c81885e304163d1c7208031047e1ff43b3906d23ae3a7c0ee827725194a2e720812d1f9e02847d6820b042e07fc7a390311eea16ec2f192a70ece41b49128e9f204611a49519278a50f059c893503f879e415a096c0a11f5a04b403380df1d3d04b68119289025a3a7c05080df1f5904b60508fad207e3dd4811812d08da4a1c25584b12416402c81d8edd00ca09dc0ee87790ef61e743df842b09b2145c0a481671e1e0f7c183834b05aa083c7a3503f840604b681190310d9a40fc821913b1fe211a42c7812d201610f49478063255104b69458f7500d640c482190230b1e11a43019149095643b426c8e9f1e1e14640a4816d03ea3b747a380e9223e04b43ac8766a387470c213528fa5163dd403590312086408c2c784690d9a40fc89d8ff1253a02847d6928724163b7401b928f0c1a20043b492a525354a3e94784c12016473623d8427239a103a954cf0f02ce1462945d03120461b3481f913b1fe202847d6928b00a201b4033900b1d3e10f48d0528ba062408c366903f22763fc494e80a11f5a4a2c72092a9201610f40329115207612c48d08e9ea55302847d684ab01b23a7a945d02308d2482c76e90430b1e4a1c01d808f02ce3c3c8d184d90a214a1e94590310bbe1784943528ba51617bc2f49287a50e402a953c031047e44a2952c03705aa071a951c06500d2408c0b380a11f5a023c013803f00763d1c720823f22521d9c836912b23b60c140a092a189b210aa94fc061060e077a94ed0230b7216dc7f8913b207d4a6e0fa8f46a53304cc07b52978ed2200430652958f721cec0e35293842e40c2948c0650bde4702947c667250d420e7f885cb21054a36258903aa517080c7ba52778b8a44a485c8410a40f0ebc1f6838304dd02860509276a3d7010420b40a1a04611a41088fcf01423a7c02e92071dba085410390311e8e447c3b3906d23d63c3c0b390430b1e1462943c4a92075481e8119207201601b422b920aa40f408c0b6803d03f63dd4943920b042201a410a82071f9e0ccc78790311e8e20ac2dd87750ed2481c21e8ff1237240fc20b82d7092a071c0188e40a40f0c1c9035287a046118c7f8846d2062028474f805f0bc210ec21387bd0f821df43b485b90422081c7e791db1e8e0cfc01c81c6a4f71da40e340a1842a40c49438ff124f64a1c7f882071e8e085481882111f9e07ec7ba80a1007a3b7488f876724aa49e2943c2111f9e08548189287204549d63ab876c8143028410a903081434a2c1fc92750b723904019902302da05c40b38edd1f9e3c3c07481fb1eea06cc03091eb0eea1ed439b80a1081d4a2e0339273a4e6023a944c58f20854a1e89d86cd207d4a1608a83b7250715a40cb5281822a0edc24c8196a4ff3fc493ec495082d49ee21e92798956402a93bc1fb1ee9) (q (ReplayFast.packedGroup 6 0x29bc0cf89cea6a7001c507935905c229641d99353258e29ba9acc09f01524d5e85a89cea58f1a143c9878105c229640038a0f26920ce41af897d033e273c0cb80f905e24b1c51c53538f021d7c1d9872726a64d5c4e780a90aba06349a4835f12fa03fc535534987ea0fc414e83d1269209329abc3b326a61a143eb87a1216a065c04f80f914d6155496dc4d30aaa14a424352c7a58e0b7c14e82bf07e60f3c52542e1800e4b6c0d08149035a273c537856520f60d1417053518c5a156c377479b877e431a304c55b0fe90b8650782a90f360e6c30482e126a212ec53442e18f36027c12290b5236229cc07c82e114d61e5441e92c88c134d5c04f90b50c114d5e2b2934f01f2065c1df860994e6182489253518aca4d4453983bf032e03e4535935326ab1a449a753538c5629c29a7c39b269d4d462ad87d30c5a18229a7d2c70f560f841b6836b049a0b7c3ca8782a58f1e043c992c6a69b0e6c155908506da41fa9a5c36b05bd4d261138a24a6331a2c36953158c923f5a963c24d06e20b7a3cdc69114d518261cd883d107e210c3ca87850f5e0f841b6836b049a027c94791b1076e03e451c868d05bd001e00392db000e052430481a1035a273c53783bb209e15945348a6b032e41ec2aa80f90f3629cc3498339258e4c4a3cdc39906721e6c53882af07c21eac348879305be4b1e15f8357149549c63ec84d28c13182453983bd000e29c40a488a71146068415781ad139e29bc2b2932314d641ec0cb8399068a1a4407c879b07c21ea43d5905b0f121e4c16f8371057a0afc525931d026a29d44508a250c9a09fc38381d50d460cca450c1ed23191e6e45388a3078e0f0c53a931d149518260a48007114e228c372839f034206b44e78a6f0776413c2b2932314d229ac83d81970ab61a2c16783450fa603e4324884326261ebc1b583e101ce020c6e04319878e08a62b99318800f0c644e7800703af068c53740fb879e49c2003d31514ea0c644e78a59075e4b1c53987270ac629c437e8685000e292c773819d12f9001e95f8a250c9a4b5436d88a5114208e435387071092212c3cd873f000e28e41ac92f6800f1e4c0bf83a3057e0cfc39982dd05be0c443688229006a03ec0eb8609000e1d9c894534786b228e29a0c68d26414b1e98a8a750632273c52c819d12fa4d0453883af06be42841f68a2525aa0f3c3268a4b0d4e1c1c424905d258e29aa9a0c2b914b14c5652c83af26824c54537534186324ce60d189ce8633296499c897d063215940d48a6ea5b34ba44274319a67225f40d48a6f06324d0453a92bf144a29c432683af054e413c96a8199013e065c96c8a73260a431c37e83f51f6618cc31c82f10cc2168434f52d994e229a42ad92d925bb4b84336852525ba205a9a0c31914ea0ebc0cc809f209e29a43938a7325b2156c9a086e70d1629aa9a0c55b075e20dc41f905b0f92121c29292b714960f3c15c933d86a60fb299cd04f14d20ebc45388a314d6155499c934114724cf45399307216a15ac53a80b3015a065c07c810d004a4d1c53785710d22160c3f787d709a613149878a6ca68f1c9c976533d86be413c5348a6b0aaa228c4539339268228e434983a50dd621043e883af267a03e415c83ed079e292c9a2c2bf067e4c4a9a1c64d222d4cf68278a6914d615541d781970aca29bc15c933ca6830ebc1ad811502fa064c0bb803b015a01a401281c905860be299cd04f14d229ac2aa83af26720ae40a48189059e41ec2b28a6f06b60fb481f933d07a6292c3f68a7520b64cfe2b892b6a67329ac51c933f14e61a4c99c533fa09e0ebc2b5819702de0ae41fa872709814ce651c904f14d229ac2aa83af074a1bac99c80f9032e1594260533d87da0f4c99dca750ae2160a99cc555107a1f6426984c514da142c537883d10821f643e884d30a46160a99bd2eb0dd54cd626286a509a62114384531d8ac60ef42bc872107ae431c38d871d0c664c7291bc127246d4cce0e482f8a66317dc309532f8c9a1c2a996c5d124054cae83e86eaa6530afc3499312a55b155c36992ad0dd54c9e9558480a647159499153258af21c842c853238ec6065c02180ad021a0092990c2bf26270e94989531f8aca065a98ec5f902491f363e6882ea6371ebc41853198d4a1c2298bc8370fa54c5615c92ca86330ebc96581832526159418c8196a6270b7c3ca9311907a1baa987c137261b0d7c041817aa1a70f4c869530ba0be1b9a984c35f07e14c1e1e983af0e460fcc982d0b50ad6098c863530383924c04378826aa603072417d52bf875e0ad495f52ff8d221b4a97ec1c904d54bee1af92f6a5f315d42858590a5ef0ae41fa4b778d222dda97ac35f21414bce0388024a5e3193497052ef8a1610d409b8502a53b166494e52ed8aee164258ec68b0d1a2c7218cc3af0dbe0f4c2bc872504c21c6c1f8867f01da0b9418c82cca5d72104974c7d10b054b9e96292b6a5cb155c3e952e385e21922970d0a50e154b7e5ec815118d54b763d08486a5b7069c4be52d994e2189c53452d78f1609fa96ac3cd14494b4e890869ea5a3212482e87d2a59f0fb4966c38304d54b2e1e9872507e54b262ab868b0dd54b1e3459072940b18b450252c58da64b0e39f884aa583102c7f352bf87a20fca95ec3d1052d4aee2b2924ca5731aac38452b787964ad63538708a567) (ReplayFast.packedGroup 6 0x10f494b87fc8bfb14d42a38401093e090447193b70bfa0df4475862711e21c04944846717f54ede200847f276e33c410193b981c62efa9dbc2410cd223aa46ac4030802060c46a824310df238c052886e91ab06140c18bf517ee2fa42de81f303ea07dc5f88ba717fe00bc22180590cd2178430688030e9a02040a4815b023a2f92469c185030e23544698024a76b09045f453b3830e06148798bf5004e00fc0248ba717ca110c30688030e9a4ecc0ad81f317e14ece04080dd00b22f8c9d8c4ab17ed4e8e0d693a2a75f078c1ab8220a75b42d4021937ea7570bdc9ca53a984620a5a9d3c6950d2e16c29d2c5a10b2a1a7a29cc5d52372480c05a819a849f14fc29c85008497093c1b3824aa747068c4e653a188e2127a9cfc1e906654e761df86fca737138c2a4479b8ad61e6a9bfc56b26fd4e662bf871aa6ab0d149aa5397822a0bfa86cc5cf21b21902974c54f25d14e562eb81d2a70315ac9c0539386ae07a410c53918af610d425b42998cbe0a5614c838305294d6e1db935a8feb153c97587f4a6c31adc9b0538f868a0d04585538d83c609c4149538b826e05ea9c4c5cd03a54e1e38492c325ff0d1497f53858d4a137a9c1c56520f14e0608a937f877e065a9bec3bf216a126c1fb537b813e121a9bcc29726ef07e414d537587a61c949b153578ac64d5a9b9c64b03aa0f441495371813e064a5bbc68d16ed4dbe96c92b6a6db089c14f90e281ef043426480f6a6d70ec484fc3d1213d449697592c890370ab4346881b22494da60f18332a6cf0ecc3938ee6a6cb0ecc8635363875a0d6c1f85271a4e220f29b0c13906614d7e1e9872307e14b6e3d087d725b54d7623c809ca6b704540c953598e4e1bf486391e18b9e478432153578e4e431a9a3c12d096d4b561ca82e501da04828e2c5a123894b1e2ad86eca1131b6c35382bf0f4a1c2283dc0ef20a319f42654a75a10a29c68cf86ec94970c7403a90dc941f0a8497849cf8cfe249a4bec3ad07e1228e36992c30e110b861e7933c83af027c451419f8afe444a003ca71000e283c0cf8a7305c229640eb9347067218a41d4868d0dd220f43ca835f06a625f45259089020229aa453c4870a4a160a451c0f90325075e0038a0f05c2296445381d726b20fb41e883d31145075e0eb8a7505c229644538007141e067c53983b1139e1f7441f8785106e1e2482d837b06ee0de431483a920f6292c963832f0d464b54149864b0e0e0ab40519050a5ab289496a93538c9a1c1a963c1d503c6289496a822705424d4a83dc1d714ea0b8452c88a7000e283c0cf8a730762273c3ee883d0e7e1e5441b8799075a28e41d482bf07961a3419f86a705ba1b4418881bd0c0e075410d41d785c2296445383f50762273c39281d6994f0dec1bb837903c60a4c387832e94d30ec41f848a7853a0b8452c82b7144a229c51c8a691147228c53a4a6985c229641e98007141e089c0cf8a730c520ea453483f10762273c3ee80a3107e1e149584a69833e29cc0038a0f21c629a41d482e114b21c94537855103461f4c4e7883f217e1e1404f824c914f001c5078a25044e067c53982e114b20b3c1d688a721c629a44518a750e4a29bc0d481a3139e15a483d48a3800e283c512819f14e618a41d4864d25aa228a453c007141e067c539862907520b8452c83f107820f4c53a864d11474bc428d9060833f0b8452c8007141e229c45183b3033e0e841d38a39139e15ac0cb907b022a0d645389359194e0adc51281a914de1bfc3938a75218e0fc49ad83cf14960d0c3538fd51fb2186495ac5f90cc1329e81f83f514961c9c28c83431ef9067e1708a59033e159c963872714de06a49ab82e114b24b1c3938a6f035225f43918a750ae229c41d98007141e0d7c9ac8ca7056e289496a864d0e16213c3e8911914d5329e36d83ed01f60f041e88a4b144a4ad415f833f044e21246538732a6b30a7415083ed07a228929a4c5d70ba61c02963c2e114b20ecc9a48a6f035225f49638a7507a64c22963c2e114b20ecc0cf934914de06a44be8ee71496159c9639357834641ea963c2e114b20ecc1e582bf258e4ce451252c7800e283c113934914de067c1708a5907660fdc53886250ace1bf436d85710c9a1c2c42492c70e66027c0bf9356a693067c1708a5907660fdc2b386fd0d0a189445388a30dfe4d645388007141e28941508a7526b6089c96a82e114b24d741f883cf14961a9c3838849109a1e043c5934901ae0a029aec2e114b20ce41a98a4b0d4e4b14383535994b20ecc99cc3d1056e0fca0cfc2e114d2067c4248827267229bc52c87270766158c37e86851146229c37f8a752676292c35383cb26b20fc41e88a250e0e4d6e3268a70a6b34cec52586a706721b4a99dc3cf06a60fc299cc19f0fde153c99c933aa6a7193413f533985c229641d9872307a60fc41af81a912f94ad62b892b4833f0b8452c819f0e4e4ce45378a6b03461a444e7856b035241ea99cc007141e4d643eb819f05c229643938a6f0a9e29c431587a1090e14a41d98a6b09a603e40d189cf0ad6065a958c227054209320cfc2e114b20ecc0cf8625218e158c2b5933914dd067e3c0875f000e283c9ac82e114b20ecc9a493530dfa158c2b58a6f139e29ac0cf92b112fa0d6c51c5353800e283c1708a5907661e049ac934906be25f49a985630ad6)))) (q (q (ReplayFast.packedGroup 6 0x174422d8be589261062568c30523b527860c2818723e5263e2cf864691b332d45f7838f070a23642f885f705263244478c0d71839236609788d58b8e410a43cd1db0eb31dec3df842a88bb06141c2838b027e051c0b4832e825f11740978bef0eb232b402088048eb304bc5f78cbd08ba1d641228c75007e20160708bb68eb314d42a38409093e04bc5f78cbd08fe11741be838f04de20140248759039e2ac23acc7591879201629a85470812127c0978bef197a11fc22e802706fa0e3c1378879009e236446a82f115a61c044028cc291b32edc63a847f0b7a0e3c1c2838b038a1dbc11182190f6e17dc207843f196232d4876910321ce0cc487048d591aa05bc65a48d58306047a43cc18313c600f40c58c3c825f11741be838f04de151c29a812f180a21e424f8cf511aa2f3c01f8c9d11b223c447ac4691a3923c668580d9185a0e3c0c18385192212c414988f113c2029456848f1887a080c69548d9825e301425593b691ab04bc0718c0490f3301402088f086370364610412f86fa0e3c137845d025e21e40728027174e010401f803d17ea32745f488d517fe0c6c2f8846b25110c6e5f28be917ea0df41c5831a91ab16f433487fd0ed220042548bf7087a1784306487981c604bc25880dd17c5204623f8443081d20163458ad68eb3060c4f1810315a50c6e6048301099a0b6c559412f825e117401387590636202412085bf22521d9c405880517a6010467c480584e60e3c1c286170cca19442f388050082439c6744805871e0e148738bc286370df41c7826f04e60e1414b85470a6a102424f881110f2185c33288d5174e0c6c40290e7101647b45e148d5807e03945f4487997a600fc64148118b7a009c0c1824122521d9c3b5876f1016201c3db8811180e2f4c23f803d13c621e420948118c2e1994328831b0bce4ec2404c809009a01045d84809977e00fc63d4759825e11740138809193a1d642df91290ece202c1c7838504e6038c60390e70c2e199432885e717ed20261c78385025e0a5c1398185030e43cc0718c071012439c30b866517ee179c02c8651084e1efc408480997ea10fc9d8475981c62fa2339c1850292056c0a68c7918b20c7409e412f825e23d40c380d90ce6034c5d4467381c604be47a837d071e09bc22e880911aa327429a853d0a8e150c825802717d22e9c2df91290ece41b40978beb0c9f015c8e0412f8c2e19945f485bf004e44a43b488010ece1d640d8800f00220df41c5812f17fe17dc10090e117e2193c5fa83f911b21fe433985b10b92302417d82d7156d23662f285e718162fdc8818bfa8c9f2fc45f481b1001e00441be838b0096172c5f282f90b620b5433988d915421fe42f2864f18161abc55d412f8bbe183421d844308822fd45fb8bfb009639048a490cf17ca2f9c26c830500aa053409748f586fa0e3c137845d1012235464e88f519222f8c13c8a0691eb14d42a3845d0082127c1be838f04de202446a8c9d030e23d40e2876b100e0c6c06c80d3184123d6020818718f611fc553827901a6305a46acc9d180e235402080e317a5235660385470a6a127c67c847f142121e60448c4f01fe263a438c4ab185d202622e837d071e09bc2a38185030614d40c390f30092127c4048cf9180e313c23f82430316278a404c5350a8e061c0c290f3093e11741be838f04de012401f8187030a43cc01381cf10e24ee4121818308fe16f418d8aa713c62ac440482770f6e103c209810318722eac0fb8443189121c63328617007e061c0c290f317ea2e9c2de887117d607dc5ff85df276521c613b85e900ae17f690a81dc88bb0df41c7826f0a8e06141c28535030e17f422e81b5037a43cc43c8025093e3064438824311aa301c5f582930cca09dc47c48718a6a151c24f838f03060e146028d37252e0a4c64d827711ea02a44384c1986fa0e3c137845d030e06140da91a088bb17f41be838f04de06141c2818708ba327460c8293036e46864438024983332744698c910a8e061429e8187183206dc0128403096d327664e93b51809327611f82431901306660c827904ea327260cc5470a7a14d42a18c1904ee30ba648c18701a511762fe837d071e09bc2a38185070a14d40c38cbd17de330463a845d048a127c2008025036e0a4c64588d304fa034c60e45fd86fa0e3c1378547030a14d40c385fd197a2fbc43c8c75048a117424f84011106009222ecc75048a06140c393bd08fe32b42008025036e167420c845f08ba087243ccbef197a0df41c7826f0a8e06140c18535030e06d48798025093e32b423f88e3014621e22fec37d071e09bc2a38185070a14d40c385fd277612c414893bf036a43cc012849f080632445f58be317ea2fdc02e91a1087a10fc5ff820f174d32461218c9111a54efe1c2837d071e09bc2fe84b105224eec2a381850a6a061c9e08243277e234c0128401093e32469de847f192209d461053c197d62f8c5f482750482234a9dfc38506fa0e3c13785fd09620a449dd824311a60a9c47453bd830a061c47088e300494eee60284b1276f0364616486f90de12a4685486f8bde01948eb84b1185917f62a381850a6a061c0db80250802127c2fe8c0510de320494bc1f511e3038c5e7486f830608fc43745fd8a6a151c200849f0806235412085bf11c64edc5fa8bf7007217f45ff86690bc2) (ReplayFast.packedGroup 6 0x317467a828901ae30b2144c1870956034c68582890bc210f464d806518f1317668e8c5d179e2ffc097821119ae21bc695913b0d9a34ea62ec86f1a56061c0c2840118ba00940db8c9b0bc62ffc0978057193a30b42558d0b088231e264ecbff01aa301263cc18718f131760c3886f1a5601045e78bff025e301462e8d0b0bc2110402c80d5185a31e606982730512109c8b68c9a98bb01045e78bff180a12ac06a8c2c8d1317543444bff90de34ac6268cf517fe00ec5e78c4f8886001a5ffc86f1a56313c68584a91a6e177c2018c4d19ea16e40c28183030e02ec60b8025095608e464d81b5185a320402e827d00722ffa62cd06f2251313e4378d2b189e001a626c0471899313e220843d179e33d401d8c4d892a456a612c38f06fa060c0c380bd01820114135486f90de30945e7486f989e4a2c67a8c59197a31746268c79190217144378c9b0402335c95287672256037461684ab0962342c69b80590bce320a437c38f189e31641be8c5d189a31e41358c81197a015c64e87b320da47044378d36993b4a2c67a802f03063274685843f24ea11ec0604c9d895603746164c83887e109a63cd28b19ea00bc0c28187036a01140fb820d004a326c66b840300ae056c63c4c5d98b24a2c67a802f071e06141be8183030e010c62e826b036a07dc0e480251936046c2018057029231e6685843f23a131760c18187017531669458cf5005e07f410482131936320466b805718b21d9c3b7906d0f6e455c69f8c5d056645fc06d8c2c98bb4a2c67a802f0306030423d9275087e34748818d0a98b317140c1818722524a9411c8c4d008602ea627cc05184a03845e74c29887e001a612c38f06fa060c0c3820f042a013c135803b0175305e0c28187036e01e40124bff982e44a25fbc04b02452fd62af83ab0dd92a9e23f8aa68c2b18548e74bef906a2f9c5e34be3906a2f2a071c04f01c62fbc07080d7176e019c60e40e381ce039406f8ba700ce2f8a027c37d03060e14071804f011a2fd410583ed22bd2fd6071804f011a060c8af804f097204bc1be838501c6415c29a804f011a0e3c13481830c8a4d648b7404f809e0394027800717ea32445fb4bf5825e038c22f838f070a2ffc14b829309562fd25ffc12f01c6117c1c78385096212a41488bf584062fd25fbc0df17c52fd65fa8bff087a2fda5f2cced1a3210f4681445f8ba2010422f8be497d70e3c1c2818701a62fa625a829291f310f400346158876171c891431b895630a2071c31b0c2a038a344c45b0829185647c838f17d20df430a82690d1206d40c28187080643a2550c9e10c2523e61be838f0c2a09a45f48385192207dc14948d386fa0e141f646898a8e14f425b4615825e1a2430a80e7009d1fe62e386430b3e184a344c5c70926190c2cf869c8c2b013c5f4812f0b8e2e9c46986450c8218540c381850b5616a401286890ff204bc8478bde8ff332445f54689977e2f4c1c7838511f21a245d4829704f22a82344c47b09562f0c2f3820103ee2eec5eb85c100660fe41be838b17620bec0d8823f05ae4a9c55c87670ede1fe43db868908252a865eb837d071607dc1008bb117760bec11f82d7154123e65df8bd70b822f4c1c7837d070a0e2c5d9829304ee32445d4805d184a01241068bab05fa23e45dd4c2597662ec4953906f2381234e5df8bd3071e0e1461281f7052608340fb8bb304ee2f7c3788bbb036a2efc5eb88d30092073c5d588f9899a0b6457748d3830a061c01288d3055a23e2612cbd3184a23545e34c2f84ee281a612cbb10bba17dc2fa8bb3178609dc032928d182f41bc0ee40e3809e2ffc0718bca982701249d54c098972001a603c66117e312c41484be99812305c0274835978610f45df431b906a10ec027812f17d2110c220831b11e22fd218dcbf1095623c418d4bf191e233a25f4c8350876013c0978ba701b22ea42558bc3087a2efc478c5d117e120d602788f117d2038c41a405380a6015461290ed182520d60278c07030e06148798bf5009e177c9118c2f0ffe2fdc895883497d3013c4788be90cce313c603cc07182f12c460b4c4f809e038c4784be9809e23c40718be89893116c5f84be997d216ec6178bf70bc201648e14c398b4e191a617c4ab009e305e06e80e317c523c64788bc7089e001a478c04f174e30245e180d9175223c45df8c1717a530660329114982f177c3038185030e488c3ff912b084e109403184d9175a04fc0a393af01a5302e3638bd698132e9c02784b117d703645d448f1974e013c097838f030a0df40c390f304d22ec47ba8bd311b318642e884930c8520160c2818302391b0e2e786c2809f236465c88f1009e32d45f7812f100a10ec5f58bb7088632b45f8c49308292fae020803d195a30f421e8cb1031602240c18a4b18ba052c4b64a4b830a13bc09f4805996a2fac4028bee93d716e42dd8cad009a31d2027c8f1004e32d446c8bef025e0e3c1be85b30ba2174c2e78cad04d227ac0278cb9176e110c5db8c750306088c10e816f1496047c62e82cf038e1dbc3a68df293d7330c63a8cad06fa060c1c5803d187a0c0426682db13d6028c55948f1996a236465c812f17ce32b40c3818511e200945f78403196232d421e8beb100923c60978be7195a236465c8bef17e210f465884ab11e12fc60da81b7043a2fae234800697cf)) (q (ReplayFast.packedGroup 6 0xa245e58053025e1b2c5ef8c7917752a86282843b11e204ba339c4390d8e19ca282c053025e32b4550826304be18545d38bb10eda1d5c5ef8c0b17ae326c378850498170a245e58bdf0062014c36386cd178e2f6c5dd91f71902302c5d68bab02920b6c074922e976f124c5db4aa1978e32d45d58cb117762f7c1448bcb00a604bc2c783eb0e621bc40038bd708b616dc5df8037154208145d84cb185122f2c658812e996b0a245e5812f19022eec658c6cd17ae46f45ef4c819902014a656c2891796014c09785b30ba2174c2e78bbf17622f5c01c8aa117561b345dd8bc7190305bc5ef8c0b83060fac8af42ed85122f2c097861905da2f6c5ef8c811816326e029812f0b9e1bc4320863f0472097c23d8493176223545df445d89de1172640c12f05122f2c25488350ba231266248bc685db12a41764bb7977e11ec24d8cbd00662e9a30ac2891796014c097823904c6097c5d38bb100621ff2176cbc317be0bb421d8053025e326c139828b187a2eca176c2891796014c09782ed193609cc14584a917662f0c2f1806503ba31043ba883517de10f43b488d9004e202411c87fc85db04bc30c82891796001c25488350ba210041be853517de003c09284930c7d0a2609785c7190217c481d812f0c2a32042f882ed17862edc5d980650512310230acbdb19020bb45e18bb7176604bc6568bbb06121852656c21300a532065db82ed1786014c2a3853d096e32041098bdb176617bc0328185070a0e2c5dd832f22ae1dec3df842b09b2136c5d68c8b80de051a640c2ed0a8e14f425b8053176e2ecc5e1812f0b8e061c2f98c8101a601bc5d686130876084c9248bba990317cc1768bc3176e2ecc032812f0b8e09cc81d8c40976f07f402949eb89520a6a225c30714410a261398c9b17bd014e144805308962f1a46ac5c513d50a265db828900da320446a4c11811e05c410d4bb780a62edc14484ab01be2ea2339c4ed17b50a26029812f051219cc22580e323e220d4003444b9902112a339c67300a604bc5e58c8118210a2623482889903002401d804e987b019462049eb807227aa610c06521fd0a2602980e30876116c1448bbe9543494416d9294851304bc24d8183051203040138043008a08e45d58bb1183a49dc3b784cd0f6e2f5c2e78bdf0de22a82339c4670ce52a8601c927508f6478a339c12f0b8e4cc4071812f0ce62a8260ec0390b8a44a2550c12f184204bc2e38aa080a7014c2254c118512038a5f5c01922a927ae20790b92251235667a804e80a7014c0978009009e011c0738cad13d610fc6588cb50bea23524f5c0e717d627ac6584beb8012013c02180e7187a011463a8047195a009c097805300b232046548201191630442f88beb04e63102608cc8b1982304487f8c1c990321c40ad8c7ba35e1dba620c5ef23dd308600485470a7a23542f884b718230e3c1c2829319212fae00780110b8e0df429a86190b621984661863f016e19024f5c05305db17d4176812e90e3171495242ed8b8e11443094053825e038c029843b23e23204176844108862fac67442ed80a6038c097843b23e23204678843f05da341a225ccf501c50c6e0da80450049014e02980e719710bb606e831a8187174402389ea80a7038c03e812f0186100c0298027005e00b40158c1708960bb2029c0e30186014c2018871182e011c6568beb81ba12ac610487181c6030c0298871025e112c5f58cad01ba3082225c5d1089521c6097867380120a22029c05301c601f467a80450439014e061840301c6305c021867301ba014c2558c108ce712ac06d8c1c80a712a42018c17008a180c03c85b901ba21c462085df0cce2004401923f0ed21d3433980810956014a620cc4110e2488c60e4c41883e031c438922321b521c62a3853d0a6a150c43846738ce604040e342ed98f631042e9826703a60bb411040c381c6039c06149eb893a1072061ccb100b204bc0c18187018604bc14485e10306011463a8cf9008e32b44f585e1239933e606082390ffa44b421340c3804e00bc0168cad18ea127413380c299eb0a240974cd78936030a661ccc319360492661c53d070a0e2c2a186830de21c6a65ec5b9081d32762f78846993718643878660990332e42218cac98f31bc462ec3eb0e55313603b84fc985b098c24d80c0900b012c4024c059a0e10fc6784bff8ba210525e7c13902ed23d60c38edc90df060c43741a5913e21b40d288be90df227c3b8c1a110d90a2624d915a825f1dc447a8bcf1a1601644378cf5025e320401c87710876060c68e828901021fdc2c78d4085131dc468e84671a562f3c68585e100b221bc1448cf4979f31743b84289989a1d22097c7711a3a119c6958bff007e2f3c0048045025e30144378cf501aa0a246164bff8ee22ffc47ac8f5179d31762278d1c97ff03845ff4c4da256320a5ffc7710306061c60284b9017921be3b8845b1a391dc643780090ee233d40038bff185a01cc0338d0b179e11049208d2a8213170c16d810897ff1dc467a8c4d01ae30123b8c00710de002400c838507162ffc5e78443087e34ac6858d1d0bea305c03b8c5d04264a2466b832d1a761b243098d3f0b321dc262ec86f00e630b406e8cbc97ff21bc004806700da30b4685843d1a56083c1c7837d0306061c06b8c0501760854135486f90de34ac5ff8c05025e) (q (ReplayFast.packedGroup 6 0x466e1db811923354f1e053862b0aaa4b729e2c6290c9a34e29e1c609233e4ef29e0c2f90bae0bf29dbc64d276e46247d953b78c5219347d790b11f65410e82193b715fd4efe04f90bea77b029c316824aa777155c37353b98436088c03590e08c3b18741ca53b785460a7c56453b58aba029496e53b38ba642c2186c3cd0f120c329d8c06f027909ee1e4905b0f3209ec3cf53ab8bee43829ced17f0012465a140c64d050133e6305867098830ea4620919f19f14e4e2ff86bca6c30f241e68b48a6bf180435e5357879a2a6288ac0ad04c6445401253538a461f5c269535185e24dfa9a6c22b056609aa96ec2a7079a193496e532fa2fe00248ae53258ad642d41318700a647097417c530580ce01ac14848a1826a2282980c6a70da546f696683ee9cbb0f248de4e4b9cba0c2c7254b438d4a2d0a97ec4b50a054bce160832ca58f0ed408c80b303254ae689e86e6a55b14b429884b6a54b11c425b529b80d204f294bc03b011d4a3607c82f8a4f317cc35e52778016034a93ac60b0cdd49a62658548a4a30f341144623a38a188a927c2e70729490e7e58f0b02aa37a291fc5f9238a1af2917c03b04d1489e1e983f0a42b0e5404cc06f013147ce2f88660a3df0ae482b51e38446086c03581eea3af02cc13451d1873e1baa8e6c6b70e3d470e2938708a37b1a9c9a9427b84f61c1a311c5f90d8908ce1198622a35f182c36b51a1a11604928cdc1cf05f12e8e36f86dd1745463608b82f8a2db04dc21885028217102c242410782160004083422f8dc608bc1ca430d861a09fa124c629044e09228adc3411f0d34ae05c8d2aa2ab06f410f51518392086a8a4c57f0e3909ee1b8827b0621451e0689226a25b1a2c9565115843601ac11150ffa2fe00248bd50f38d320bea877c69905f904460888119004943b62eb8698a1d30f145164b0585460abc58250db86822942825c38906f60e3c82550d787120dec17d429b83ca0a6a341c2c50d0542e63148ad48c4711dc311508f952a340c53d507f85860092695c56903351ad635a8d2aa063065c8188198a09742649348394a0870a8c1548aa8a063010c05f4fef8332065c021917a9eeb072410e4edd87b2435a720c2c5072937ce2cc85950d810b8e1da82e29a8341bc0e34d3f8cfa16c269dc57f0e2d34de15782a915c50b8e13582e30729196e32d85b09a571abc2d84cf98c5a33e2239c22f08e53476325866c9a170eec05c826e9a0f189c82f8d038c4e4b1a67cc0a7049933d608a83b7033533c61db819699d307241114a0f879a283a66bc6292699330e2a684d28257018409545398baa14e22e1c3cd265d031e2e180c6990701646414cc187ae4d8241ac08327250a261448834997b0ef49824cb9876a4c0265ac05d23ad2ea61e58ba8996300e493a4cad80ca49e2525c0771495326e2e38fee99030ecc9af4c79806e4942624c069248531061d49350982f158c9924c0b89e243ba226c04b08992fee1cf907e97df19942f382790c2e19425f1d1510d8e1b2c7e347e783061f9a18bc5d3062d151e174854697b7175429e4bd78806305a5e9c3b326ad2f2e2b5939c978711949274bbf80f245225ddc04d23352ede36e8183077e1c0431b86310a92131c2d84bb383ce42ba5d8d0f123e209a25d6c199275a02fa5d5c1e323192ea62b992b88a7310542b48538974f17fc279843895430eec99149e18e621a82385cbfd17f61522186d05b0e161c1c293830d0f3d23d6152913291b30f5494d480987120de497e47bd85260a5c04992f28ce70e7c96446158c7a0fda18bc04504ce074a18ac31706d60c522a3c0ed206114f6025841c8a0b01a4075815f02850c6e0c281870635117627686be8897173c8f144378de20cde2c78728851311042218ce8818f0b6c0e3405b818e0a245e5812f066e00245f78bc300b6112c02885dd08b90cde063805b0b2a0a245e5812f066e312441a433780b6014c0638bc3066e10dc2ee844b08bb1ef4213444b80b6167c2ca8289179604bc3da8769176e1854321443780ca07e45d9433780b6031c2cf85950b4616842a3853d066e10dc8a384b6886f031c5e183371752017c5dd85470a7a2ecc25b80c700b6167c2ca8289179604bc2fc8bdb22ae1dd43da87690c2a23643218be3176d0cde5dd805b13c2031c5e185dd05122f2c029818701a623d41398bb300ca07746208775106a10f43b4804b1012447c5d540c780b610dc02d85ff0c06031c22e8bc6818f016c2fd83850bfe2f6c301838b175a0cdc06384ab1751031e5d9830f17a60e3c1c280c705db09f414d8a2080b70a2429e838505da2f4c282843b15422efc5f183f909562f1c5d490ed175a112c5d881b1007219cc5eb805b087213b45ed871f1815016e02d82891796177c0978183030e002403c91cb17662eac13e80e903ba1dd43b487370c2a024466b8ba697af112c282828915422f8c5eb8079043d2f5e5dd8aa10a0a0a245f18bcb178e10ec21c84ed0d962f6a339c28917962f5c33986cd177519ce5eb8aa1177e112c5d880390a0a10ec1448bcb17c612ac5d48bc721da2eb402d85b905da2f4c2ef805303f22ecc13e81dd0eea1da40e382db175605bc0c28183023a0024339444b80a60814282828915422f8c5e390ed175a12ac5d482ed17a6014c1c7838507162eec0f88bb305360cb413e844a9817) (ReplayFast.packedGroup 6 0x475a193c0b30226064a078c32701e1206e991881b04921ec61e987b0a293006c00a80d29a7f422c69f8548a1732fac00f80d2a14b15fc25491129037206c991508f8436086404686129d770b5c16a8eba9037206c124916f1c5b0d7c64040f181e22b2240dc81b26452b2633f82cc903745bc12483d326c6290454b8a1704920f4c54a830d0c964522186c6291035092654c8249214a423c7168bcb0f364eb49bf90b50c4a043404f830d0c2a32f40569171152a0abc7c788bb117e2a1453d80250816155400392dd010a28b46dc914701b639c2186c2491c5a42d404f908f26fe03e43cd862517961a149c090a5061a2b2450b8a4128324d3a1fbc3a307ed42961868a60a11f0c348b54e2d861a4c8a1fbc559255d0c3618692fb04920ecc1868a95213e0ecc50b83f71dce294485c8a2c973f1934852479582fe275a1fbc6250c560fdc53d430d952a09241d9830d257e45bc3cd8cbd0c4a0fcc51683cf21722942186c249152a0ecc8b79339216a027c9bf80f90f3618945e586850f2a4d445168a1714820c341a98a508f2b0ecc1fa83f1053a0f3c1e88a2d22de2944326879b0c4a4292186c2bf07424ac43c189850f2a2e7a124ca97061a0ce4124916b26464ffc1e3839f152a50d41f087ab20ba423c82793bc9c434adc98b430d952e0c3454a82491c5a4c8c827915527fe0abc45d88bf14f6189c159904f1f5e13040468db901b603847388e210166099c8a38223021a119c826515594c20e7c1578a7b268628b2716c30d152a092497b915527fe285c52886291c5a19141a08fd09c5b22fc45d9323250a503471653ff849229828aad323159229841e3839f142e4ef453d9155211d4ef650b9285289a29029dbc5690226512a3b0c1310ec14556683883f0c0e078c2608785011a45549de4e2d99ce3f4424d93b71c5a035c73d53b788e215a40c184af093615240ca80ef0226451a991ca610342275a97bc24915920aec50b93b714592be68358ba8861b45ac124ca97061a092495f8a9506a62be497b904f145a29ec32682a70ab6189c96e91170cda035c1b39064a5ef0d7c8b7466b9cba4b0c36a430da5ee0922168c11526464d6a124c30d06be2a5c50b8249152a0ea41fa829d056e4ffa124c30d079e4d8c5208a950c520fd414e82b7145a19341e682d10492212440b87070d9619aa186ca95142e2a5c1569451075245bc1d8835314a20c3499c8a2ca8a30ea48b783b107e20fd41e783d1053a4ffe528830d145925f61ac897c861b193436d8629044e0c3440a866c85a34ffc1688fd08ebb04dc033817a85a705fc3ae82d3031934ae1dd8d2aa7b30f2c9ec543f8c5250fa7a9c27d1ea5513e1cc82dea89b18a45fd544b816a0652a24c2630575511e1cf86eca56f0e9413dd05b04f6149c95b5445a7e24a5a89cc5ff2271510e35186d2a8831284890543f8d1a1ba2a10c46924151bbe1d286eea7f316542e993b8a38b175c9dc50b98c9a0a9c852d0a51cb942c62bd93f8973f0cf416f4b898016006c0904b87a6fe4eb40904ae5a38a1a7a399c2b705721872124c6290752417412485210dd90b4685886192841092611383a90db21e0439982d104912b8e5718b8915ca18ac5cf4ae395c6189c85c4ae3970e2b8a30ac3bd0c292db632f9432816f072c05b4b05877a0e5257fcb0516da2bfaa1ec5d50d3d50ee13486190ba618faa1cc01d002e034a959c6a90da51ec61d787b097230f249594b358d222e42593c68b164d1ad62bf85b10d6a196438f40b7816e09a258bc68109920b32586cb35161a2c5a59ac345067e2cd2a1bc2c9065d50d653082af15290b7615f82dca8670acc0f183d5215d50c6229808e85971b841658394a85f006c00680bca85b006c05e53138d26155c0809312a857192c38254298e524afa9ecc57327b109ee15f827aa84f0e946815407836a06dc10d4b6d960a0a9c5b6437186e20af4a035425807602f2a11c62725b950862ca8660a83f0b1c198427b8db61a9c13d541d8c161b42a0dc6b7243d502610d9409044150661a28a60a82f175c02281d2a82b0adc1e8933ca39b19dc35e468f87ae4732343c3cf06a60fba2c9c6870d1e164aa09c10328231a4416f540f8bea16c291ac4c509a12c361a08b0c86eb416c2e142d385aa0b4c1ba8246a047010c91a90228ebb0e843ae53618cee4e9435e4af9a6c22be41e58b06994f329c1f6540ba8162362a06ca4106762942a05c38917551d861638baa8ebb1d743b0879f0f0a500a86ccf8321b23dfaa04c03f2729501e197940583aa09faa01c37105a2091aa00c2b707e94ffe3268fd4a7fb428c1144b9b8b9a09b25a4c01d001e02f25a1cb9b16862d225cdc6a70d522e6a32dc7230d41195632a865aa7f716ec0e353f9896e10b426053f7873609329fac61b096d4fce004811ca7e3004c00480bea7df007c00880baa31b073c8c653ed890a4aac30453eba1ba065a5c3c62d170d08f611e86e89a6f126c3224ac99a6e2b241568b6ca7d304a454653e78b9e19029f2c6010d814f8e118935ca7c306e40db8292a7bf0ea41568629210a467c37453dd8afa1c7a70bcf7f1e32091470b53db8ba619029ecc6ab0e194f5e32b865d0b614f562cf8640a7a74d7c14a53d181824d72720c6e11c814f3e23c9030a6a34d445e553cd8cee42a434c53cb8fca13729e4c4c90a91))))) (q (q (q (ReplayFast.packedGroup 6 0x35162eb86c91a6134e613a84b5185517ee64c830907220e1c2fd82931a5e09dc57a84571a3510de3718545072614ec29981b5086e100c69c85d92272351269cc6e307220e1c36f8d39199a488c66d85fb21ce198269cc4030dc6151437083930a7614cc0da8d39227216c42fd94bb0d9633f2a5dd2230d96351a69cc5d30bae34e42f194b98d9a328269cd1050d9a34f221bc391070e34e45f892b5086e333c64784b1241a307a95ac5e10bc6325221bc6e30dbe4ad436691050dbe1b2c0508d4b1a4a10dc6a854b7991e52d63658ca29a8b35146698ce3227652ce3638cde9a8b1b346a294af8d9634926a2d13b0d96352a69ccd39199e343c91186cd19d6344489d8d049a731784a578cdb220a1b3469c8d450dbe348421b8d48a95f178433392230c1a16dca57924b192552be92594aea963117c68f54af994244ec64b54ad9a1233cc21f8bcca9571d3c25f8e9ea95317bc65a906f183947461d991d0a94f090489454a59c6210f471754a384823842a50c5890259064e1d8819285cf0b9c493549f80c6136c21551dd82a64772a4ec38b070a0cb2a4dcde902b63b5276fc2d505ae3b7a3b9c06504ee47043b982b0a933019c047514f8bde453aa4bd12b08555256314902497032b743168b80a927068c4ec5491875a51a41f753f3802a4fca8dec3af2379523e1d6946907e11bee1d986faa3a31c9c37e46eb8aca066a295c3b30e4e0fca23ec82923a10da6345855b0db213142b791190fda1fbc3eb905d099e1bac373836908fa14aaa46c2b9075e03eaa45c7410fe5522615583e0a7c70cec1f046c3868a1b0a3d2c6db044e1e942e15271a5ca1a4c9385325877a4c923b0c3570ec1031e01a80c6a7c3033c9f142338cae08ca1c7c38f00a618941be826e976f15ac5db53598ac64d623ded3e10f794cd62b99334a1130f2c8445303876a4c0a9c3c3c7270d4c5e1e58af285970614165531589de51d2748c3c7078a0f0c57d4e63a62a398c74882771cd14c5698b93151e9d521e1d486eaa90b006c08e548386ee0cc2a40ca491752299a94cc10f253151fe99f8a4ea8fb15c42b78a92a8f701d48c5547987b60e52a3bc57b09fd3a9629b8ea4a8eb01dc21c54738026002405d54718c0616c2a37c56b26fe0bdca35545ba8b2371ca2d8ddea8db165421c546b87721c02a34c38106ee0bea8fcd1f9096d519e00d800d017d5196077811ca8bf06d4a2f54638ad61c023ddc3ad0f7551860888196a8b351647ef843f1ff5517e0dc826aa8bb51646e3945b887a374aa2cc44108863f6aa2bd17b032551563128052a533132494c5453a1e2105439c85d505fd51462b590b501262eb2a25c5c90b9a0bea396c3590e5950e677b8fc9061e3d52a1ac6a713dd252e2a7854d12950b1616182c49873166461c42c5871a0b1493453e9836a4fa2a0cc0a513894a661619298931f16544c7540d808210629ffc00b0012034a500c5510aa6153450053e9836e08629e0c1710a314ef6612804ea767029c05189d0a4b71b7c160925aa733175434c525fa4be4e629d8c4390b42132a979c06f00e24bca83fc3b70306426483f8394a2a30d748a85399941a0a7c511531784f209d47b6531584fa3e7297bc5a1255f165434c50f3836a06ec2d7859d21e5497e15482a3140d468e70c82451e3d43be9b68a0ca14717a48d14b838aa2153c2a68b82a0d716048b54ea58a7e12da17ec2fd0cee2e269e090ee95ff15bc26e481b8b5a168c36046c3878e41ac11446598b5a166c34f437586ea4ac2329c6a30986141a1bac3750efd18762e190a31a050b4609a81ed066509260c182d0833f067c14e881b04921a8457f83b124bd067e30e881b033e45ac9c0881b033e2f2c3cd85cf030609242bf86df0ad6422c36187170ca6196445d85b1094644820cfc19f10362e241db8ea49713067c30e916b049215fc40d8b890e361c5c1c08ea506ba045417c81c927664a145718fae9713067c30e916b10362e247388ea501b64a146dc91a1811a13025c4c19f0c3a45ac12486a110363a941ae81151712064c94290fe9d4b19245938fb68c3f187c528461d833e206c1d8925f04910b462b591a0833f0b4440d819f049232f435082ba85a3206c0cf8bcb0f360efc12486df07a60fc415b82b9077e060c1a9937f216a151c30e419f903609240cf8ea5076e41148b5835d20f214b438d838107b20b4415d504587a625f2752c2490d42067c40d82491d4a0aec8278a95152e29042bf83a50e2e192c88b8a7a9d4b067c12483d32731067e0cf86a1049137f63058006966b175c34d419f833e4abc109821106ba0d7c59a8a9714821a3432480db1bf92cd63248b35164e3a942589044966b192415d8b271bfa40d40708a951c8a198c1319040964f2c9c59a8b2a964f1a3459352b7873e341a957c19f1036092495782bb17122a5c520868d28324c525c4c3bb022a072445f8193272e0be496380ad0cee1a640dd82c10586165401286c1061b020c09b8172833f45ac12482b9256e0d4c1ac819f0afa444c3258a1722ee29041868a96833f09241e9881b07621b7c0cf81830bf21b042d3867f072a498c11b8b890325067e0cf8248a56f092440d92af8762489a93bc35306b20b3285cd439217216c28ebc06724ee023a645d149191545c68a493b08c3f4fa44c242c780360b1c30f51558396) (ReplayFast.packedGroup 6 0x343c184827715492b461c8838705261b7c5688c5b193e0c2c26d8aa5168e19345a24ad18dbe455c184877b0f7e527c6348aa504ee317a552caf70d4a2bea4ccc391070e0a4c1c6832d1956323c6308ccf19b60c3c26d8ad0927b340421f8be0923306d41c68387065a018c11085cd084a1b8c37094bb0b6214ec2a084030a0e0e341c3832d133224f4552891917ba344c21f8cfc92331b7c48c8309061e3182552cbb5192a10fc649499988060e341c3832d087620cc4a38ca50a76150420185070dbe35441848919923e1a9448c494786fe0e1c36e86df07da1caa419cc8f18c2333c4198ce2927b14ec2a084030a0e0e341c3832d0dbe245449e89470d56338c651830718d9114e5e48d05087e33ba212c6e10dbe49e2031c6e1070e1b7c1c681f50416018c2128453065a26649c98aa5071a0e1c196853b0dbe150427f86be954b10ec919874f071a0e1c1968aa5087a333437086dd0dbe1b3435e92af19f52a961c68387065a1b8436e86df199e1b3435e92af1a21266621280630416266422b8af3166e2a943658cce954b10f45524b379a2610f467e4af3a2762bcc6718af58d9a352a579c6cb296526660fa820b08a6081c4cc838d070e0cb41bf83ed192e32dc6698d2507be0c245244ad184ee2bda552ccfd0d9633324ccc42500c6082c103838700da0dfc1f685330876482c0cb87970b1e17ea3cbd3a3264517ee67386cb1aa1114e031843b041607d41c3838d08a6486c1978c4b0416018c21d84532436115c2124453840e07d41058063084a10ec229874f00d20dfc1c3838d0a0a059c278832f07da43743cb843d199e32cc64a8d130bf631123cbc37f070e0fb41c6832f19fa324c6668caf188617ee18494be88a70e1c1c68453065e2b4422bd4af19a5114e22985052976115c65b45059a0a10f467744578b2a17e46828391070e0a4c21d837f087a325c6698d2119de09dc22f841b29620fb41378bfd07be090c5524453887646ea213c6df0d7d1096031820f084a00fc21d92871a35109610781f5193210946848207041633541c3838d065a319c41583070ef21e7465d8cd50dc20dfc1c386dd07da0f7c8ee8b37059e1a3459a8d30884b081c1078cbb03ea32641058427084a326466a8c67060e0e341c3832d0722115c25a829308a5115e64c8cd518ce0c1c1c68387065a0e442824427841e07d464c820b19aa018c21d820707220e1c1c6921b1a660cbc184842708ae14161488453997633541bf838708a5115e213820f03ea32641058cd500c610ec90d8d3306120e341c3832f040e32ec1c8837f096a0a4c229c3ed07be2bca213c207041e32ec0fa8c99084b09dc2124063841e018c22984271a11114e031820f0bf607d492a8c98884f018c10785fb20da082c66a81f51932081c65d842718ce1b8436f84ab185609d402e8cb503b2455c2ee830517d234ca213c06110560c1c8e08d0903b2109669c8d2e80c717ec895906d0416081c0fa8797084a018c2f1842718ca4a7c6694427a44a178c2138c61182a114c636830923b6076c6318277096a31a2229d23322a6318a213c5e3253e46cc671923322a6333a031c1f5084a17ec8958c5b08a64ad464a8063084d114e0fa8c9708ae001a21bc6bd194510960fa8207041617ec3cb843710021ed421285dd0bc6141495a442583ea081c10585fb0f2e41b437086df084a114c91281df060a266457a85ff17d313ec3624af5a25641b48e081df060a1b8436f8af50d8a17e48a98d0e95eb136427884291a0926662fd906d2382082c4cc8c1f19b612d492a8cce933317ec83691c12256455c6198d47096a454c6894453884a07d42fd912b08a6109c64a445383ea082c6478453296914160fa8403007e1b8c37081b5297616c464985d703a2328463c8c3b02be4602212caf5084a114e229921a884b2bd40fa8207041617ec3cb906d084a01946118c1b0a0a09dc2588d0e8a0b01945f4837f070e076c18283ed07be26640ac8d05188a13c42824c1b87221b841c386df04e60a4c0ed85f9060a1b1457ec4f11a0910960fa82070bf644ac1c88387192a017c60d842509620a4a212cc9515fa017c60d80692292109409f4afd811a001a4cccafd011a266257ac1f504162bd48594c23a44a019461150b397d242cca5a442589b21092859c0650d96344a5f4cccf00ca323a57ac1f504162bd41c3838d065e312c8598c4b17d252f46714be998960c246924af583ea082c10385fb0f2e41b457a94b7244a30cc3658c1e95eb0e341c381f504160cbc103839129822fa42298af4a98307d4103820b0bf61e5ca608ca304ee12d46a354c1871a0e1c0fa820b065e312ca5ec6cb19a51e5e83687971919312e2778ad182ce05023cbccab24ae317c36f86cb199232dc91984f119662b4435f45fb8416081c10786dd0bf632ec65586cd198a175c3658797199117ee3ff820b040e07d41078387071a10dc66a8c990bf6342403294bd0d4620cc1849157065e346c633877b02ce1efc8a784d90a0a312c66a837f070e0fb4a5fc3df02b22692a5ec20f03ea081c10587ff086e17ec68494bd187a3262a5ec20f1a6617ec68481f519321b8436f82771a5e473c1828838a9771b8c37081b5080217642d845fb841e17ec69992331a3517ee10781f5040e082c2018cd50dc61b841c3838d036a1a8c19785fb0b62)) (q (ReplayFast.packedGroup 6 0x6ce01481f303e206ca0b1c6e10dbe058a0d9c6cd04bd058e30086ba805300a464b86dd0dbe0cdc652404d8dc21b7c1f7402b8dc21b7c9c94029809a1ffc83680630052081412e8bb9005606cc5ec86c717ba2f240b183050642208c5d741638dc21b7c22e8839178a4a445ea404d80c600a4102825d0dba1b7c0b18bc117922f842c7872d0099058e0318029040a09745dc802b02c62f645e486e10dbe1b1c5ee8be105de10f45e283ef8bfe13b435d42ef8dc21b7436f922317aa1cac1a9883882c706cc014404d977601341c8837f02c50976014820501ce09720d9c6e10dba06ca12ec6dd0dbe32dc19b8cca83670bbc59a402b84ba00a41068063179a32641028cbb005606cc684402ba49648340158d2e84bb00a41068063179a081465d8ad1295a06ce25580dd1855058e91e8be704dd00ae2588c2a805300ac21481b300521b8c37086df036a09740b184030b62175c69883ef09f61aea1f7c6c91a65058e015842904ba52ec64c81b300c63424a5685d91a6635140b1425d8ba610a40158c9900c6088401485a30b2a058c2ff85f904ba0384600425d9a5e3424031804504ba074c1f78c2b184210ec20d94ac87df0974022837f0a6606d4037809328c2465a0b1c429005606cc69986e10dba2bda015c1b30052018c1bf853b070e0e342a081b5041217342db802b0be6183c197860d0e9e13f44a383ef0cea1cd4370837f0dba0e340b18b888e9f0dfc1c386df128e0fbc3a78b3d16761de63528d508e9f1b7c1a08b550d4e354239ad135134e0d044d64675a71e2cc419f8b0e8c1b06d42e685b70e9e251c49e8d16805706d42e685b70412174c0d980290dc61b84a5d85b1005640ec37086df0c1a2bf435d460d992a0e1c1c6832f1a260c2448a84671a0900ae306843f0e6a00ac1c68387065e1b7c33a8947194919d6184891f0d4a19d2015ccc9194600ac9258d468e6b183421f86e10dbe1aec35e84d909e20c1464b8675a472453a306c9471a01174e21481b30052018c0da8bcd041217342db8bc50c1a52ec2e9460d976a17bc0328bb907220e1c36f838d0be617c41978bdd05262f548ab830904ee1dec55287bf2541174e2db8bc5176a1b8436f85d317ba1764229860589e21aea2ecc5ef00ca1b8436f86bb238e1af22e9cbc5176a0c2481d91ce8b6f1b8c3708403281d10a60d986e10dba1b3487686dd0dbe348c19b8d4e884f1b34691434b8d9a2f62181c6cb0141097e4a38ce68367334c36e86df066e339a015c6e30dbe19841398c3c8053018c37083870dbe0e341968919041206cc5de8c8f19aa31842f1802919c600ac12f8ccd06060d2c66785ff0d8a13b466943038dc21b7c91d842710720c0c66c434b8bc6015c3ff880320da44ac3a691db085204a421b425f80c62ef41048cd50056015c3718545072614ec29981b50802176489c8ccf0e6a52ec2fc8cdb009a018c5de820919aa00ac37086dd0696337c12f81c916690d2e2f185b70c1a334c3318be719b1097e5dd837f0dba0e3460982fc8057110c2208ccd199e17fca5d402980c606cc5de8c8f00ae318448c820919aa46cc3bd874d005200ac21d84430e9e3332015c6c719be304c61f802b125500a648c8209036633546478c6123661dd43da8063177a097c12e8cd917e600a46668ad10b6a323c63091b320da1ffc35185e31066183425483038cc6336a014c0290b6a20420d9c9190412018c37186e1036a0c0c3518af315ea3264633805723ca05543ba877b0e9a2bec67983f9005e0204a56840306960b3c3bc81b3039a18142d841b38bda06cc9ca81d31a6216cc2e986751a5a1fec30b84a91a5d1de60228c0101aa12ac615434ba3ca1de43ce83090dba1b7c1a583dd0e5634d257dc2090dc21b742ec8af78d921a6469846058412097460080d5185612ac258860495eb1b2c18144278dc61b742134af38412018c3658bcc884f097c9ed4303923208241c68387065a018c37086df0606109c9c98bdc884f1b8436f8427194617fc36284ed192d109e02b84270bfe34cc636925702aa1dec3a6843719fa2bcc568c43b0e9d10de2218fce884f100c37186e10dbe06d42d885d7084e2bd436284ed0dc214ec36f85410d7a1402213c6e10dbe34cc36284ed1a350c0e48c8209071a0e1c1968063084e52ec18194ad086e1776220844319d510de0318ad117890c0e6c586e10dbe0c0c35e8bdc8607177418184368bbb1b8436f86bd18d90c0e1838155060620ac92b8d0886071b8436f87790ef60c0c3a691b70102136401786c519f910de37086df086d109e0318d8b123208241c68387065a1b7c2ee842719322ed462d8c951946110457b8749225647d42144af782aa1104070808117da00ac12e8c3b182652e2213c0631b16246410484270bf234cc5ee8c6d1a26110492b81550ef61d34579c0e101021b34606802b1a9609746098c52884f018c6c5891904120e341c3832d0c0a109c1838c670b2a1b8436e86cd0d3231aa213c5dd0412018c0ef87790ef60c0c3a687bf084e13645798d0918c62f140aa91b70876110c3a78cea95e7018c214843b15a211043a794ac95a310ec0318bcd087a1d3c5e049999a3611045e44919871a0e1c19680630a7615041108425123217742f885f50a0e26644a38d509333362c1c3838d065a26645688391070e0a4c36f8cb3192a) (q (ReplayFast.packedGroup 6 0x16a42cd8641118a232ca4a888690db068c4364be587620fb20adc15b1d552f561cf8d02979b06a442d4bc1916e22cc44984c524e12ed63e487f2975f22cc1b488b6971315f440d4b47a5d61f4a59ec1830ad2422a4b5c34d07e1258e1d8933c92bf1a6c346904092671a44843491d86b20fd2488d31b0dad24161df819a92071cbc0cf4867873e4caa404c3a520fa4b92208c4db1e0d0d3e36e81830ad6422a16dc809197106ae160834d079e0cb208ec1ab2116349c1a7840119fe060c0118011023a0b6a1a7c4010356422c67f84031a2a0df40c18385069e05b40b78bdf07e210fc0d2850f000d0d3e2008cff05b7315426688b283570e341bf80291a5206ac16d834f005232242008d011206315a1a7c0291912100c68b840102da05bc49e8ce705ae001c286890485b70c040b782fa83571b7436f85a30b5a0b6c0d586bb1aa21a2c4b586a512bd06ae16d8d29082214241bf8029071a008c00884011a02133462b812105f61b7436f85a30b5a1a2c4b18867069e1af41a681ab12650d3e36e86df12d60dfc014838d05f63544353834f1239104636e8b3d0d16250a16dc4011a02170416d841108762cf2208c4011a0200a46448039252a10423bcc6bb0ef1241636f89110b4616b435d877912092cf62018d1708020064008808f12790b6e0148c890046004416782db166f048462b4afd880a101c6a68d4f0a912b4696c8708927324e449f85a90b36101420389430c7e189c0978d430a9126b60d3889e92a3254407080e71c3525466d880e51aa924c606b80db1aa9246e6b380e11c05242e0c18565100523ae25e890a91c7238c4a8862d11d5238e313862911c5245625e80069217017c00347fb8ff63e42419c57509fd204e870821c8f1f0ebc96745fd86b61eea2f3c3d1228116f6a4690e0895f15942c842ef842e0fd202fc83300bd0ac61208c1c81b30904a54405f895e2bf4568843b0b36100c00c80110802007c04785bd087a39f402f823905623ccc10381d31f120364a5280bf25024fba158c05f04720bbc2008afd0b7a10f47f084af1cfa26b42018be515a200442028407003e09041228f89294a07ec05f8f59093215242568fe30cc6185c13e91ed102632b202fcafd080212bc2de843d1cfa017c1778fe10bc2004421d801915a2023c1588f330bfa1ff43b3912b08562bf41778401087a3f8456884d90bce3f9c26d8efd02ca1b2c7dc45fd8802000401a8ec902be05ac77e8fb9025623147ac866903f63e22158cafd087a1784008843b00322b4404784010416081c0fa8fb91f123d643348275196a23ac3bb91510f1e0ac448545e78b5a10043b3880b0bce3d640fd8f8917de3f8c9148fe88bcf1d9c83685a30b5a494c8ed45bd895e26b4200840317ca0bbc57e8ad1004600647ef8e8d202a017c2de85e71f32084410381fb1f823cf47b480390bde17f4894876720da44ac94f91db08563c1418284d9028d17f62008fdf007216f40088405080e007c11c82451c6a02fc24c8549095a405c13e8cad0eea1da40e39273059e196480c45e7895e037c74644af8bfa12bc2589016895f10042fe82ef202a2b444d6840317ca2bf421d85a30b5a179c46286651f324074108820703f624547e08f3d1ed2130403284af2116126471a81c50ece41b489591db22ae10ac18291d5203517f600c801f01a62bf421e84010bfa20462588fe28bfb09cc177840115fa10f47f085e115a2198c30b88111eb201942fe481188023f840ff81fb03ea078c7dc8f891e66246c12088eb269a0ebc1da89310676242a158c34505610bbe21d8625166e204424d82ee9023101459e8497080e189459b8ad110222d1c2a484af106638d406b8e8c968f16a42cd86dd06fe0e440148d1b0c8208541344811967a125c57e8403080210f4a528811095e035c73e4b3d8c4a2cdc21d82ee935b100c20085051a350bbe2cd82ef13592cde568840308022f9410a8052935b130448a89ac95fb2bf44624b35a0de447a57ec4030c1620cc7fd4afb847e38da57bcf89087e3e4257ac5eb293d2b46200840315a220cca2c4af38afa1522481c4cd05b6240a568c59b0b4610ec200840328ba184c6ef49ad8b52166c4d64aa58936098c05f49ada5da158c31f49a78962378a495c59b0b5a1a6248fc6a5014124662bb8548922b101420385870b1a1522408c401102120ee8379272906710ec2d1859b0c25208e2af932717e920466778ced2115200e36f857921151ffe2668412820f062c0ac81068ff73e8426d8eee83b716542cf864281030c2413b81da80ab0154016815501011e76167869a8e6b1cd43a7c0e701be359239ace6901b636ba396c3a90c52154437646758b7e529a317c3f507da0ecc394441180721042307c56323a118362ff883a86070c0c69645dd8bf634d22e9c6dd0dbe3172214c6c71a21109e89585e119050c7e37086df0c020c7c35e43ef84be350a1a5cd350d8e353a19bccfd014211fc60642ef8dc61b7431f425f8b1e081212ec5dd178a10f45e042058dba1b7c39441f78c2e198c31741f38d8e2f620d9c42719a5018e37186e1080651c2014c1b300c600a40fb8bcd03e62ef437086dd040a1b3434c8bd8840b00a40fb806303662f340f98bbd0bae0d2a0d9c1b3005207c40fb80e7197506ce0d9802903e607c410289471a9d081637086dd21d9) (ReplayFast.packedGroup 6 0x353a2eecd351a5217749198d170bc200a464485bb10ba332c36e88932276340401c843d038e1dbc3b487b71002103c882847b0896350a449cd3519ce1b346a7485d9a52224c10a8d3503f6329442e8ce7005232241c3838d2416315c88f876720da495c6388167250e00340208d01087a345c91984ef065e050a449c2151a6a07ec652885d19ce00a4644837f071a0054004808300da01a468b8c71087a20ac680877520e21da417d911f166d217642e8893042a34d2449c8931a5122ce01e806902be023a449c0291912339c370837f0dba1b7c1c6889318ae0be488f876720da495c3668c711a9e17ec2789195113f165435d489399ce00f4905928700da31c49248d1690bb07ec652485b96ee2c7458f431b845623641ea83951756014c0378625063609aa42ac3d327b9206e7548d770296361a3b8c0c3287a1c0218dc0110636013a2d6c00d234d168e33b94368b3704549994011802223ac2d6859b2706242c28585a3116622dc4688407112519663529386802322fc0088bee8b5b1dc42d145a98fb21f3a2d1c011113d166e008859b135a21722cdc1a710b5100e345855726691006157867086474b642e141a58af21c5a011c3ab0319007e1538019879a4bc2008c023117e004442a881b209e252c1d780190a5a41e40cb80f9034a007c2be8400834b006429690790cb2004401188bf034a4c941f78322834b008c20280108033069400880191132100a202c72925f5100e2d4859b034a168c20184050b5a42e425b4887879e221a465c34d21f916f62b885c2803300441d7909f0022168c00c85bc918b39c47a98fb291330f4415a90ae8647234444c933f221a0c8a456cf5104fa3ec2446c7232225221e1a6900a90db0adc5f240118022206e01189228d97443488c432391a222cc2b8911880bf0d6c9cb401f99021c8c1aa881a8023017c01188bf0b52168c2cd85ad10da21541d88011064642e400f92850ad22cf40cb857d01f2232c2a88bc0803f0694201801f255a40c2191c855076221b40d284030032101400f8323206214b4365432390aa017c59e856d002221b446288870646223450788d080230ec4008801f216a15ac9c080bf0936196438047a5879a1e92436c35f07a20adc5f2885580462f9a40dc1a507a61c745c4871987a61c62401d2eb0e591c4e0b881650a0510065e088ca87df0ec407d428987a242ea08ec62b141d017e08e805f18120a2208ec53b0a66168c1f7846704be4a2408e43ef88021b742d4859b0c820fba200c2890972101420082890a66189424f93ef06fe0064389920b032d1c4e20086dd0806300446f89430c5224fa144c023051214cc85e8be68513004400f80be804723ac2c7802280b70e44489402391d616244018bd30c4a183c1d986dd0e2623ac2cd85ad0b0a422c1c283f123ce23ac011801900b6143c2848469027e206c61b885480b7014c10980190022001c02d8171011d016e201840100b60a24602481b833a216a401c59b0b5a1a642bb811c8e270ec40cb88eb0b3616b438983d114d2479c2c2811c8e2706942018019080a007c2bb86cb81a612da203c6a50ae64e1a08ec11d15f90d3e1aa90a0866f37442038ddc846f1c8c86541a5866e24ac4018237103606945fe86df121615e436585890022007c05d834e8d97158c49c837d218d162e2c586cb206e1b247e646cb8d8e1b347ec458b9fae41243659034834b08dc19b892b0e2621b42c58be9034921b636f908b0306163c0d2481b900616a42cd8643046e12ec2d4859b0c82190c24d90b50349101e21e8dee846f08dc4018337125616a42cd840710362f4c25d8642903708dc5f3434f8b52166c320840508020d3a203c5a90b3619049f786df080a100443688bf0af216241a7d08b093e238c0974323910e18a44654237866e1b7c2bf8b3d1216130419b86df03060f4c1d8801f0b52200c32f8237072a16b401192770afe2cf4485834f1256166c20180190022101c234846710361c3c456850d0a0e437c92d832303a6087a5e6c2b917c92ebe92a87670561200e49583371006242c36f857f167a130445f834f115a14345e648ad898222fc4568baf1195206e48588bf07a61c6c5e6850d1dce206a401c33712562f9c40182b9181921be2858ee72391200e43785891005305615c8ce8981b0ebc96549398ac6200a49ac2ad0cd9248e5e688be922700a413544ad8bce07fc85043378b4616a4330892b0b3612b4606858f097a162425d83370dba422c1be90c7237e4afc43743378b12163c2d485a30b36100c200863f1272305484583370c26300219bc02906fe0e342d18019002216b4200808f02e205b40b3850b213e4d340cb8bab0d764fbc3b889351246244c3538336982b16a42cd863f025e21bc95f88e391c6232a606c8bf095a168c2d486611256008c2d68bfd07a221b45e68183076230341f883f326c63b9c0b78285059a43940cb4c0d917e21b41a7872898030974a564bfd97de22fa5f9c02907220dfc15a826a97d31c4c1a787309257168c2d4892b0cc223ac45f8be9179a4dac5f7c1ad113d22b625c88ac97db0ad42f34be991d62f9e43688be925723ac45f85a90b36007c0d6886d17ce231444f88b3115a2fa431f892b1196189c9544be9876215ac9838bac97cf23ac45f8bcd10da1b7c59e8569209e41e438986591796)))) (q (q (ReplayFast.packedGroup 6 0x1c19881f3053a0c840e081eb0dbe0c7435f813b09e22664282806902ca0104047413b8a76150409d431d809a0974003833103e60a7419081c1083607ac18e858f06a645e218ec29d07220e1c1498999192e0c746178d2088371b8429d86df0a82097c692883922ca48a20e0c6e10a761b7c2a08d13083620e40e092288837106c64a829d07220e1c1498c2f1a1d097612e8006883700a463e86dd048208fc6868d3717f10c760148c7f04820c72190c32104be141218fc24104be0c76a58850484bb013419886c704be151429d85330a82141469185d50836039438541f386620a74026831f03fe0c7412e8bdd03e6001a12ec04d06620a7418e81ff063e0974003431d863e0e4429d83870a822efc87390cf063a0d4c280858f22f10976220825d1a2610f421441f384ba10f40f9433183d6013422685d3191a0cc41c88387196e163c8bc8007088232cc8738353219d174e01481d5043a174c9e08cb68ba7163c65b45bf8dba1b7c395445f86b21922226c5d3009910f637086dd27310cc60ff8bb8864300a41c8837f04d247c402d42ed853a00a410e41eb8402013436e86df03d6097c255872b07d6085c39a41eb809a097c3718391070e1b7c10981eb0be2301a0f5c04d03d6084c36f86dd042e348439484bb220e114c64b924b196d07ae0f58c951a2617b40148c7d0dc60e441bf86dd0dbe085c1098bc5196600b402b82ed1a1a16fc12091290ece41b40ee91c104e647cc68742ed8b8e190431f849b04d107ae29d8541084a0bb40e0c3210277097c27f40738bde019443c404d827634d40268d1700e614ec2a0833103d60c7c21282ed194a0c842f781c109fd07ae198813b1a6a013468b80730a7615046a885eb087a080427e8ca50383013468b806503d604ec69a80730052322410b821317c224f4665802d0b96476420d8c57181e08fc0e094970ecd07060148c890dc21b7406381c10f3a353a21ecd51027634d40268d1700e610f46388d290402085c6528be1242e487462b443d9a521fa40394331827634d40268d1700e613641768d5109b634a43f48c7085db1b8436f81f78be61aea0f5c13b1a6a01cc0fb801100e6013468b813b1a6a07ac37186e10dbe0bb46a485f10426332c19885b1128a136437086df0ef10cc60148c890b96171c6808baf1a850bb609d8d35009a345c03982132496332a0f5c13b1a6a013468b807303d6352417687c10efa080465280652382084c66542eda29e07de1008ca483d704ec69a804d1a2e01cc2f886e30dbe080465285ef00ca453c3e0877d03ba09cc330413b9a52013468b8029191216ec03983910dc20dfc36e86df02760c7c65281f717c207ac21e8d012276084422f8d4f1996350c135866904820bb441c830523b61dd43b481c30d1a1a4456f42ed805232246658d4304820e441bf826b194a0e1c6a4829304ee2aaa0f5c1f717c201cc09d831f194a00a464485bb009a345c2ec85f91a9230640f541f7809a071468b413b809a345c09d8be1038b1104003413b9aa2001c0268d170c0e10f40e28d00809b04ec0268d350bea1a720e2d13b06950136694813b005232242dd81c518ae0bb43b58807009a35442548d49066212540fb8c0e8663181c344834a83ef00a464485bb08f6124c6a1824503ed07160148c890b7604ec694844d0ba21ce46a1847b0662303c12281c50ed6201c0fb84a91a910cc68da813a8657175403142ed8052322401a86e10dba071c06382cf2326353a09dc13b000d07ae1088cca827734046948073027634d42218be100da05c494b8c0f04220394665413b80e604ec5f084ab042630d406e8cca8277085c039404d809a34a2039c07319ce04ec2128d510d9221746a7413b99ce1b7436f8d350d9a17ec9e68d4e80e704ec0f58d17177e01cc69a85fb09da34a2039c13b03d6345c3018073070e0e346949103262a0cc20f5c011027606dc2ee8ce70052322437183910dc20dfc1c681eb1a6a17dc2d885c90b96171ca2581fd1a9e24f46a18ccb04d60b5c1208aae83d7339c0148c890bba2f8401684410b7607ac63880550e961da43b781c683d704ec19585fa82770c146738029191217745f0802d070e1b7c1c68ca5065e0cb490d8d1723b61dd43b492731a9e34a43b784f1038e491c2dd8d3480e7339c0148c890bba2f8401683870dbe0e34039830503d60bb4652832d027601dc68b91db0eea1da49398d4f248e1dbc9fd8d3485db07a403941eb870e0e341978075066101ce67385dd17c21b8c370853b0a8201cc03c80751a2e31c41768d510a0e0c2c26d8b3b03d624f42208beb0b9634d2176c6e10dbe4d7a039c0731aa20bb40158d1685db32942f780731aa2339c0148c890bba2f8401686e10dbe34a41768d4f24e61d9c8368cad253e31c403784f1186a1b1413e85f91a910bb636e86df279901ce652805119ce00a464485dd17c200b418491570eea1da49398d4f00e601dc68b82ed239d01ce6738029191217745f0802d194a01448ab87750ed249cc6a7877b0e9a0c24638805505da01cc68b42eda0e224f2039cca507220e1c0398c3509520bb46a445dd9a5217743db82030c0b1b841c386df071a0cbc19685f30c09217637086dd10b91ede2ee86e10dba1edc42ec5c90d311ede2128d5119ce1b246a745dd99ce17743b7c02919121b7416782d70c92) (ReplayFast.packedGroup 6 0x21ca027c2810dca08ec02783d1079e0f4c4418889053e225446685a50b3a16bc35e869b0d4e3ed2140c23b009e0f441e783d30782005c0108883118e223c46688951112089c15f83a1050204f442b833d0ede1a9c3bc879105be03e407e937f10d11de636d905b0f321e7c18885270ef11dbe1e78895067a0f4c46686db057e0f042d285af0d7a1a9c6638ef30f3e052c91042818b4a16740db81b506be423a13cc64b118a09e413b8e66847708ec46b869111c908ee38585af009e0f4c1e785a50d7a1a1430783d1079e0f4c45d823b17960a042b8888f07421a4443d88f7122e05fc3b74281921e1a444ae423b87a60f3c1e886850c1e22ec1e085ab0b4a0f8c8b188cd112a15c40da86a7267e21343c58281067e338411d4281836e23cc4848227054222b4140423b8d4e0e8419f90891f0a08ec797476f844e4222027c04f0dbe1b741bf876f0e520fca3b7c76f20ae167402786dd0b56190447084bb120123862ce85af0dba1a6c3858d3c8edf415c2ce85af009e1b7434d85ab11da1dbc485864111d234f431384bb11c1242e82b859d0b5e013c36e869b0ede1b7c3948d4e90e70d64a034535920223b4474862711c1013e02783b30a6a0d641f64535809e06e40dd83b3072a14d402986250e0216742d7869e809f16742d788731106013c1d683b10d36003c0da801d0e1602ec475404f837206ec0278394920324044b3862b12a524063168629129d23ae475824504863c92475ce1304823872471cfb704823d2a46fcf2d1efe08fc71548bf9d823b6c16b8eb490ff16942ce846b0c2521ce0299099075a0ec4007801d017616742d7869b10e6237c43f80e5117e38fa46fc5ab0b3a190243fc8730b3a16bc34d88bf1f5521ce2ce85af0d36003c00e80bb0b56190446f8e1b1f561dbc05188730d1a21fa46fc5ab0b3a19042d7869b01ca0ab43b78e3e809f003c00b801d030602ec02748d1837206ec1d7945f28aa0e5245fc9090d1a259a45bc1591ae1224e4498dbd02b235f2449c15d02ae3afa43cc87902a2055c75548799afa052c6c6485d82ba054477b4843907e210c3c287af27ee0db41f048019002226a41cc5ab0b3a413c1dd863f28bd203615482af11d1201e61891f89003068443447e9918e1f0631488828f7b24c448d47b78952140a3cecee31e6d1de613b870c86370acc18d477383061b741df90988e3b003c00e80bb250602fa385c71d0e16243238ec68d0e391dbe46b868d11d91d3609181728e3b1a444ac471b86ee0cb2385c68b12011bfe05380a513cd1b0e7e186c920411ad631e87288d5b004c00480bc8d3b18f46854529890614a426846558816155426b460d87321b0a302c6912669180e97290c52231180632f84888bf70f4415b905688a7114c38d45eb8d22134a2f2c6b30d5a07022efc471077e18f484980b9097214e485b45dd885a51da2ecc5790e4a0f4c38d45d38cbe3b722d8c57d0e2d14162bc85630e36114c38e4265805a015c62c81de84af095c132839486170c2c1838f5088af3bcc1848ee48117022c04280248023024c021801088a717e48638619024902062f28080808f011c061841d0baa1c02008c01120c51136008907e82230044088443d80221ad2214c01127ad109600886548837004488a43318022451a195c01120950c8600887bc863f0044550431d80222eda17cc011274d097e008931c84bb00448ac41f380221bfa092c0110249070600885b0804b004401240558e52067a026c04d04be01520d9d3fd0ce504ee26280638aae49c202ac1c102761b8c0f981b700aa115c0d9860d05f1015612e81f3036e070409d802918fe334c67782f900c60c743a5880108ae486c6328055179207ec65b92230952348218ec02918fe00e42dd86dd0f6a1da46588c1d038e0c742e78d1f0c5618b45bd42f98dc214ec36f85412236115a12ec13b038207cc12e86850365097612e8bc9036e00a463f8d230b760be42828cef00c612a401c84ab0b9e34846138d1f0bbe198c30b8321101a1da4a53831e8643499c18fc1fb196d0be600881b70dc61b842ea85b10c02115a12ec1b70882110c6918d05065633ba0f9c1c10c0e04ec014821f038204ec014837f0dba0e340f9825d11660be4324425d84ba1b8c1c386dd071a0cb46698c9718ca0c1c92b87750ed2447c62391b919de307411c93e703d6347a12ec02918fd07ce09d81b3038307040f9821504b90c7666982d71a450bb6176831d1562189c55b431d8c5a18a459142ed964a2ae43158b2c84bb07040f9813b04ba2f245de885d03fa2f6430284250d922f7212ec04d04be00a463f81c103e604ec0fe825d05da0c7418f8d25063a0c7c691838d070e0cbc014837f05f6334c64b82d706122c2a18fc387071a486c1968424863b00b46698d231a0a49cc02c815d18f50bb642e81c084bb070412e84532516151429d85330a820384385425d8956036c61341f3809a04ec4a341eb94a618a452a413b827607ac0e0c04d04be346a09dc1eb00520cc414e81f3027601f410e419b811e00f40cd413b827607ac19881f305da013419884a904be070412e835f0b7d0976036837f0a664a5c0cc91748383199c690413b809a0cc414e8007064207cc0148391070e09740e0841b052604ec5ee8ca3190e34946a3831f04ee163c3338aa9035a1dca09dc04d04ba)) (q (ReplayFast.packedGroup 6 0x16a426747a78f4e207a18dc3f907fa1204241862b013e1d8c47742a587f20ff4152888311910a960d0886b077e15941ee84bd07f20c6c4678721084a1e6c44582a5033247c4a248f8e86370abc0d0886b097a22941fc83fb0c1611143d3860b077e1b7440f882f19f219bc312862b0c9a244c442888b0d0a1b3c36b86a706720d1444b889105820c6a212c3d9084920061fc83fd115620044354883873e156c441489b8aca0eec3b18011032d22261ff83fb1111223e35293cb0451222635282290ae64f2a441c627264e340a43dc2c106a23302434c2a32265215e29794769073157c1fc83ff0d16133a411c62717e9200631388228fd30fe41ff868b0aae44fc33947c18e4a164238ec68b0aae133a385c3d7084914761d6914a89ab135428e84d684cb0c3c132443f8e163fb421f90068e17110c2208fdc8c8f0f549c644dd8a3a146c35284dc8c6318c40db464186820d0c19f89a08bcf158c38044658082119492045e5856623622dbc39b291116be2a892d1267d16ae1e782b717564da40f183890d4650ac14945a58ae22a2a2cec3bf28a1003e1e983b30ace003a29ac3bb033114161c0909c896b18649fa44538076019c8ae81c1252d09d613a805d03b1003e0078452889b003c282443d801e179a008c00f0021022e007808a8853003c2f24425801e12d21b8c00f0b6d0cc60078d3e8223003c0884249801e0922194c00f08790c7e0078428863b003c212430b801e0dc217cc00f0661097e007831c847f003c17c41f3801e097a0e0c00f063d06e600781f2824b003c09241b7801e0702012c00f0049018603091de836b0ca437e404f806a248a010c3cd20d1003e0dc8535037206d4027800f0b3a16bc41c80210e62234434d870b061616742d58641001e11347d541b58b3a00842d788d10d36003c2d581b50e163d2c7db81b70472238c11f90411c8a126c3234535809e4642226c4bb0a69013e0078839009d06ee47986f883732004007804f075e06d40dc826b0376126c5a441bb801e06e40da9205009d00763149060802f0ed492d400f9182003c01088c6801f003c0dd829d002e0684434904f11ca0acc0d08869232222a49c1887b0c4e2fec44740178376226a007c1bb00421694007801711b618a42ce85ab0c8216bc00e895f11f9007638e9190802f1f042ce85ab0c8216bc0d380170d361c2c82040178e3a215a007c1bb00421cc444185a503760aec010859d0b56190400781b9002e16bc00e86290e56419c36f844d0d361c2c2c790208b4b20040ddc02103760ebc1d883e9056e16742d58641001e007405d85a50b5e42e43f48ea101ae390a0ddc0210b5616942ce88bb056e24f40dd90990cc20ae43208889119a4f14441493d804216ac2ce893d025e0ae4320493f897a013249ec2b90f8122ee2ce85ab07a20f4c45d83e500420ae432088cd1112220c326862920791c761db81150e3a4d6a468c3b711a124e61a28866839b07349a649318ace1c0201fc221007e086a496c6f1089524ae2d38642924703a4084491b89560a5248bc62d27d9244e1df9462921f17242e386f8921b0d5435f4143801a00240a1490b9d7e05346de48cb831e408a41cc0211071095e01482568fff00dc3ff4635879e232a195c3830655016e1bf805a88e718d42394909805231da169c3a705a5106e19f92c486e302cc20d42498dba09221b5c36b06e124161d99358858f061416342c587160b1247bc3a1287d2356155944c887b0f5c21e48af8b8e4fe2446c36528050e461ae918c86570e4419545e78afa14161d983d308a71c8c229888c896b1c8428241b7804212d4441829d107220044448839036d12d615388c084f30a7413c8ea304ea3de20ddc1b903761b7c1e98394893b1b7458241b784e606dc00781b9036a226445783af0bce2fcc026826922ba10ec23d849d096a06dc0da88f7187a31cc46a8c9291ef31f446a8cea91d30f641ca48d186ba43ca45dc5ab0b4a0f4c8b048958c9a411a1e0c33f05bd00861e0802111c91dce19d82bf289d0f0601088950ee622ec1e883d3078215ac1d9859d0b5e06a446688891182215c2b8864d054e4e0497086250d3e1c02457c3d1056a234244ac0211176068c434487f8ae2007a010c02110fe0f748c8487f91d24e0c447802111d223dc3bc887f0ee60f741ed85ab0b4a19841a288c111122334457864d0d220d5c7e9487f91d21dcc1ea88e92706223c457802111d24e0c43f85af077e23dc3bc85a50d7a158c380862526fe03e485a809f0d22230444a88cd055e1a9c7da934f264a220a010c0210e4e226a47dc60b1229008647d802092030bc41b048fb91d20efc2b1801d197a12ec5d6402191d22f2c2b1800f004223ec95d83f50eb64bb247dc8e911f62f2a47bc59d0b5e23da47dc59d0b5e464447bd3830d3d23ce1dc869e91db15cc00f48e9900212ec47488ed0b5616745e982b90c8523b60dc81b5076609a402748e9801e007425d80bc91cb226c0d688ba91c305940b8850091af1bc4a3448ad89c2132a43fc345068223ea43dc3c5111111f62ab868b08f921ce15f9312901b37a4785814d1da91de63908bca8edf3acc70282451d71115e2b589048617203449682ad11b508ee8518eb2809f013c1ac823a85030a0418584571dd90c2e187830b1e990a067c2830b1de508ee9f4804f10fe) (q (ReplayFast.packedGroup 6 0x21d643a862717f628fa43ac8750aae156c5be486590ca231e52f81a113a9219645a88d92706219449188c7151e28fc46a8a14924712ec4914865a706413c49188c71506219451f4923a7062da458a8b59074a341c30584bd169d236646c8a8c92434dac45a48d9920e0f740d188d9116a4dac4ea4907951a06b452f487590ea2c82193c3bb064d23fe51f86931505236652f88d9151923f63ee88e5a33e421246cc1a313aa22d44728a1515060ea496488d9108215a494287d1249a28fc07c80630a464462479c6a315a123be05a90be91cf181c1af821e91cb22d48278a2b14f2238c54988db151d238e1e988dd86be2f3246dc62710fd17f615a85fc84b750d4501425184a2096c1ca487d90fa2a4a46cca2b14f24db450a48d1822a05da467c1130166064a45aca911306069c45a48c98dc244022c9c3c7152505fe0bf85928e6f05fc39b48c7878a28aa45ac983116a06744ea48c38c4e121a45ec227053e09321b3c64d0c4e0a9c88b866d06ce0d8c83248b594be221425d8885097a221495d851514da2a3c53c862715061ce4345840b1fca112c7f048b1857220e2455ca93151e29e451588a58ab6508a44ecff10e7246c244bc3591829224615c91bc91130f0c5274885951a22060d4898290fb1a9c52748778d164c2a43ac68d127121ae930839490cb0d144044863a57615940c186df0af2147c2ec84a320f61522430c88728f618d242fc6930aae4d1242cd37f002242d211bc3d3046d214e974884e90730f3c4b147e9820217aa3ead05d11ed1a7611582b30d391f3e04f824a8d0712e402645d58d0606da152c5d5082905fe0bf81a305491a0e26386828e3b1cc40cf453981121d84041802489bb42343b944cf886a02d2242c49508390c6e1df84850a720c6c22b43ff826e0ffa042c08507ff02d485a43fd8dba060c2b584710a92132426383bf085a10cc21a825f0a7202d422b90b7022a173c34f40b5815e02d401243fb8b92171c48943f9886a51da010c227004105fe435817f054a0fec0d488590ae215441fc83fd11620ffc448928526b6133c4554485809646e4996891287f705fc152886b0ae2121407c83fa890b4dfc464444d8a1a001a18dc0c3122505fe152886b02fe232418d886b089a15ac21e88ce889b06b444e431b863622d21b7c56b06dd05fe0bf88c311621c7434587d9107a1cb489788850c4e413c455417f82fe25840bf844d0aae255a226c17f12ae05fc38e868b0fb220f4a4386e711ce189c827894c86370c6c435436f8afe113218dc2a506de22ac242836f0ade0c6c1fc83fd0a9e42d4267c09f0fd10c6e46484cf09ba0c6c2b787cf07f20ff40d689210b061fd43f788dd0f420eec9b8848286371374464817f0636255a26ec4cf11921f3c0bf83f907fa064c04f87d5129a120c0bf84dd12ad1f5626788c90f9e22ac2b78193013e0fe41fe87e8899f045446484cf12920ffc47f44cf822a05fc267836911611f3e0bf85510ab6253226ec7cf0fb21c721b7c48506de22c4464928507fe2242267c90712ae0ffe2ab889686df1214267856920f24dfc07c836f0ade0fee1fc83ff116215343ea436f82fe0fe41fd819f12ae241c39189650d2213741b744cf854a06b4492854d0ade0fe41ff83fb125e160c3f687ef0fe61f843eb874115fe133c34289132126189446e82ad0d8e19c2242c48510b11fa62c18bb509051f8e35287e2801f15fc007441d877e15ac023845700962f6c20e85d112251f562688559a45a160a242c17f035222f218dc17f0fd224a2152c8bd02ff12f445288b102fe0a9446781b911921c743ed87c7118e230a0bfc7d5063622c42ac817f09091f5625d88ab0faa0a9445883f907fe20e43e787d910d6159492680f909a120e615283f907fa120c04f929310d51f5618d82a511620fe41fd854b0aaa155c25d887712aa493430780f90d0a137626a87d50fc2137218dc31b11690dbe242836f1111200639086a08fc70d1c36947a38aee23322d4c60b0d9d121636d83ff07f60ff42b986a50fc5111e24185a909a10c6e152831b0a160fe425d885f090a252443084470f8a1f5c38e89550f4643243078877249a1a1407c84d4890b217c152831b0a160fe41fe880110c6111c3e287a1107221f4949809f090612142ad862517a6256a41cc3f907fa02942ae848290030a941fc83ff1002155442987db09a203e495d886510721e8a432c71d1101214e42f82a50636142c1fc83fd0f8e1f242238483013e0294949885290bf12ec152831b0a1612f41fc83fd126e217c49d8555100225040ce871d10ea1f6c46892929003155415283f907fe0ff45e9860f0c4a1a1424047a38ab20a9418d850b07f20ffc26884cf01fe1a1430788648e3b0fe41ff871c8df323c434486f8888b10d4047431b8aea12ec40082a5119a22ac949809f0636230c1fe83f90ab6120c3e787a3097a001c1fd860b08890c6e25e8007063625a2152c2a5113923463e4809f09052006152889d0aea12ec46688c310022322466c5630e4e1642152c4bb054a22aa463c60b07f20fec22248c18e424df245dc04d0a9122a639c8ff10dd5225e1fc83ff25ca1a4c89f444787f20fec03f8446854b0a94461488b85461a341a2855b10cd220e20b8415001251b2417c06d011d0c6e4ad860b07f20fec2aa831b088a1e8c3e744818902) (ReplayFast.packedGroup 6 0x2cc090493980da50c249bcb5d16ae4b94588492b8a9a153c53b49078a1a45b2479c3d321a922ae9878024910348fc7c0444d8b0211343cb83af22de427c0d1844d0b021e5c8b7888113b622ac71689dc9157068c4e389d910cb15c42de884f0fa22192440c1a3089a271c2c0879722de276444089c911560f4c15c905491571b942c08404910315441d787d3106e416c2de90d313b921ce32586a310a9219688c89d28f9b079417c8bec889b11343e6906b21420f44115904f0776060c2c081a912fe45dc42989890dba4dfc9d6849d01da0bac090485383ae26023e6c3bb089a427c3e64813886a140a3e6c1ad07761134115904f0306298c52e8a5b03ae29949bf90b5270203e404f8a370d221f3453383d9093a487ca0d89ce8f9b15342c087030ae21cbc88c879b0fde189496d47c9826600920ebc54f0d16189c897883d107e21043ec87c90fa2160c2928523090e075c66145b18d22106e99f86a70835120e099810d02ed11362d8904f0b0206a4226848312ea25fc8bb881313124c1c3e6898a902716040d4917711b6262c399c3d323dd120e963811506b64a649ad830d815a0c34012444d835216c42c0844d12ea120c4c4930722ee262c2b886cb8b7a213c3e88653a2322602241d04f035225fc4bb89810a9e1f4c42087d1107e1f242c091190a4a148c03180f922ee064c04f88c2889b16c482788cf0e6642d498380ad089a289c5408a77090629f2226c54f089a2a2c54385a5064628a2226d37f021a009409b80f90ca611345238a1f090715c436585bc889b4dfc086844d0049022e286808a889b153c09b90b5013e4dfc07c8691086a11343ed87d70f921fbc88c85250906102c003850d261911362a78cc309ae130c205844d28ed1f362b888530b79194e54e8a2f14860f3432947338b62238c8278b830e6628c454f85710b061fb482d85bd15351cce82787cd150228ec3998a768f9b16c48278b83102615c43e68a290c06287a409ca4715161f4c301883f0a4a148c3e4806301f2064c04f88c315391f3646d8a8711b61ccc521408b804a022c9c546d386ae3f5a329c57b0ca516c6827906b064e16042d8907925324d6c29780ad004a04dc21a886528ed16c60d6906b1026299c2be904f14b6153c52e83270b0228dc2d88a6526fe42d408680ad004a04dc34884350da60ce419f8a490d6e4e7a369c0f910ca13fc28184c30d46134c3e686d290cb143426045b1835a28dc835881314ce15f48278a5b14ba288c2c086e5074a4b94349883d0e7e298c15391170c961a3c52487310b620cfca214813a09e06b452d854f14ba288c19383cd0af6204c51b873314ca4dfc85a80f9021a02b401281370ca710d42b891190d221fb43f7905b0fae1c243298cc2902715ec2b8832720f24a649ad852f015a009409b843511e6141a399c5710c051c662918062867b0cf4439459b8776166a18bc1b511b10b261b685930e4e08de0da88d9151906d61b682c91796164c2b59365046e41e40da83170cef12ec8f043178b260db411b82c9062d0a1665e83f50aee05bc46641b5979615ac9b285cf20f21a7c33b937f07663b9c2a390bd03061b740cf873307a20fcc0da82850e322192399d26d072a0f4c440431787663b9c2b59079260e4afc39942c986da164c1d98237213e08dc2c988ab06aa0f3c1b6856b217a4eb483c8813062e1c8c9bf810d059202d45478a93142a28ac54193c714f10b26041813503d20cb4199821f03ef0b240fb48ab86da164c3918727110122568188095072a22162a38927122616644954881951a2196a3e88650d962a0a409c593046e52341b68593046e15ac39190790766427c399c35f05721afc4558a4f10fa28fc19f8f84846f0db42c9856b110a4d945e585cf102642f49bf818307664cec2a382371102067c99c84bb0c86186435f8a8f152621f444a8a2a846f0ecc36e823707a61cca442c36d110a164a409c36d0b2615ac85e82b9110a4d9495f8267120e15dc1fa9351179620e49bf88cd239614542338469274a204a483c881033d22163938884918f0054004812090cb51fc5494317a72a0c5c4894593918e164c1b690b5013e4dfc07c890710ca297c0d38a8f142a260c9c18a3f15061a441a2934f0c5612ec53c459386da241c52f81a7151e260c1579383147e2a0c1cc8345126e164c1f087ad0e7e12f4003860b125d24de9bf8721182e32f40b78f86925f1a4436b49118c162442494c015087122363c0888c924b02cc0124923a54a12e45d348ff814e18ac126467d8cfa03cc26548b58c7218cc0db436d86da22d454782ad142921d65b586a71665219643a8864916b22d447f83af213e22ac1b64921973a1a9c5a248ff86da297c1578a8e91b3068c4ea48ab94560a9c5474325864a19fc9f2487585520ab45b44865958e0abc570436d95220db443a83d110ca22d445582b720aa23fc8398a15147e2a0c42080a30e860fda46ac069028d22ae1b6887525ea22d243ac87510ca0db446c88d511562a3a46ac51f0c960eac53c9117151d22ae1d58a9314564d0c53c486593aa0db449088d9097623641b6886513aa23641b69293013e22aa444c60b1a0d219643189d486db22d446c836d10c921d625d88d886db297c0d084bb13aa0db43258a8f073e445c53c436da7062a3c43a836d111229e487194331429)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265c4c34303860640fc35f891e86070f941f58e41072a0bcc17d869919b24bdc2e486bb0605252e4e089c31372156c313868b2572421a48ac577119a186625e851487e74a4c3078bd30b9e1c9c2b183b30dba40c43218095012e169c30c83f291f713144a641b3878e06ca0f9c985122a07cc4bd44fd8ab61a2c08592ab0dcd07ce4bf918f055e07cc4c4839f11f507ce8c781f313160f1c157915f0aca0eec0cb84bd000e252c4c0860b0aca0eec0cb80f90aaa102c422859317f232f42c784fd1fbd21161148845246907ce157915f097a001c30581f3256e26220f9c5650776065c0f987210ef225e44808cbd22b513f62bb83fb178242b4891843309fa140c42c8ea4931b1cfc2d44915930a26bc8c7897f122a263415683a911f723ec68349158ab62c5c41f8741055e1b944cb8cf9122926be4bf89851312463c8af90b5013e2fec4c682ad0c5612f40038cf9102e1e8408589ae97f70abc8af90b5013e25cc31584bd000e33e440b87a1021626025fcc40b1f1e163c7c44bf38aaa18123e6c5f71189127611583d1093a42d49d6937f01da1f3449243678ab6189c1b380d725b92b26564871e97df218c4c54beb86f608c48184be7814e18ac5f3837497d325b49da897487e70fcc94981830aee1524257946721fe4d1c26543f387a20fcc1f88fef26ed007e00f8be78a364b725edc2d504952f3625084f8979313fc28184c722e64f4a5e2c3bd0c7217243804bc1877a184c94486390bcd2ef61de8639039925be05380a512dd218e39285d90af2147c36f81830aca218c25784a327352ee60c183bb11d12ede04a80be86d71a8c1b5468785721a1a5dac12914911aae09486ab09bd2ec61a6926a975f28640eb8a12957708c45ac439b87360e6455d4bad83924a325cecba917392abe9d68aae97571aa452b4ba582521a9452b4b9da4a228825c4c11d166d214e3158b728feb0d0c1d082bf020250422d5c3530b55047608e906a8d1f192c347411d8352160408e87f5171226223fac987034625b41d88852823b04740d4854f131611340d1896d07621fd44c4856b206208c45998b1512f11fd60d4844d12e615c43fa4b9b8b0250a25c4c43d22dd2df64b08b8685130d641444b7b943218b454d4b7783c6087a5b4d46702412d661ea914a96af102c51c4b4f949e048211fc56b0f36076c11f4b4993b2189c4ed439d873e0e744ed47ff869a1ffa08ecb3720d60474888843d089a2cb40d4897326da2622054c3a701522cee3158b3a968b33e40034b3d8c923eaa59dc7cb0f0e4ac208ec11d166f06a44bf411d965a06a44c58571035211344b9811d114f16048bb47cb8a9e1f443e588a696674dfc36e83b103060f3c28e8a4f170d2cb60d489748e0b15c496c8704940b18ac5024b238c5a2e9221ec56b08792c860539418932f189c315899695fb189c3158a1a9587189c3158ac295434f3c85849df814a029c4ef49e789ca2bf24a5c04b1541248e12e89e68a6f14dc49148ff855a23fa461c55b1185114e22991a491a300dc90742f385e6252a421c35b11a1166e1ae859a87ff04cc1ff451d879e14722f2c22b0bc91ffe15a87ba8b8317043ff48078af6201a256c2b509590c2e1cd884285c7099c185410980b60b8a01ac035021109261df8248963b0f14517423f877208fc37e4b178c4e511a58ac57126dd2bae574862715d520be4a3882e808b074c024804508ad251e01d894695c315ec9694a0394062b7a1c7c05315c20e3a585c5f509f92c265f1901892d70f3c4b54b0585720ebc1704affa1e22ec413548c587f6184a132c5ed04c909e613c88c495532aa42814afd89c60ccc58b442b8bde10aa546c3cf119121461d7885104d518ee1af8220863b08ac31d80b703ce2a3417c42cb845602dc115863b03ca0c74165847495e701bc86f40e380a6038c570c62518492b7e36f8af295a304e43db4ac78b8e2e6a217c42f0be6140a347c57d0d1d2ae62cc90a8956f010c0914aafa3024dfa555c1cb245d2aa626386bc845b15ec34786b725f90276116809c9543474c8dc87008f6f15ec34786b70f6d2a4e87089658442259410c413da3521ab409e4a91872a280c5648500827b50b409e496792ce3e7a117c543045d2a3ea4d8fca951b0b2c0db4a838b2a499253cc543140529b63e4817a949f06148754a3fa19e07bc28149b18aa2153c4d84a1589461522507d14927fe0482501c541162e0e524f3c025124a0272222c5dd088a51da117c4c7162e08bc0db49ad918e43724d2c96105f126868d480c4933f026c2a44999878e0f0c52b49838bea140a4b4c6b70665259e75b84cd1f1124ee1de852f098e1bf449d90c692cb173430949638b0213024b0c1852791257e020804b02e9257634f867909f911d623a80b1004923a636f822b11d1256e03790dc92af0eec0cb47e98fae1fa2319c6331f5a244a320c64112ad256615782a3145d19063208349068a267a4abc641134a0d1c5844955a33a2c6c3458b1292a7249429a447588ea0092358c6b90d622faa4a7c22b056609a24a6c68b09a5252e014924e9293097424e443f878e0f3498b4337887e0cda23ac25d08e9250e11582b31285251e01e8456928b048401280ad08ad250e1dd915492833a94a3b493d898e43423e4c1370f9124960568924927718e434f40b3877614bc2648535032e) (ReplayFast.packedGroup 6 0x27c83c852d06b61e241e9905515360a7457e87cb103e1e1c3388cf90cda092c30380070c9606f4046904d0e3e017c10f8c0b02e51e2608e9381059e2a7c2fd896f062e1b6454d40a981521e2208ec11d137d23660d189d2823b524c1ad8c81023a23642fd896f03461b644ee411d859e13642fd811c938715c44e14531834614c25d7c1a313892cb61d49124905320a4a434aeb95d6446258bc17308d2144257cc5fb0ca52baea458670957703049f049c1876e0d744e0802924d527061ae83b705821d844e088a123360092558caeb15b12aa6046817a94032c849d98a1093c316044f049c1830e2aea4d7d35b250a519c9f8814683b315bc2c9405780ae35040ec49a58af611c44d24669852a0a442f8832a80f70794043807a8ccf19a43328667202919a680f8669202d25fe7f384db1df925ae55484fe85130eb41444653862e26444b581a913160f34114884f0fa215bc329496b835241ac2b78987075a44444c091190fde41741b7898903ae1cb44bf904f13711b162cc85950d89056e0ad8d8c90cb0eb44b5443d8dbe15fc90c4317862e04764d78991023a10f2298c9dd162a272a08ec47b023a0d6c226853110ca32040d189c09387068c4ee486583461e22298c44d08f604742a7938126b6027c87f853110ca2a6c54f8afd25b914c623d811d26b6027c83c8531270211341d683d320aa0a744e1936d175d270e226847b0b022a6c57e87cb103e347485849c1938a4db44ed4789938a27744ec83cd0f1121969b68a1911b6287221ec9af1322219421e473d8e7a1cb2432c44d10ca28440d189d127024d6c53f809f123f239453e4865a50a247ca4981a310ca277248fd285292611341e9891f20aa28044df84b9053a001c43bc60b034627144e9862910ed26fe0d189da8d9700440bd443d935e2644888844d17120eb42c08569087a066404f86cb22ee23944dcc1a912e5239611382a111ca1cb2365c1a9131110f621e89b70ae216040d486cb22ed26de0d4898a935f164c0d689af14b626444db8a65089a43ba4dbd3a327022e222a9c5530a9a274a4dad0ff216126be83592852745266e97b9288932f29740eb8a5a9323287c4b7cb2d12de26444bc49958aa2200a4c8c3ad129a4a144c84369889a0da41b64991929a289c51481d7145d094683c8533022a060c1ad83ad079e0b041f7825124d525e60d68a2292df2cb45189381129b068c4e3494b88e215ec5be491f87a61c8c4be4687875e1a1a48bc681059924569d5821891eb16548704881814a028c558487f842a0fd243ac6a510e91e2615087888fff0d0c98047b18c5221fa36cc6a50db11ea61a0847c8e0b1a9438247898ae2193431592e08db31934382447d8d5211f216ec03b232d08f615f83a10f5608f43c982dc847b1b643d487ab0f3e417411e41318262507a3a3cdbf02ae3b0220cc04b08311c6e5938fd68d571aac3f293d88ddf05ec17881748dcf15ec3e485068d5715cc355461986f21c6a26fc8811f090dae36d905b0f121e7c1b5870687470d943a343978f424dec22b4321a5ae2132181c57b12c101161df856b26920112175c6a5258a4942162c17309e205f2155c3c715f1030e39780c284e30e8ca094259844a501413841f385564d5208bc34511e9043e0878117004903b62b5907901871e6c8f08bca80b726140f9897f00b645d412c898101860b144c4862701da4afc5f442c5a2ea0ecc5e9862526722fa2061c25900b645d439389890c4e2fa42fd80c312d9096602d9175131606e439289890c4e1ec4076405b80b625fa11fc33f1c41016e5f792bb2526016c25e800705d608fc003804d058908fe11f89890aea1594257886325764a4c0c186dd17a6183c65e84e704b20fd45999351239643749b0893b0a0d08fe2b284bd113a4aec949804307623fbca338121047e26fc4db8645132e102c7f9423f8aea12bc2b281830dba2f4c11f84e709690bae00392bb25261c9c0268989058b010c04f83b103060c0c19089b505d60b12190c4fd0c4e261a181c303136a264430582ad0752341a181c40b09fa245c313899485d70f44850822b25a904262b986a509be430c964405b80b625fa061c55512ee029434986ef214e0fda02dc05b22ea24541b68109018503b632280c112de390a061c91500b603b4061854b131626044c4851f07a6176434586270c961a8c373883d0e7e4c6419c83f507e20a741cb911681db0db48ba810901d90b161b3899a821315cc4c085550d4a2624313868b0dce20dc82d87e124a22ea426f897512f2049c2d540ed8e4a262a02dc56500b6030e2bb86190b21016e4c389150aca4a4c95d88630aee0b1402183b10306030c15c805b01da0f44850822b02122d3a076c2b906da218c95d80f912961a94076903f0d7e0284313898881db0ae495d9293141e231c07684bd252d03b62c78734818724542b292932576218c2bb82c504b2098c1b680f91296010c1d881830d4a030c1e890a101da048449283210ffe0bac982923117ba039c66440ed927e293a061c91506da218c95d80f912961a942b292930aee0b1412c8263018603b481f86bf097a163c00392c11f420a9c4cd40ed8aee4a4c95d8043076215940c1812101de03b449f8549072a11dc1e783e3115e18fa162c36d01f2252c02183b1030619148189467012a025c09082c50606)) (q (ReplayFast.packedGroup 6 0xec40f68a1d06de286c031878683db030c2b891190fda416c2e1909f140d07665d7800f818607b41d8800f058a2a1c54482ad0e7a0764305936d14d612e453b42c583da030c9bf810d216a047402283b1001e28f41d0936b14520c8c1138a87055a169454583cd0b8619345f3884d14ee1e2c3a080b504fe19bc04181d511cd07b600788d883af0ec42b493b7217e065c057810d115502a623c90b0801f030c0f683b10152003c08e864908361a2c0eb849707820db4286835f011a427c2418de5145e0b140708788892f030c0f6841b023a1a2c2a6800f0762075c05486490c5214c428685eb204203e43228497249914c61b6856f1005075e52181d7097228ea20dc0a9023a192406181ed0762003c54d8a450d220d7c84f8a31044e106c298836d0a1a3f1c19f8ad114a914c61d0854d0ade111c2c180f90fde49343c0856911fe29fa20dc5810e523b9c2d842c5a76e42fc057808a83db02a4007854d018604743659493137e0ab400e864b100617ac1af808d0ade270c07c836d058a2152054c00f01860474054937f01f20dbc0f68531153a1a4420d8a5306aa111c0da850d02722aa2298c11d0186003c05481ed07420dbc9bf80f90766153422381b50a1a14c42b88b1522321fb482d85c306be023484f817b02722882298c50d216a027c1d9835f011a427c0bd8a3307fe2cec54041ed86de0ecc523857122321fb482d909f175502a6a4980c3001e0ecc0d181ed138e02a4191c3d30e464c22054c1a3015212e44e841ed8cb615340d189dd0ae2446429887ed20b61f842d5812702724e144ea400f800e047400780c3106a16040f683230ab203e49268569098115661e9869106be2f9414e844706da17ac54d860b0b5244642918cc30fb61f5c3a088270ab117ae38c86028b531fcc3f887410e7e156633788730d9d111e2a6856f0ab10c8e1d885810e523b9c2d884c100c7180c2b4852300c6065a0f6ca4514860ab4305873c801f030c41a937f01f20474022854d001e07b422385710b061fbc19187d7126606d2223c0c326fe043485a854d076203e404f8447023a07b4022866d016a1a442b58183009a2a74156860b06be16a41ff930d064644642b6852308e2330c2a487db0fae138c3a088270cde24bc325833f2722295c038c07106650c8e2a683b126fe03e485a809f088e19b434887ef0fe21f5c39f85eb09860c8a2d4c54d036a51f42ac4323a6fe043485a93ad076202bc05a83ff0dce2c541af909f01060c8c52981e9043e0ccc2f988c486470c8c2d48a210d464e7a373ca9d0c161b9a0f6d37f01f242d404f8447021a15345218a4714760ab4305857106462c5405a8aeb0b06264451a86250fe207b41aa813512261cfc19986850d4616a2373c6cf0d4610d43734835800e20d42a681a313b627641568876906b001c061800f018604740d188350a9a27744ec8571064614c42c189c702721fb482d85aa906b1534a3e81a30b0627544ee89d913921fc435286911319003e0078962899f133c85f481f903e468c12194a2903f3cfc57d8f9a859b04cc09c82cc8f973d647ef92571df91b2e0d189c88d1f1b2c0be466d950229f4191909f144d0c8e2b883228b632a7c54485b114a90f062b7860283b3427c51440c3878206b40618a6503b2296c316811d0b0219244aa8834818707640d693a3023a15ac1df90b526fe03e48188097132a025404f8a5b030616040618a3714c60e8431582ad16761f2c511881f07b219b43478a02932b296c2a78995146e297c2ac8a5c932b15bc52f48538c5a214a48fc13920e920d632287312081111e2a7840b0a521fbc2c185250a46111a294c7a10fae14a226ec4dd0fbd15662ac89328fbf0f0c9f147b18c522e3a3a2ca4712662a2a349c35716ed134e2388ae083b307641e0c1ad14190a6e14d80b483b306b49d185690306047451b8a63078229940ec8a230f62239448f809f087a4914261806314b907660d68a63078229941568551003a192c9d184d308e215442b48693021a065c1bf88030ada25840ec469388e20ab42a8801d0c964edc05a82f9272207644ca44d3a76e15a4922819927c204341bb837b004a0a6e17c829a878306b408e8a3727461b749bf90b5008a0efc52e80f9021a02d434982bb08e22f0441a8a49057e15341d0849b12621a1426987df0e8a0f02349d3a3216a4dfc08681ad14ba047436e8a63146e11c45e090b526fe043405a8a5d0a9a03e41df84b90936001c498868509a61f5c41386929783130c262927d0af6164a349c6910c1624bc3678339067e1a8c1688a4889af1a4c972913d09ad2eae5218a470b7a2642116c13904592cb6091818524550aae1cc82aa95f30f34302406381f2018a4f8c6b706750c5e348831686770d5c9b442ab86760aaa4f0c6a50d5227c218bc33f2565047608e854d062e25be0d48980862f04742a590790aa5047608e831720d51e1e3c38a1a8e5b1a945d54317823a0b3c3968317274615bc9c0896e8e5b047439693a327022782396c72d2702047448f857112df06b45328a0d165a297248fc1ad14cd1cb69d1811d823a0b3c57c401d8752007208ec72d022a064c04f9285023a0eb42fd896f0f131e1c9b6891e8f0f286450981d714211cb65d7811d059e524c39688410fa217ec18b856f0b05047608e9285270229fc50d81150326) (q (ReplayFast.packedGroup 6 0x1eac3eb87450aaa12ec5404085801e04741ee80850e06240a042c00f023a2a5408b87ad0e7e0214528831715090216007811d152a2a6408b87ad0e7e1eac3eb878107320f742bf81350576285c11388ff150a29ec00782cf008a0f5c1a283bf0dba1a4497f86d70d46181c305871f06ae29bc1638085044504d600783d70bbe29ec542855525fe24cc35180f90269047616584bb04920b2c08e800f145a003c1e68569249a03e485f809f209e15cc5428a95142e0a9c2e186910c0a0e8442482eb0a4222343d242cb84920b2c18e8a31023a0924165831d257603e41e68a7f17e62a2218ec2cf0e4e0762165c00f023a2a5c0078a2d001e4dfc07c83cd14f62fcc5424249849212ec0d14249823a0b3c0d1824916ba1c0c5b284bd16a62274205872b0c9225547fb4285902239f2124d37f01f20922128c92728f1092652d8a5d1446155457c411d823a092412884bb02c509461d8832305950926007811d049212ec5b74249823a092400784bb16e1092600788c114c107669bf810d275a2f2c2b592ed0eb6241465e83f4834b2f2c3cd85cf0ad6060c2bc93a51f5a1a7c1249121094606920d6c00f033d0476167811d03b206b412882cb173109460078251120a2e4a0d6c28503590b2e0078863152d0a16167937f01f20944482800f17422e2c5838ae70aaa0e8411388ff0f061f6449942518e4603b20ecc11d0576497c16781d90c8a2d74566885312aa2cf20ecca6703461c8407641a3801e298200ec00f16c22d945b384bd083a00745a6411d823a068c0d6c1a910c62a7a0d4c00f152d068e9bf930702c61c9c1424163801e2a6208eca65001e0b3c20e8a6114ce12f452c801d8aee12f42b5937f03061c8460b87790f3605b49d29289116a510419b400f835a068c0079111023a06a40b186e5076200742c08729267106a60b1811d001e06a40ec8569249a0ec43f3831d08e20b2c12881b4859707642b4924d01f216a409d896e84a315ec090868312c107662d4801d03b21b0c2a88b4682c741ac007c11d02c60944007801d059617f41a786cb13ba16bc4e542cb929a00744ee800f0dca11341b685510db2524a128c163023a1b943008163023a003c82786e5089a0db42b78551003a0b2c5408a770782160c51d87ed04a20d9a165c01d05962a2c51488db150d0d9e82d8b9c8597003c372836882c704749d186e5001e11341b6856f0aa200740b18a5d0782160c28287ed20b652020b1c00f209e1f7c5318a5b06ce25e208ec7e1023a26fc0d48989001e413c2268b83036a29943008a9b0db228c208ec7e10fde0474888800f2926058c97a894c82c7003c22689d50c9a154c382411d8fde1f84165854f023a15c40b181a90a9e04744bb937f01f206d4223896e8ae315c41e8854f023a15ac9bf818307661b745f58395282a22122b8c1a90ae2229c4ba85bd109e1f4488c896e8a9f060c24e844d036a413c0d488a7166e25d4326854f0e090b2e9bf90b5001e043449282cb07a208ac85082b5260a05bc068873485974dfc165938101f2003c22681b50ae2007449585830fda416c5d59251088e28a23f7d3a320d64dfc07c800f2702413c007844d13291f8e3f18825104e416c3c9934b0e111f8600e8a9f0fc200744ee47e1803a1f840da81d9059626da3f0c1a9003a262c9bf80f9270200745458447148d1f7e00e8a668f130ecc07d47878dba2df23afc47122f91cf61548ae88e330134618465b88da1462282c22b0776060c2828a37022a0d44935802916b11806007801d1735141615a83ee876b0d1c17541638ace1b744a5401d82c600740d685810f2e04748359381209e0ed4531899714c9058e0b1801d035a28da1b7c2f906dd11ce0c18567243e41ec21e4457868228d21b7d21f0cbe1412192c2a9055e2862165d04f001d058e0b1801d2745058e0d68163077e15ac0cb80f9003a41ac52e800f089a111c2c9429b855e0aa456e413588ae04c61ab8131124a04d49cf41d9971211340074163803a058c0ec82cf074a06b422685930ade15444aa933683b306b400e8a6482c7003c835801d803a0dbc22682b5075e487c32f82cb11320e3c0b188e8803b00740d4800f023a25da00ec36f0cb606a41b7801d03b24bd400741d99712262419281d906d900761b783d30dbe0b2c00788a7222226241d88569217e1f9c2a88197013e26e434682ad27be0074112864b149e0a6a165c3af07a6180432f889908e60b2a1b7c71906de1c6471691108e3306a438c844d06da15bc39e831d131215445a389768e7b23cc38cc00f0e3225d4007898912e6261c472936d013e42fc59b4719801e4442282c1630a091be62bd89410cba25aa373c5f706651b0e2b785711375096e4f0825a8cdb51cc94b46539ed23d642218da881ef1f2407b80248c070de4a4145eb8d4a1aa459c45b18816001a2d5c9cf26fd16a618e8976887f41743af83ab17ea0634312809f240d0f2621f8b0107922ce22d2c73f235d135e2ab84d680af00b402b45598e0621d22a6c55711f50b162ab932882c7058c1624531a9262a5224bc3990fbd106e08a89c0871315cc9c241178732045a192c9b100b50c76167865281eb03d448b42cb85660c72147c28f05950b161c4832483db116c37c41d98ade2d1a061c6c30141018ea2d8006801f003c509800f023a28240618a1903b2) (ReplayFast.packedGroup 6 0x20c43c987af0ee621a4510401d8776413c4548565032e03e400e8aed16222c3c5898b19054e2fe200ec955209e1b4441387d720ba24dc13d8b530caa0072068c1370f6d011e00b81b5010a070409b83bb0aca065c3b1850b03061b740d2863325de0fe4263804704a24d8493685e6808f005c0da850b038204dc2b283bb209e1d8c02383f90a7e10d497784bd0d620fec8c4939100ce018a042c2eb001e240c00b81b5010a15ac11583bb03060f64474941b243e280c33f86b308ee2ef40db4085810a068c82780d0810b02140078902810b003c516800f03460a8c9bf80f9216a0b2c0988a85010a29420d9c907098104c600b81b50d6e0f5c09840d1801e43a45208a2d152e222c53d408587321a4426e4017810a034400b83b7213d034606880852706005c0d4841b063903469c08085802e4dac04284bb01a208f4163831706520d3c52381b314890d3e042856509b2060c36e83bf26fe42d42ce9031021a4fc404b85770a924ec42658ea50b3219e48df85e68653034451b4317858e0214068823d034a0bb45228a09147628f451c82d1814e13f20a2c14516362c4458c8aad161e0ab444442c7847a034404285650776065c07c8351146e291c51d8a3d14720f1c205855510890aae157873c84f724dc972942716c508f625e808483ef2dcc566862b16b90346068936b002d034616380d1047a0b4413d82af03ed09ee155827b15150b46529836914ad0b1e11e80d10bd6299c52e832914910a6e5298abd055a18a447b883f0e8219c430584bd166108f604281a501a20b1c1688017068a1a3418b834f06ce0a6c529823d15b90d9e3468345055e2934509823d878608f218bc5650f5204ec3398a5301f220fc8d881970f0a027c1dd8cd714150b4604280d1034a0b1c52e83a5259220f439f831714910b1e5328a8915360abc52a827b862e4c6c24b40d184f60d9c06886e50c921cac1a2868d0da509ee042836701a21b94324872b12aa0e942b282c714ce298c52e8a0d0d4a04ec2ab92c9055a18a441480f9107e3b7c8d887850f9d07de5438407153903461688367010a03440fb8a1b04f62a7a1b4c2af0c190b461b48367010a29940fbd0b5008a005c26c876106ae0dbc05a808311420b440fb869286df005c3b083bf0dba0f542b284d903062fac81888c9012e132c48c4369810a034600b81c101a217921b3c36f06ce02140d286490d1a0d141ab83691fad0dbe53180170d420d9c34683a5010a06942b2864914ba04ec96480f9107e46c40cb8785013e0eec50682ad0c522f6c1b44367802e1a841b38085034a0d143248a890d220da61ab858f1f8d0d9e04281a514c90d460428017069f13640c183bb03820c9c474801506dd0216165801726d60212194c33f0d2215cc9734117840a1ca408b937e847b0e941f088670a4208f2185c00f14f50aa6154862d014e0c2c3044323801e285a042c085001e1b9438e42eb8e6206b2042c0850346003c2b98659150902160078ba3010a2a6400782eb152e005c1ec84d926fe11cc08b42eb801e2a5c022801709b2487c357857f0ad6060c3b083570996152423c84770a720ca41fd8b76810b003c54c800f010a2a5c00b8bb90b56487a042cb6d002f021400b9383143e076600b808505d6076495d80f910c64e0c52383cd080628f20ecc085002e4e0c52282eb03b2005c3078bd3270619da0ecc01727060bac393904f03b10bae1a78017270602140d28a4505d60c8a0d9c1b314790d3e00b808506460d3c00b9383010a28245238a3d0976290c9e38a3a869f005c04285650776065c07c904f078a4e0c51d8a47147a155442284bd16ad0c8e9c18a3685d70bac25d8a3b26da2822175c56527060eec0cb80f9147a19cc89e854c802f003c04282eb0dca005c02a431d839e0c8c0d14017802e073e0078a84802f021426c8017039e0b2c08a831d064626bc0d1884306b62c5a175c00f05d5073e00b808503060b2c1db811524b60d44935928526b6073c5db4017810a0c7400b832311c6068a191c00f14a2436c23e431d801e0214175c2cb27022a5a00bc3bb03060b2c08a935b002e0d4412a926a8597003c520427b855218320cfcb810c52189c569411d867e09ea08bd0b5077e15ac0c18894810b04742b2819f010a12f41a2868d05962a1c5148a6b1222045a165c3450d1a0b2c33983c5163a20f42d28a2485970d141ee813b101203e44ab925e8493003c5a1419f810a04741248a232576067c5144249823a021416592bb10c603e41758249257603e44318085063a15cc2e1813b10921f54509431d82762a2a124d2bb01f2218c042824905d72a7454383cd080509268278085257603e41d282490ae60f3430e840314ed092695d80f9074a04ec12442cb823a021453182cb141a089c153868d188212ec52d42cb8aca0b1e1dd8197033e2972124c2a710c62e14683860b097a2de20cfc0f9027504760078a2d001e0214372819f00aa1cc41e98a85027603e4926856914f623749b68a16810b04740428a30823b047404281a915360d1408b87ad0e7e2a2434886d70c1612f45394085823a0b3c0428135034a28cc2b986591451069639081a4826b003c5164085823a0214151860c810b0474042937f021a03e49d683bf251e0f74151813517961e6ca2483451f0e1d6c7d14135859e1c845458a9d022e)))) (q (q (ReplayFast.packedGroup 6 0x70400b81b5113a011428585750aca1644026801b03061cac5688287034a042c14180f7802e06d42ba850b003605d408980f682174a3c085837b0cbe4de207bc183031e03da0d2c72b07b2042a0cfc1eb141506460fb829b10be067a099c1b31611042e15d8734811736d406d8e6c808b007425d801d26fe01140b5815f03220efc85a8565002e06d40c185750dba006c9d6910f0a92131c3b8850b034a16442ce9031012a022c128808d0df212a427c937f01f206cc58486f103e604cc003810b14a6182c7e0834508ad04ce155813283e707e40f981fb2216199c11741f383f2001c0f9822f94a62c64353833f1f9107ce3058fc11ed23c141838a4883671a1440e8be32035042e1a086a71f91022e00d8017036a00742ba850b26fe01140af816b0b3a42d49d686dd077e06942b28183221e064411785e7097a06cc312809f01f2022c00386a309f212dc325810b03e6290c50c9355150d07ce67c881520b607cc1e3870683e7287454581f3148d042e531860b19f2406440b8a5d0f42042a117c01b002e06d400e85750a164dfc022815f02d6167485a93ad0dba06940c88565097a06cc2c886f10d0a060c88780f901161a8c27c84b70c9608bc12783c70e0e212442687d70e82001c93a8a870caa29f2127ca9d000e182c93a88190e7e1b3a117ca5914c6296c506860b0c5640520fcc25f16e906ce14e940b24bd022e19d81b2808b005c0da8183003a15d42b286dd003642d49d6910f0a92131c1df804507f61a7c2f3849b03b612f4462404583f2070400e90b50aca0efc00d8017036a01142f3849b0aea142c0ed859d0c4a022c19c81830dba4eb48878549098e1dc49bf80f9034a0d5c35e874f133208bc5298007049e2cbc5cb869104c908be5a288210f5e16dc1f08399141107e60e0801d216a15941df801b002e06d402285e7093615d428581db0b3a189404581830dba4eb48878549098e1dc404f81a506ae1af412a874f000e33e430588170f4207e452e810b8d22042c58841f99bda036c74c4045803a4dfc0458161077e42d42b28017036a060c2ba86dd00364eb48878549098e1dc407c80450a1606942c886850de24e9434f85b303820d5c35e896b09561d3c25d81f9045e294c003824f04cb0e6c26e8b2e845f001c3058ddf01b63a32099c39b026507e611781f904aa001c30586531e0a406c79e90151bbe099413dc62b14b5097e5b38b5f16aa2b3c205862b1fc108be117825594a62dd45a8824f8d4e379c80d84431fcd08be003860b1f31070625e801c8267295c26e8a46811700741df90b50aca005c0da81830aea1b7400d93ad221e152426387710a1605ec13d84f500c5007600d8017036a007404581910382085c0078649164e08bc10a8b0d1f6e04e409980e50a72502c0498e448383007404587310323005c0da937f02da057c1fd808d04a9022e0d687310116007485a801b0322244c462849b03b5064600e808b274a2312045c01d07f60efc2b58017036a14340458bcb274a3eb4163408b8e5e005c0da850d26fe00741fd90b5003615f40c889130116058421781c11226123c12f41c192260efc2b5859d24222a82045c017036a14349bf810d275a42d40bd808b07fe216404b9211216106462868fad0d3e10a449e40ed830606449f8917f017e250404b84f8803b06b43988017036a060c2b583bf26fe00740b7816101da2f2c3cd93a51f5a173c12740ed8e5e003c9bf801d02d605bc151831b002e06d42be84c114de005c0da83fd28b5007600d801d26fa03b200ec72f001e4dfc00e815f02da04349d6801b216a0efc2b58017036a060c0418025012e025456f82e30516070458642e387b227c453c428ba4be0aec7be428782f60a0e0038c3128b5007600b81b500364dfc08682a30e5e01141df86dd030615f410f801d05760a0c14381e305162b22163c125127a1a7a151c017036a14349bf90b50546005c0da808d04f742d49d6937f021a022c04b850d0ad61b740c1817b094e09ea151c16b085a09ee242846e849f04941278ae084ab23148568982845f003c324871a83831cbc35b89f124be06ce15d910a8267003c82140f7a8ce02fc068c0951521007610c87cd0445006e00e8017036a006c285930f038101ee086813302e9011e1dd825d124a09a200dc01b003a005c0da88dd06be4bec98783d30906249485a87288037005c0da80470a1a007446788dd11620d7c97d838107a64d8406880f7003601ea068c047003a23741e988b126c24bec1af8017036a143400a807a810b039c06f8d6a80f71ca485a89130c7242b41714047803a011c202904f002e06d485a937f021a06cc492404791c6007604281c1064e005400e82f9003a08ac0428017036a15d42b2850b0b2207041dd804700f6013400b81b5026e00540c1872b20ce0344548407b826e10c403d4047803a021400b81b50a16070409b81a5086a179437c401d810a011c2b28017036a15d4285859103821cac06885750aca142c2c8872b0dbe1c0c1dd8649032e03e43b181c1026e413c0c184bd25de0fe445486a30e221acc38789cf0a7e29e4117939104c249b412a875d0bb60ce4303801d026228f413d82a30d161b42151caf1164a2ca458f82a317f109ee413883120ba1ebc522839f0ce621a45774131826208f6348868d151104c61cc86d1104e) (ReplayFast.packedGroup 6 0x156c9a044dd974a26aa257c22326620862253c1511afd123e2cc889e891b1a343488b9485470a8c15541918322385a151c2a30c52290a242c56108e22462240d35b0089097e05380a304bd0f0611c83c088fb17a48fd447782963b1a23ac15702a23ac2239cd830296364a22bcdf50cc637ea226c5191f8d111e348834707961a9c3ff88a3104e146c3f444438c6e18c20bcc739082e01040bc44418d1a3eaa21acf611ee2136c77444318ac62f12180ce9f0602174429e4427884e1d2217cc2f9045110be262888e885315e43e0441b89920482205c7252239101e2ba850b119910160f8863487ff080c33443fd9eb23f8c13e8e7c87af2bdc6d743c59b5e3e442208f98874715642f58b6a86cf0d0c35383cb0d161ffc89683a310490be63f28388843f0c8c0d493c3043e4efc18542cd876624c210fc3a92786087c94291770c52092c3c2883f0dda155c0e7421f87520c7417c824b0aae29c2076d05f17e902d615b80ed026901c636e8183216a4eb4887856b0af615249bf810d270226d424d80b507fe244c987939106ce138c03840ed856e03b410f9293138e06e45198bd30c1e173c39383b3078a0ae42bb84bb097a233432181db144a4a242d3819d12ea142c4378a2b0d4a182c81b421f81da2f4c30785cf0572126c616821f0c8503b607682b71461087e2bb88cd08ee169c2b18bd307661b740c192931fde1524a3388ad096903b615c82b7140e15dc07683c50c521b9415c821f07624a4c95d8565095e12ec3228fef27e23a84a1080db1be9087e07683c505720adc25d86290dca19140608e4313be289a076c3c50c521b9415c82b7097619140768a27014e163c71b40ed89760a7415b82b9078a0f941f583e90dca191410f800f0aee18a409783a90182519c95d85652062005c83c84bd0226025c04a836d009a142c1ca927d0d02249c166891f03f60ccc076864b222e41842ab8b02843f18a409783a902920f5c060946727e243fc95d85652062010c04b809502420bcc5138577222e341c3258607127e12dc28e90cf097a4a5c10f43d7a5260f5a1fcc5a724c22a321ebc19d138d0f562ca93d4878b0adc51743c390363aa445b415b82b63bda1e0c6ff014627fa1dbcab1076e18ac3d843b796462e321cfc9e30c5227f21cdcafd142218a453f439996f629f21b7c9e5140a27ea1b4c12914a50d9e2a38fad10d500ee01e803b03250d463a3815d02b235fa0d1d04f22dd04560d1811506820b1a08ad16b0346045400e81a1068a095208ac3390f2e0b0400b8115076e4e040da926b05fa04e419981f502e507460e885d4866f0cdc003434f92260efc93790b480b71554240400f801e016a02ac00f00a90cee007861e8653003c5934327801e1e5218ec00f15c50c6e0079356862f003c4c2430d801e264a181c00f13390be60078b7e85c7003c4d941af801e06ba168c00f11710b1e0078a508587003c54a42ab801e2ad2154c00f13450a8e0078b2a8537003c4d4428b801e26f2143c00f15810a0e0078ad484cb003c56d425f801e27e212ac00f13d909460078ae6849f257c20b4243957242b211ec50f02f508be4ee81a114cd08b639592bb0e5107e62f284b1286507de049942483e708aca1d909683d7159483c804483831a9c305866a836712ec39c40b78dc21b8c0db40b180da10e2045c1b305720d7c86a92fb07a60e041c1808b26061ca2045d2f521aa0e1c1c183d325f6523415c83af0e52022c0f580b115560234041917f0982123424c830308e902c61d782b9291a43541e992f507064bec394808b03d606941af80b1285e13042868ab702f902c686a838325ea52341af82b9075e02dc058909303821f240bd93a50a1a2a4a0f5c1a50a6204d415382490d7e07ac31e826b03e636dc06d8e6f095612547ca8f8d097230a20f9c08d041e44c400341eb8a6204d4153932f1cde036c8d08db68117069497d90d507a61ca429892f5026a0a9c1c1948d06be0ae41d7920704d21bc435a81cb0116092435f8fb51f0a387c36680e11f4e083c6db408b86be022c260808d0a1a4d74536408ba292048c260850d20990216042808a83830d7c00a8083026e1d320d9c797034b006c00b835d0b3604540da82c326b60c9c1864191853a237c12082431c1d05162b28cf082173fa45ff902480f7003c4eb4045803a12ec022801d002e06d428585750aca164439581c100f6006c568810b041e085410b80890106120c012813124be03dc022801b0c8a19247d58f83034a0512098c3d90cbe04c20a2c0450036051400e8017036a142c2ba85650b221cac568864903223c9416a8f8282630be49d4410b81ee192408580070262294c53e8a9b14320d04154410b800e042c098c60b2031042e5ad8b6316e62b2c42982d080f7007425d807a81ef08f451e868b148901ee00b81b5003a142c08581c1008a15d42b285910e5608b4324804d00f6006c0c18fef113a19141bb84b1094a12ac38f8adf0d4613dc0ba817b01ee03e4089833905f2497c15d81911f3e216ca2d89510c0e04c41764191808a006c3228649003a25540a281911f55042e00e84bb008a007400b81b50a1615d42b285910036042c39581c10366084c39a41b3802e06d448f85bf030605ec0be81371862044c3e48479096e1c54891865f0b9a0aec84d8218834b0d14176410b803a)) (q (ReplayFast.packedGroup 6 0x365c0b88f19018a0454790423b818a3c840e28c4f1e3a3c6c3448f25110613b411d446586a61cba21fc4110a3108ee3638f26822b44ec3668f24818b045411d8583087e365c10b8f1904760454236815302b23b84759806901d600f494b8529018908ee21f8d9708ca3c6c0b68eb302ce3b8407481711e320524236823b1e3a080c78a882b101e1dd479387550be623449448f24822b10fc6cb854f02ce3b8410b8f1904063c5408a830723fa0b1a2a7c43f0cb6365a22acf191d663c9417f82d901460aaa21fc23b1e3a119c6148f1b2516038470644118b1e3ca2207c7b5081d08ee2558e5723563b8422a84a91e46104410b820308b201b478c8f1509b2482c11d441181b6365a008ceb300223b821d4c3dd13a207ac0d3800e85070a0c1ee81a70342003c0f589c482373bdc7de84db1f91011e01e80eb00d2057c023811a84973c240a88de6847f104480042258aca08920ecc19d13a106362b281d90319089600b818da5f206d2052c18d142615bc52e82251512029454342258ade29740c68a13039e0ae460683af05c229345458a87044a26041af81a5213e43544e98a290702157c72e823f109228f45d6843e844b2a1c2b78a5d031a284c15c83af05c229341a1859b0ade29740c68a13039e0ae437283af05c2293495d8571209e03e45148a770bf6156c51e80f7264106360e7818d044a2a249b684bb14ed08962b78a5d039e2f4c31281b915161c9c1d9818d053e4cec5438b9f149906362b78a5d039e28a405a83d1031a14ac544418d950e1b942b78a5d14520f4405a81cf055a06344e992bb25260ec4021809f17ca415c84f845f01ee048466293df044a293a0c6c629055a0ea4372856f14ba28a41e880b50abe1f74051819d107e21044c087850e8641541af824b031a28f407b82d50a9d15be1ee81cf0342274c0f5856e8b3706744e94571839e218c949904f1516027c4528a76814b073c2b181b917a61c9c30a8a8b0c4a4afc53b8a29003e027c05290bd13a515be0d389808aaf0eac1d489c4878316c400383c10f891046208902a8aa327340528a5a8a9b16c47f4447d8342296a23ac1a114b911264bf8fda887701143cb440f8876103a003c449000d103620680068847108c00344218842001a147c2b3051d0fce1f98ffa86431bfc190447388ea11ca217c3c7085d07862f781e088c3118488341c199ea070217cc3590b3504c61e382f88017002c098405d80ba11f20ecc27303b10f2674883c8893b13dc33e41bd837a51aa1b5c3cd06d50cc60c1849c851f0f6414740b7816e0cc20f0c0650eb20782294c565236200f483b43d78b9610621e2c00707ae441c1e24521a09e003a274c4e90a4239541838e788a430c2429044e99c96399216dca4305b62b2a0ddc1bb218d0afe164859326ca0db2138c1a11692274200ec2cb058e058c397808b06460e8420188250efe0b1c0b186a705960cfc161808b0646007447f830b039e12e4348941d000d0076165872f01160c8c3c882c7067e0afc1138135016a0f440e7827100f600745f2440387961a9c82d91c306210fce78284db20350f0e11583af07a20e5203fc07f000d0f062aa8528873312ec1f9436388061534345855706c61f64988439187360e621c4c39107120444161439183560baa1c4c323035616a43cb81a906164db42d2434f9ef6037c739432187822b62174c8810add0b960ac81531d59056e0be8893001d053e0ad814f0785087e07780f303e305d42a8415b9216056a0a7c14f02aa35f20dec5630355027629f84c9013a009207ec0fd01fe2aca0a1c143224d06ae0d5916b22de17ec9bf8183035a1b740f883e305ca06f20f8c2c302224dfc1dc81f107020ba499283ec83e342d416181ad0e461b740f8862f07064c0c08841f1830606b41f28261022106f6178834e835707a49c087970a7a0d6c2d28c81053e058c0d582c7058619340d682c9037a2ea20d5d3810f2e0d6c64081630a7a1694113829f03d2219416482c324a21a942b9864d10960c8486081d5039e06ac093838883d34e041dc86dd2532087c2d481350f2e32040b18571058204e481f8865110e06ac0fd81e9072207c448f802505f613a4271818708f21bcc2a445718a7a0a7c16382c30c9a39740dec84d0e8249d42b881bc8b530d6c3cb421f84e61e5c102c35b0b49070685e8044822304442fd813482230c8c08882c706b2089c15081cf0b4e07040d483a90c52155c53a41c1839e4e04640831702c60d0c9e381c1037b3024185411186460a841398183069a04440de8029043e147485a926d28dd04461e783b1030614c416082fb10ca40fc2fd88b10d0a02d419182c3044e081428e85a727be06a439190b524c20254931859f0c42044497981e92722484c31a45a7813e42fc28245a5816a1eec09a459d868e1a942b987e28b030f2c2c0459b85720724a4845838976003a2c0c3430d4e1ffc45188270a364d4a2bed02d203a1b1c81745718c5624d22b7cb2113d115667c48e63103e2a9c7cd4553964227dc0518ad28aa321e4007401d86be0d7400e454f847218a415690d88a7b0c8c045916e87ef01ec1fb81ce86231a9c1e586db067e0afc82d8799023a1e7c3838311026a02d411293728a630eb45d84321879a0c84386448d891a290a290c30f1c99097e590825f05051416053830a89fb) (q (ReplayFast.packedGroup 6 0xb2c47b832286230b3405a831118060c5c85f90b506164db40d44317835a0fac1f282cd016a089c161829d00f645bc21b83a7035209340d587230efe058c00e864d06d50c460d683eb07ca02d411382c3053a18a431581a9061606ac39190b50596058c19383a10c9a12e46fe866f102a0c44169c36b058d064619182ad03220ffc1668e1b0c560c5c18542cd8146169c03d419186460ab40c881a90c5211041918191035218a41d086850dd220fc3c282d3013e22f416642d386460ab40c881a90c52100c70d827f814612020c8c40306460ab41d9893104fe0b3c23884b9216e46e45dd876f03220b54008427f835a1c8c0b18403076624c419182cf055a027c1668273044e0c6c32682d30b8621343c5874104fe0754a0486070cdd0b4e23881630db6159c167851b0ae60afc2468ae1030632a4169807a891b46242e484b91bfa3e92201c323055a06b418585050c56386c166801f26da058c39181a887ff0b3c19182ad035a0f8c1a983170616030431581170e4606a422f8440862f0d7c18b8353058e06b41f383a1055a0ffc22f87230806058a1ffc931035218a422042cd86460ab409a83d1016a0b3c2468f7f067e0b1c5f280c107fe3eac34682cd0351123609a83d1016a0c8c31481a907660fb21ffd41707a2078c2d19409043217241ff8be505b9120685f807a88f306ac16583a10807100c3c887f50149116e7c78f97185236e222ac5091bfa1b5221fc583062d10de05182a0884f160c161441189c637ca16cce511c9e30a46ad42a1844e0a8447e42439b5e30a47c4423d9f323e2447c8f9084470ddc8ff41938242064a089ce951ca6136c741409393ea16c44f940759cfa3a0c47c8e8c809312a414a403f87520454024803f25764a4c00b810d0226024c455403f809200fc1d4829d06be0fd4393872501ca045403a808d041e090c16c81ef2156389c71c86c91c7507be82a81d3933651a203ac04906be04543478194809300fc14e835f01ca037c08a8e010092080c0bd817d00ea03ac02193ab07a217ec5f28122809300fc1d4829d06be0fd439280df00920ec495d93830226006c84f9389043202340af824309d2294c15682a71545012608a83a9053a037c072835f1c02074c046904d047a086402480eb097e104406041d3807e0ea406f829d022a0d7c1fa872504861c9c73a8e950d92266c749403f875200fc14e835f07ea0454469822303de0884041808d075e069486a838301ca074c25d8029053a2bfc06f80e51c0250942c3858d08f2152474680df1cfa23e47418ba721e9074e1d782d909762bfc25580d39c6a026e71788f91c6100fe14e81ef007e0f4484f837b17e20a4a01fc35f053a07bc1108083044600a41d483f50e4e1c9446980df022a00fc0bb81d30bae026c9e690f48137034c04d85770d32163489041d38266461c35f84f70b0e16344cf80d2807f0d7c14e81ef0442023411183a901ca037c08a8c13007e52ac8c382d90956460c7128e2311f238a201fc22318260d7c14e81ef007e0ea41fa8725022a4e0c0e98ab9026507be111835f075204540fa817b02fa01d402481ef07624e0c00d909f11ea074a0f7c35f022a088c0fa817b02fa03ac02481ef0823072409141ef86be04541d4822303ea05ec03a817d00920a741fa8725182604cc55c81ef0bf6074a111c3a9053a0d7c1fa87270e4a039408a822304360224046841107a217ec84f81e717ca0dec2138ab9239a480c07b843705b238e221bc0df053a4af42548436884f0ea4208835f053a04542138132886f3a1c74c88f91cfd08fe16b823e884f17ec1af83f50e4e1922208c3a9053a0d7c1fa872723c64ee497b835f022a04ca207d2f70265045608a850f0a1a005c16182ad0a79045608a83a981160c8c15682c2802f005c0da42d980ce0b7497a917e822b033c14e835f0b1e0fd2062c0c514c5033e06780450a160ea407280e70b1e355c0f5825b01ce0a7478784bb04da4cbc2d882d90d421afc08a8dce8753037c073858f1add0bce6f990ac85b30d5c0f193af12ca17cc2f88646808b1e5c0d2804504d74a141c440cf819e0b64044808308764a6404580250f2e0e24057848084bb097413542d98a22033e067858f03d6096c06f84bb23d609b42d88e8084db11f41d48a5a84b711d44e940cf82e2020c285825b0b1e1a8407281eb019e12ec29c81f70d7e0454723425ba29232440698479009a15dc2c4858f0a92132c82886790b321684309858a84ab48cc276423ba03623e47f341b185e6048a0cac0e701ca354a0bfc48d055e25520b6c6a90d4a2d2a08ac3a30342096a062c1a113b101660d885e900ba185c3ba877d02fe49ea008cf1f018a3c8408a8469089e116c6cb8f1d1e3601640088149084e10da008c11508d2365c2278f1d00b2116c78d80c51e42004401785b9086e003c3a5847b081d004607080db02ae054470680111cad04b625f800e822b104411d8f1b022a124c24a826d1c1a124421f80c51e4204b478e81c51b2e05c40b6913b1e323acc0ca8f2505fe115416c8254825b045411d8f1b092a383409680e11b2d04b663a823b1e3604542458491121204b45df80c5008201b4608423b887e03147908c4f11f2365c78e81710a9d045621f823b1b2e05c40628f21022a3c6c47c8f1d0a9f48cc8b344ed977e0cca08ac43f0476) (ReplayFast.packedGroup 6 0x35e401382cf1b1205bc8c040cf81ce0122016c035042e172c6e88fdd0b8e172c01a8ff3006a17342e58f350b8e172c024803500c200b433a876720da193c64e8e8109623fd2030c2011eb63d7c10082171b4a3d642c782c30cca3d7425880dd1cbd00d602482010b8e184401a8c29048601847b180cf1eca12c406e8e60819f1994161858f1ecd01861218611006a30a402485cd0b8e0184067858f201e193c3ba8769048d033e1218611009203a41af80ce80c300d43088c290092173425880610eea1da415f82b101ba396215fc0350c2230a402485c701ba3a12123cf3b05624032030c4b10c2200d4614804900c212c406e8e8a80c3090c01a8611185201242cc858f04ea091c03085ed108e39440b480e884eb45cc3878464848f037474442438c2200d461480490402085c2e685c70b32091c7b08f3705621d9c836864f1ffe40142588e8304ea32d418285ed22e6400a01ac0490402085c2e685c70b3200d46cd8da71baa0cec15840e98c22146201ac0350402085c308824301d236a40b78519042e08042c78dac848700d410b85cd0c221d9c1218d9d02de0c5c28c42438092085c2e386110b6600e460e82b1038e4a9c11c8de1059e35540b7851902ff010c25d8b6881d3184410b80490b9641b48ed83050bde32d403291c122560b640a684d90a2a269c6b240358092080410b85cd0b8e172430880e9006e00d415f8dd91b5637c433a80d9229a1d9c6b5906d238212c46fb40e99af635d46b98d7f00ca00e433a80d90ece356483691c10962360201ac0490402085c2e685cb0c2213341b5824302920d5c0bf82d91b5236540b4803501d236120bfc35d06be012410b85cd0c221d9c3d980c70b82367423d84c10b12163c487817e85b317bc032906d2256476c8e08cb5029a13646f982d90962378c6fc8169061e364216ccd651ada05a418782d886d7012410082170b9a171c2cc8d9b1b4e3754063833b8ece41b440583271bae12c46b18275196a0c142f68ddb22e63772193c6650c2e09dc2f486508487133401b80490402085c2e685b30486104c3d987b920da1cec0638d9500ca17bc65a91c11aba12c46cf42438c2211ec2608243042e17346ce83178b1e368a121c47b0c2213040248201042e17342e380c70ece41b48958243048e36a412080652382269c18b42438402085c308858f0a2a13646d6814d80ca10aa027c4cd029a013a024c2130402085c2e58611009212ac121832708b60cec1af8518867712c425285cb0b8e172439883fb05be13041bb837b077a42dc149939c864f18442e582170426012425582430b1e116a121c2431f2101262e682130022080410b85cb0b8e172430885b300920d7c19d860f064e12ec2c4858f10a20e447c58db1185204bc65f83111f250cee024835f0426080410b85cb0b8e172430881ad07ce0b7c3948299026a14647318daf1f1212a46148f9085bf24c42604049809206b413cc73107f61e5a024c213042e172c308833b0b1e116c19d82010426172c2c7804904f20b7c7c74279897612a413c8a268677173410980110402085c2e585c70b9218442d983279f3e3d3c7cd8daf1f1200bc6148f91063f39a402c84a91f390c5e6b28da91b3a52a46e942df8956084c10b82df0b121cd216fc2010c22103423d82170b9a171c2e485b305be0c5a18dc5591c310c5e30885b104b50b7e25484ab009a060c0f5800f05be0c46273851485bf01fc6d48de11bc635946f280591b390b4e2c688ba848f091c6f042d18e42496215fcf3918523682141c28315890af6285891e84531a9411492c30d9d0a7e80a8ffd038a3782143cdf5201a30a47f9427b94a62b0c59f8629157d09966f082599fc2313c80a4251941a09ec531424d9bc209267f0824798523ff2119c5a10b2a076c0dd422781d62fda0b6c16d124106fe1b789c50c560e7a0dbc1b702ae052c6c741b7894e3aba07fc0ff0202272207ec0fd138906be1a683ad0582512c85681fd0c69062676981591f85060677e81531f71047608e84750a9a11f208ec9d30a9a2742065cc291b85032609a80c9016a032c1df82e08197244c3cd80cb07a206ac3cd89130e464d8416186850ad61b740c1937f022e2e1c55780f901de0474156875f04920cec779411d850e0994186858104a1032e1e8872303560fbc00b8be526fe4d8408b816f02c2043440988ee819306ac064801b22d503260d5801b230a244c1df818304661b7405a83d1078619ec0e6831f176606da038c2c30646089c14f82cd0762008408881ad05960e840c88625049a1dfc3c2883f06d606a43918163023a0b84163402186460f74168829d016a0c5c16181ad04e6089c16686250c5218ac1f283e907d60c440d4830b03561c8c49882cb02c61a141d0864d05a606240c1937f01f201c401085c30196032442487810f2609641238373030206fc16f8737068e1d940d7425982c6170c426878b0c9a0c8c0d582cb07420c6c2b386dd044e09cc3d29089057a0b1c1ca83f924c209642cb859f09a61aea038c4711262159c0d5856d0ae60afc3c393a51f5a198403842d38646193436d83a1044e0c9c25c8dfd0cde20545c882d2862f06b41f583e506460b3405a82c3053a0dd4193831686eb0c8c113811105960e84126877f0f0a20fc1b581a90e46058c3268375023a149c169436b8222))))) (q (q (q (ReplayFast.packedGroup 6 0x184402680270b96171c2ca80fd025e09340c4817b001e054c03f8d8e831330c4a3a40fd8b92171c01a805709761c9416880b980be07ac007918f034e29943138a5a80bf09c413680c50c4e299202bc0270b9a171c2e486110982015c849833b05d5015e30884c100ae0b0c01a80270b92017c2b382eb07a603f482b832901723e7a07ec6110982017c2b3802105d5017e30884c100ae00d401385cd0b96171c2e4827907a611c424f857f009a017c021802120ae2f94596405f8e460b0c17f83290172017c10a925d02fa45ba05cc2ad07520aac22683470619017e17f80111f563e0c75d82a280af00d413c8723004e17342e585c70b921844260805f2742015c0c3838b03060df409782fb06760a8c05d80430652337462882d51909017e260872309320cec28c83a9004208047d588eb0645015e30884c1006a09e41e9804d004e17342e585c70b92165c21e93a100ae02e41d880fd24c20e540c4851917ca017c0fe89e68313005c28b40fd87a621b202bc6110982172c2e393a1006a10f413c80270b9a165419d947300ae197c90f82b70a6e104416e81e312c9015e2e385cd004e09e4308833b058601342e48057062e030e01081910595015e13c86110982172c2e393a10b9a009c19d8021006a15fc13c83d30b8e17340138611067651cc84d87230b92030c02b82190cda50840f7822d0595030e16182a70269015e1008f82806b0b7c0c485c90aee171c01a812f0c22009c2e685cb0b32163c25d805725764a4c1d88043019e443c05f93f105a6025407e818f05c2030a0c7c12f009a08541f2824d072a450c493891f083503f60c485c70b9a009c2c78035025e184402685c901f9015e2c781890b8e00d40978611009a009c2e685c900ae03f618b80c280af163c0c48035004e171c2e48057079e030a02bc4bb0b1e062401a80270b9a172c2e3861100ae033c1f680c1042a093425587bc80af12ec2c781890b92171c01a80270b9a0de41f483af01fa063c02b80c39572030a0c7c0270b8e17242ca85990d76030a07ec0c1001e207c08f80c11c6e03f445f82e8831300d401385c70b921cbc39581bd07f6179c1bc83770b1e12ec061848f1572015c007811f0311015e15e813904060cb201ac5c70b92184402b8034819f0ae496740578b1e0a0201ac5c70b92091416f84bb031e06f41fd85e708621c9c060803505d2015c10a8223019d015e25d803505d2184402b81fd09760ba40608195019f497c70c40578182009c2e68219057609cc11f85b30d92354c7088e151c76033c02b4195897603041bd837721ce06541e24223842a080c111423f8182172471c403586f60ddc2e585c90c2208fc10a81fd057609ec01a84ab13d508fe2e485cd06f60ddc2e5861104ba08fc92f90e7006a09ee348825a84bb17242e682030446497c11fc01105ae3e7a111c37b06ee088c149422d9d7600420c7c2df0976091401385cd0b8e1724395818f05fe056c11682ed042a08fc13d80c10d5a50bc1d7825c84f72b1c1c8423f81120d1c007418f85be0b640c78043047e1cac15c834e847f2b1c1a7418f8e560b7c25d8577048a184401385cd0b8e17242ca859906d6234c15f82ed031e03bc07582d3094220cc16486bb047e1e720c7c0270b9a165409181212526063c41c801b27e2427c870827b04310dae15c8390862f435c28e42df8b8e17243088280848b171c2e48611048a0a06394872f07660b7a122c0270b9a171c122872b0676091418b427b84060854013861125764a4c41c88b3288a2ae413d803f05010d3e25d839a8507129493442458976009c2e685cb07f61e8c21880c11f723cac713847f048a0a0a111c4b104450bb639582ed06770ae43c742d985b20b0c2c78611004e172c19d8215058612ec53e834f08fe0dac7be80df1ce90dae2298e26869f0d3c7bd845301ca388a19dc33b1b7601fc07080db084e388c3478e7286770b0c25d8a7d08fe36f403f80db084e39d43478e2685b3009c2e685cb0b92184416c821506760b0c2c7836f00fe0dac21384ab0d1e00d416b80e11c210dbe6ce82d71bc90dae1b582d701b6396a1b5c0db1d250cee01385cd0b8e172452181bd28d21cac8f782c3062f12ec1c842d9804e17342e385c905b218442e485cb0b9a0c5c19d836b05ae00440738d9c86d700d425580848677172c2e6831706760b5c0088f33068b0b0c25d8a7d08fe18442e680df1c22114c72d433b8b92173418b8f43040618442e485cb004e0c5c7f282c3097629f42d8847f05aa0b0c25d85c9067622cc75d8e0701be114c724433b868a0cfc5b191fd16810c5e2c782c285b3290c15fc1bd28d2415c39542758cca40a2123c3772599090e7df8f571e62036473d40c7818e32b2100c7310a3207bc19440e98b8e17248048c9b185237c2067c3051571031e01c883a80c336f47dc8c291f7901266149004806b3f948008c291bc9009e02480df006a009c25580490402085c2e685c701ce357c6ae8d6705621d9c40584a9064e35a201ac04901ce009c2558049042e172c06f8d60804f012410b85cb006a009c0738dc4804f00b42e58035042e033c013858f1b8d009e02485c70b96085c01a80cf1b9217346cc82410b9200b42cc80610b660b0c3328dcb04ea373c6e382171b9a17bc2588d61196a1dd43bd87690f7e031c89481c315ea) (ReplayFast.packedGroup 6 0x6c00f83990359007e00d856b07621bf436e8183035a4a4c95d886301d24eb465e83f50a564d441e7801e805f1fec06f8112803f15dc2c884bd24fe0c443ad851526c203bc283401b80360cc400d801f0ad61b741d893ad1fde070c4d2801680371c9c161802f0de206ac06187270036007a017c727003e0ec42b587010036007c2b583b1216a126c7f7401ba6fe06ac00d8a0e803f1b740c1801f122600bc054804707ca4dfc85a826104a62ccc2a340478e4e007c064811703560b2c39182c304e602a40dd89130d0a058c1da82370bbe19341a382a703b63e04858853f01b613049bf8db3041611a402385dc83b706ac8c48ae4822f1c9c39181ab0586007c0648273015206ec4898685054e15ac0c182cb02c619341da8237022e39ac8c484a315c1045e393872303560b0c00f80c9005e02a40dd82cb12261a140b183b5046e15ec32683470ad61b740c183eb0166285473b40a98e4e007c16181ab018500be39381ab0e46080200fc72703561c8c2b5801f002e022c0e0849b005e0ec40ed9031022e02a41e89198805f00bc00b4201811600841f7801c803f189439382c30e46070c2ef8163216a0cc4185809f003e46120f4c94303ca00920e1c43f0e4e1c8c0b18323004220e423c82c68377006c007801b034502be85f925d0fce02bc0759181004a04dc00b4179899220ca09cc02f0a1604e41ab82bd179e02240dd81e90b1a01340bc80fb07de40fc301812303861e320bcc13906ae00bc15e8089037607a4026858d0a1612ec9b38b050c8a06440bc81fb0666070c0fec391004d07a677383f503f618620ddc139032200bc0f581390a1612ec1ab817904b606ec7ef85b104d9070e25084f917ae52720ddc02f03d6066e6fe80c4832b16c40b9c47d13a100be017804482d30b2c08180a4805f05a401783ef00f6022c0ca81a906460b2c2af82cd0fa621043a183f682d306540b98357027205a40d6419583d210ec0ca8789008905ce0228355079e05cc1d983ed008a0656045802082e705cc43d805482e701140458021065219241d4804506aa0f3c09c8db502e60ca432483a901160fb446580e11c3906461ab8011022905be7f2900111f240620b4c72903f625a208ac04f0dce184a027c011215900be81f8044805b3774112802d1fba3c3c0708e32805b1624627802f005a401c7df8011215a184c80985a10bee3d9c8f287750ed204540708f971c6608246168f3b037649cc97b9010805b05bc76781691e06313c803820d1e7600b41ae804f0c264e94808418f9f7e003c0c6c15d02b2054c6ee8ecf11663c0a0c0c09f04fd05fe7e68fbb11f23efa0a6cf9711f23e3a065cfbf01963eea07ec72703d503a69c1801a81bb054c6de40d9a52e066a063c8f903010116022916a8173004489140658e4a489a02ec58f004d016615c80c080af0eb41ac91ef039251a422580ce806b0ae401040279fc2405447c8ffc8023171c2e68027002200d444885c700ae017402c80110b9217340138035035a12ec2cb859507ea523c10a80b5056e1984032800f06a2047c0bf929280cb06b40c680c100ca0c8472140658182019452182e90c9a38f2032cfd105ae3d2202bc0110b92009c01a81ad0976171c37d805680bb0044013803507ea00d42e480110b8e1bec0d684bb06d6016400885c9004e00d42e386110b2e16541fa821503fa02d415b80e91ee61984255903904fa3a7202cc011006a42942e480270b96171c308805910fe0a1a02cc6fb035a12ec02bc36b07e900d601a8611002217342e585c70b92015c7f990411e9200e4939876720da016475084ab09620a1c806903d042a080c7d792911eed016602c8faf00ba0a1c80682031eee17bc65a405d895240f402e8f77040603746fa4059842a07f41438f770952017481e4057802206b425d85c70b92496405c40358c22013400880270b9a172c2e385c90b663f5c7988fbb1fa200e401a8f87042a07f46e18f5718523efc25584a91cf601647ea403599ca3cc41588767101600d41018dc318523efc7e584a909422efc7ea94a10cca0b0a01acf57064e3f5425484b10485004602b858f0b92171c2e585cd004e03f406c8203042a16cc01a80111f363e7c7c48f4f007249cc3b3906d225601947c884ab063d01962ca859900ca476c0a69157060a13643608fa0806b18442e485c70b961734013803500ae03f406c8203042a12ec2c68725009a16cc1008195018e3f947998fe11eb20b5c12083df0bde070c16d87670cca41b465a8284818f17242e385cd004e00d402b872501fa085430885cb01b201342c684bb040608040ca818f0322407c7b58f3f204209dc0634195832a3ff2100c57f095612a4250845900da0a649de925f09f2091c38f41959e6e40041ef824105ae0b6c3328fff0e1e1b2480141918b92171c2e585cd004e00d402b80fd01b2080c10a8725031e06440ca8f410cca0d120cac0650b2a1664158876720da44ac8e091db22ae053418291d5204d06467b78f171eda0b5c120866507be0b6a0c7c70f0962197c92f8239031e0644a548f6f0d923dc20c8ce950d923a4a0c7cf430d923d1206cc203042a3f0c7958fb91efa3d54158876710160c9c7e284a909623ef406c8e7481fb015c25d858d0c22013401385cb0b2a03f46de8cd100c206240bd885d001d03f602b84bb0b1a)) (q (ReplayFast.packedGroup 6 0x8ac4a182b301661424236864106c2164c10d80290192033e00e80e90a4103260458121149e0f6405640b3803a0acc4a180e9077608ac2b29499011e0a54148806d0166065a05bc64102fd02ce00e8015010e07e400f80e921f619041b0865d20ce01140bf40a9803a07e400f80e90c8200740748943015201a425e808e81530074054894301d2111420d808a815300744a180e9127200740fc80e9003e0d8400e894301d2007c0fc82b3015212f4a4c40a9803a164c0748141023615dc2b281830ba60a5436286570cba128c05b408b803a0eec98f4087803a07e4074808b016602a4043929b01d64dfa054c01d128e03a428480a9011d021e00e83bb084a02cc1598575128e03a4043882f293220cc5e4893a810f251c043801d01d22514216817881670074074801f06c2190434e800f077610942c982b3015b1afc0a080ad1df23e145da82af06d102b60a083a302da13741578eec8117007407481f9003e0d841dd856501160acc10c819904ce163c3cd408b803a022c07481f9003e0d84320869d001e0eec2128565016602b45e2894305660864064801d0aea03a41dd91810dd6099c489936112b9032600e81790242053a059c59302821afc08d40ad883a018a045c01d097a022a054c015170d022e00e80e903f2007c1b086410d3a003c36e856503060c4403f8dbc810b30c48c5406388de018a03dc763003901c66e381511df9018642e8dbc803f22c400f405581ee4b7a00fc01d07a20ad42959293015a428495d83bb0456007c02a81ff03d2293c22f80f717b1015600e8863209e4aec07c83d1056a14ac850833900aa03a42c18bed113212cc03081b500e229540548a3480e3007443192bb17da226482784b300c206d432580e901f20f4415a852b21420ce402a85830d560292030c01d01d215940c18575016624fc2a44055953e291c54084fd14ad0116008861280430f3c82c80fa803b011402a80d1008a0154045802100aa0074022878900e100760228055035a01c43918061059e0072038c04500aa022c03880c104be0ea4322831d0042386a038c04500aa01c403d82c706aa0f3c042407b80aa018416781ad060a0072038c045035a1c8c038807b00c20b3c16381a9039e05a442f407180aa01141aa83d3035a1c8c03d808b058601c40108ca702690216022805501160084317405580aa10fa038c08b064606a40c082a080c3018437282eb0596015403880850bf60c0a042c07100aa021418682cb00c20b0c21b811100f5021602a80710346003a038c2cb00c20b0c045826b00f6081421b832280c30b2c0d581a880ab0b0c8b4806103561fdc02a8733022101868b4814922de00d40308839058d01868b481ad00c21c8c0d482cb067a0292030c14922de06b4397801b0e5100d6042803500e2160c00d806125764a4c431804707620ae4067933b06a6032406e80e7231612ec9f840dd8b1e0372073c5151b19033e05a82b906da050406780e702520da452b819f11d9039e6c9858f1b19033e15c80c880c30ae401a808500e24a4c03080c989765112030c03500c201c42c1856525764a4c02382b90aea010c88780c90b220fac06e8d8c819315d42c78be1019225841ac81208193364c0a98dc280c300d4042807125764a4c0218565008e006c0c188b30572032415c85750b220fac88782d309ea1274787806300c2379c4cd86c91bc9032695d92930aea010c2b2818309ca46041ac80c9070e15141698a688193060c88784ea815f04a452b8a5506c62932042c4bd006901c601a92bb2526010c1d8818301d208949c18017021a443c25e806f8aea0f9428582d3027229e404a88aa808f01f400f8071002e10fc04280c9015e224c42e918b00de011a064c071002e20e40a080cf06b2032400f801b08be0ca408940cf810a01c400b885d087d0326038801702a210fa042c01f00e2005c28940718192007c042807103261462038c085003e17ec064807d0a1a119c8c2889700e10216067801f00fa006c1948649010a007c01a40cf803e058400d83b1019e045c07383d1056e0fb419c816305360a2c00782a924ba03e416282e282c7055c16581a9058e0b1405240e7822e033c073801f02c245c40b1904f0572003c0ab8151141e3a9a067c01f019e064e942808b0711033e1ac801f0762064c82782b9039247bc1fa80cf125a51a20c9c5fb00e246120b0c3b102c1058e9ff9149032643fc507925c8193007c1d880c902c300d417040c9803e006c064904f03ae12e403f828b061a11c485f85690af6126c24a82c3009a18a44b084cf049103261d88117001e01fc0b0816301923fbc29785dd2352256ca2b416382c2007c08b800f00fe06b4216857b00fa06ec39a895b02c506ee00d84ff00ae02ca0b1c00f0762060c0ad819710f20f8c2998af32429058600f8117001e02d4057827310ba45c40234117803e0346045936b00e204d2057c3eb0359007e03e92bb0186160c112858f003e02bc1f18161002e159411285870b1e4aec086938301d24a4c1d88183097612f4818804d01a102be061858300fa005c2b282250b1e007c01f858725264aec02180e9221e4e0c1d8818302f61f240578095097a01341698c3114f20f941e2411381ce3bc2064c07d0e69030e25e807e81530e94346859c808f036c0ae8e74803f005c1aa91e88037) (q (ReplayFast.packedGroup 6 0x32e10985950116053c07880b7042a105404492f701961b2481640c38186085415c812304320f54126808b0721048e15c8215018617cc0eb8089029e022c1008a8306da093435283b6818716541098215226e05f205acbc307ae021a044c5f3042a020e0418de6810f084c0ad4083a00630a47f3859501161052040cfc111f23ee2015c25b018a37f40b78ed1099a3f7a012c00b003b023404480118116105a005c011011a02240b1800b042207ec04084a9004a0ae405a84ab011612840158183019e08940d681c109060ec400e402b818200ac6fe8a8714fa2c84133402b9ed2405c13e8e8c804b022c108802b01f2058c0f58087011a020c044807d004a039c08e409d84b603140b98dfd0b623f7a012c4ab094205b40788961004a061c13082470576027412d80c502e6027c059cdfd0781020600580110116020404ac08d02c605b410082b90c8a07f2015c08d0112058c0b681770f9213d4061804d04bd002e008808d0272020c0b18281001600ac0f5816b174e13ec0bb808b09420d740ff80b3030a05b4091925f071e02520c2d361033219220b5c08b02da058c005802b03d6023404184a902720224061835d03fe082c47080f50a86132425580b304fe06641ed89490182497c09191e10635048e4b3825a8187058c0f5808d011205dc3e4818709ea05b42508095848e0472015c08d02c60d7c1fa88d302ee039c38c400b805614bc26384f3001605b40b1820101e205ac04681390866025413c8699213e471204ac16302d604ca005c08902da00ac2a0853f0a5e058c0f58b2d01e213cc264854302c607ac0448083004a057c0b5808d095204e404584330956002c39580c3016608c414b81f511ae0252061d3b907b60bdc0e882350361002e012816300164f7451f81228057057c0b5808d010604e4044816d02c61404015808b0942030c1428025021e06144b08247016e0fd413fc17304b616c413f4285811a04e40af816302da140401580c30942022c0b58187048e0fd408e412387064f440d2915102450a060088163011a08f409c803f01030044046816303d6066c7fd4011802202340b186130bea3f6c04680110c2617d402785f102c6094c0af8203042e083c10a8f911ec23ef479b8ecd1ffe400c438906f010106560ca825a84ff192407b8fe484f717d4022427985ea1bd2138d439060e0c24784426d9d9a3b2447c8ed084d723e480e42678b6238ba130c2b3157502560fd81f5147e02549f0425f815a061c84a425d82da01140278b0a84a7011402789828127096c04985b108f9092627d8132812b030404a905280df17fc207401d80de0072016c02d003903f607e801c80cb019400e405f80be0072123c2d30039017602e801c844b089400e424588aa0072121c7a300390906214801c847f14a400e4237890a0072116c40b00390866203801c841b4be400e4145828a00720d9c1b3003907ae0f5801c8413200400e420588a60072100c8cd003907ce385801c83d3109400e41e7913600720f2c5e70039078e460801c83b71de400e41d78bb200720e7cc0d0039070e95d801c8377183c00e41b9a94200720d6d383003906ae9ba801c83532f4c00e41a3a52600720cfd2ed0039066660b801c8327241400e4181837200720bcc51f003905b62ba801c82d3161400e41638a1600720b0c5090039053e2bb801c826b143c00e412d8e42007208bc7270039044e392801c822312fc00e410d897a0072078c591003903a62c7801c81cf163400e40dd8b120072068c5870039033e2b2801c816f158c00e40ad8ac20072054cf89189e36ba045c4bb003901560ab8de0805300742a085330a760e4c2a280550051021e00e853b072615142a08533005101860ce81be80ab0154030804d003a163c2878469097e003c08f8be102ae315a030c01d00aa163c1c3804d0a1e25f48af4055803a01549c18533032e0134096801d0b1e1b74026846908ce2f840a8815d18e2339c971834b23ee354202ac01d0b1e08942998199032e010c36e88c72302508402684bf0c92015400740298b2212f4169401f803a00a40f282b303c6250c00f80e9077608ac0c1864106c2021c04580cf00c214fc2a08395051a248c26480a880c3007400f82b3010e033c074802903c60d840f381e5128602b435f8ab900c211742849203008a163c05b4061803a00a41dd808703c6007c15981e5019e02b435f857501d2159403093eb09fd018600e80870052078c35f801f019e03a41b08641128613ec00e80e912720182056c01d01d20d8432083bb0aca4fac00e8565030602a42ba85010a0e142402684e6811700740748943077608ac1c0838d169e022a054c0ad0b25021e00e83bb0aca065c00e808703060eec47483d90af2109436f802903ca0acc0f1822b149e273c49281f32211021e00e8183077623a42bc802903c60a3c69589cf221100a600e80e90a42007407481f9003e0d840548029010e2a3c4d69242810f007407481f9003e0d8432080a90052021c1dd81830e5615e4474806101ea05040788c4d21bd032652d862714c5030e00e856503062f32059c4a9123502a600e80e9209e003c01481f9003e19041b080a90b2605040618d87034e2ed2054c01d01d207e400f83610c82413c0078029010e1424324807f01ee3702014c01d015207e400f80e90776) (ReplayFast.packedGroup 6 0x256014806f06aa00fc0544089879e0cbc1bc8ee680df04340a78201003a00a40448bbf00de03c41f5817d02f603ac90d807728ea051c2d085950c6a1a6c099406f803a053c10080290952039c0bc809502f601bca3a40958052053c100801d06b62434324857c81130074045802900c6022407382a5082a06cc0be83551be615f2044c08b0052018c0a7801d048203c41f5817d083246e424781328053030c04a8355005200842fb810d008900a60148088812b00a404a8089821a022402240958052022c086809481870434027402988a209ea00ec163003a043409c821904ba094c02284f501860d7c01481ef041e022c04ac03f078900a60b1801d021a097412984f5008a030c10c92f7027200a401f8f9e8053086407b401d805200740468138803b00a404a801d004a107c0b1810d007e08f204ac029004a107c045801d012900a61af818d005202b40c4820c8053058c0be817b026e0634087818700520434a298185005d06360b1817b02fa08640458649021a1ce412480628313022c0b1817d02f604dc0878187005204340c2d45300c6039c61840a3830a2c8405189fc830b2c8456b402986fe00a20b7c4c90a2905b647c8e80829b05347d4416b931e30e435d416984d63fa202dc5b100b5056e005859280972014025412f831a3efa06cc00f02fe063c0a98eff11f23c32067c0cf01b103ce1fa80ef83f603ba06cc1c30762231c06c40ef8c324cea070ca4b01e5036e5e38d19189e33b206ac0e900f1015602a80db01c20a7c0749033038a4032025c0dd02d21ce4025849509163d1c45d859901aa03bc0b184ca81c3038402a824d01d20a1a070c0db01c24a2c71b808b08c1036e02a80db049a04bc14f928b04262542097c05501b60a7c126808b07ae056a06dc0e91be9035602580ef20ee519202ac05504f6102413280d51bd603a404584a908ae29f42d88a8681ab313c06d84ab1d2d0156045805501aa34b467b85cb06e1035602a812f0942035444181b9220e405206ac05504f63faa02ac05501aa37220b2c08b05490486045921b0e7207c206acde102ca13bc06a8739036e049206ac16509c22f44097823680ab048402a80d502cb022c4414157829e128445d40d581aa13bc0458739036d015609080d501161ce402a8ed281ab055c7878e370956035474741578116049209fc92909950496007816311050486303825901d23fca079c0dd02d246b425091451175032e23191ea810b022ca22407b8476400a03ccff9202630a46ff407182b2054c7668c491e0100564b8801513dd014e7d182752049012605b8124805f37a480e8c4f1fd100b6016802f11f207146e8402f9bde30a47f6402b9fd201246f4401582522752006c0e90011002e00b80b4801300540068009022e2a0c022929d0c8a189425584a905722c142448053219e002c036821d044207c417383e304ad002e00680090942034431281170c8a0ae40298247150612ac2548489160a433c089841f008a2ffc21c80570056003c005863a8057130c8678e631466029450f8447144100560068009022e2a0c3228625009a039c0c482b900a5003600481171506044c94e864517fe011458286bd057208f4006850305920fcc22488f920063c0401f84dc801b00245ff811715060114089929d0c8a2c1435e86250572014c07380d100c60134034802b096a12b431f9199115e201c0b2814080132ffc0178bff01e6002403180150c8a003403d401581e62ffc004806303d642d4a22800d84c608140b5400981e607ac0068013002a002403b806d00f207c40679077024202fc1318f74801b24b40798183009a033c06884a10a922e9c0f5800f001a087c09f824b01e607ac00780cf03062ffc02680710196313c04240cb9bbe1b1c6f2400d92724a5c006823e8057039c0688625009a032c252802b0a9103ce5ff809c810f3e646d781c51f2100be079802f094a01142fa87f901d20344312802b048e014c065808927e6021a079c02f094a01142fa8a8301a2060c20e802b048d00be0228a830dee1bc408b80e9033217d43fc80b90b8e42b407380d1096e480447882c90106065c992802f11661cd204cc5ad224d021e10a8086810702d40b9825b0b623f9a015c0e90056171c85680b90ff201142d085f715063a940cc81170dee03cc26582530132079c0ab816d0105055e10a820f040a09a2079c00d01e6087c0779499042e05da015c0e90056191408b8063013a07aca2290b481eb497c15d823c805703a4031892d01ce034407a8a83022e1bdc0c285a100c614fc25b85f902ae132c28188b3032e00aa040c0811f79055e006801502ad03d60748063125a150c026816f0226045c582929d00ae1af407a83c323323a948a484cb23ae1c4c099416f81d2018c0b78185840a01ec04e416f81d2039c0b7809d030a098c29a418581d20b2403180e7013a07ac1dd80d9002a01a4828802e82df14fc06884b701d2018c07384c7099222d4395870f013a140c034895282d708f406f807482af023c0d2809c815302a47cc413f986204fa042c00f02a2055c7828ed12546018c03b80848197014c1598c90816b1a941174089818602242fb85f10116032c05a816b025a03f40b6c173045e031435286a704b616c47ac8fdb1fc619340f0416b842a022c54180b501860934091c1eb00bd)))) (q (q (ReplayFast.packedGroup 6 0x12c19b4037802e0374010804d0066011401b8337087e0544025cbdf0621010e0a88dee806f005c010802f809611cc21f402b861e136c0394017802e00bc80e802b1bd207140909004805705942be4017806e107c01580172106203200bc03704a6010c00b804f205d010e2c98039803a10fa01bc27b200900ce0458027821a00cc7868f0b004e3c0c47c81c5006d009e06e802118de31c40ab802709ce05bc03693b0806f3bfc8f58d92806700cc235821704f6011405c8059009e085477d83f51e0616542fb8f111e263bd41ef81151dd609dc2f5830903c100ce6c9810d1e16008413d800f1e0611cc61483d71dfd00c602194850175009e6c9810d189e3c2c77f8027011611cc09240278042113c0258c4f1dfd005e26d8f0a800b00840cc4003833a2772000c065005a018c03882110102000c1038063004a482403588b30422020400b80050002495c3e588f91ec1001678088f91df900063ba876900c6084404088b3002e0094904806b002600f4018809b154a009c00288f91eb23ccc0198001025500ce03180250ffa08e404240058b6a018c01292091fb63cdc01c800480631dd43b48063004a4824033807500a200c47ed8f370b7200cc002403181221ddc3a987750ed223e479985bb006244a411c80cd04e603d200bc063004a48240358f3d1ff63f7c7828f690b8a00e441587750ed200160e382cf118d000e04180710b2600b40318065000a3b447fd8fdf0846108401b8f3d05aa21c43b3876b0eda41b43a8875703f63da441581df1e0a0c140348143002e000c71a8147011650ba01bc20700c500160418071005a018c032808d00f63f6c0448f37223e0b543b3876b0eda41b43a88757012a3c04034809d1ec2178c001809b252e005c0cd4003806e062c08381050b62000c00281dd015609cc87c409d805a01940fd8062812b41b4031925703f63d82044c02d00c6081c032407b91f200b404680710b26018c032820703f63ccc0448f59223e0c1418483070ece01ec77e906d195a09cc0b48c8b07fa1c3c3114083805a018c032821101060202046cec911f23b32044c8f90bc2108c7998f59166a077a038c02d00c6019400e843f04220204038808382b209b2038c02d00ca018c00e8211010210fc45981531e0a031c038407d81d2008419b821102fe04bc0ac806f1166022c06c406f9d9623e476c4065847a03a40a6405d8b2606ec1b640558202040c4b6405381f2051201fc6a513b900b6010851480534fcc904402582be002a010c135004a00840748058804304d4012827b0116441c027802101aa00740b1815a804b008409a80248043059c010402582c600740f5819b01d2022c0ca8fed110603a404580dd003a07ac0168bff03da017c02a400b811a00a420f8025066a0084045800b00da450c00b801d0b26003400e80c5033600fc80a80b5025a048a014c029009e00a4010821704060074281859302360ccc10a87fb086a0f7c1388a488053002c010808b001a00748f5805d005203f404e4029803a048a010c0e900170434045800b0042032c112801d033606547f64021849e089400e811c8017008401486a1044a013c02280b9042a083c1018223052a07dc4a787f9003a164c11280c50016014c03780dd046500a60148021011a00742c9822500fa066c04580cb032a001c3e1905b1fda064402c83c9045e002c2b9870880b3013c05c8d3a8053067c010808d00b20cd40144059815a02348f5852d004200742c9822500b212a438b808280b3023405691eb004200742c9822500b100a6056808d23d6008400e8593044a00a402cc195089100a6056808d23d60084112805906ae00a202cc01d0042164c04680ad0a96089403e817701f2096c0628195098a13443ed87c71bfa001a014c01d05e60272010c163004a083420f8856803b00a41af801d022606ac032864901ee0ebc04586450722410200ec059160a007402c802906be008409a80e907ea02240fd808b0c8a0e4402a401d81160254010801d091e04d4027805900520d7c0b58391082a01540b3825500ba03ca04acb0500b300a400e80870d7e0164045806e80b30164010406f8c8a0e44050405981d24bea014c35f0052008409a801d0376016434a806e810f1cb443e406f8dba02dc08b83b307e20e1404381bb0352173c1fa82b900dd021e8a4814f050501be05b86dd029e022c32182330c3612d409f854880b3045c1af81bb0352173c1fa8fad0572022c321402987a200a408b92bf26c6022c0c940298116008409a92f50c8a0e4402a817101d25002010c243021a00840458058804300a410a802080b3007400b805914020ae40144059804201bc255801d002e00a402c91eb01a501be010801d002e00a402c808700de02c454182b900ee0ae45004087a3d60082037c07501ae034a01fcdfd203500a60458029003a00841af83f50592044c00b942f01820ebc07d86bf007e23543fd8459221500a61af83f5022e00a4006920700de01de1c88e3680df00741af83f50592044c08b801701460c842ab855306c648dc0844029811a0086010806f00520d5481f83ef02fa089c0bd402980ee04340378029003a2efc01f808680ef00a4037863a804301bc014801d00c602a406880e70116043425080db177e025445d817b043e486c03b8021028d02a6086806f07ea) (ReplayFast.packedGroup 6 0x20a003c0010006298c6fe897b00662d1433782510c9a0ef451181cd03ca4d3411582b30392072c071826f017a025c01740038072000600b8011001a004c0e18149033a45d44e58343002a0584052807f1bfa000400186a7048a20b43e380070b62022c0ec40019bfa01fc0068001022601646f740158022004c000800d029200540a0811308e5005e008800d0026070c000814910f2090c045813d002e28043228076802f005c15c800c802f0034009800110f2049c1218017039e004400680130386067400189cb13b60d9c0524017801a004c0e180110292000443c808b027a090c00d4011801a007481f80170022003200ec017001a0074008c353033a0294009801f1d7e00046bb807f02c200340e189c9006e1a4409d8ec313b600440c0803f1d89007e0068013038603fa00ec00d00260eb41a685310582007c014800c802f003419c801d002e009c014c11710c9009e160800d075a004c935801f85fa101200ec00d207e005e1a3800d0026070c015401380260294074810d003a005c0068013022e044c07c8149033a45d400189db1bfa1a2c0378581139500760068013006a000400e80e90e690076045800d0026005c08c81a3022e015c8bd4017801a005c023800d0026045c000864901ee03a46f2401b8c8a00040308950802f052408f40138292004c08f8013000200340a48047006a01ec6dc83d101be283c6b74013801a004c01a891c8027005c00d82f100ba00341a6801302924fcc87b8111004d006e00f82f7001a005c0a493f3231600a4018802d00360604033801524260072016c0170222004a014c00d0512000444b86870572245200fc00d002e004c0a481bb05f24fcc018918b0222006e0008a01072219147058d5502aa38aa009c02d0025005e00d82f1021a46e417b80130002007c34b84af001a006c08691b9002600040a48017134213bc0d78336803f000497b8045066e010c00b401b821a004c00681490036007c02780450bee18d44d08016803f162c278801680370d64006401380fe37a4000c10d000100469d2801a800300340a48013057208440fd8215003e0f3c00090fd066650dc04c8011005219249d281a90886064a014c13309de01f2000c01f0292004c103800d006a000435c80290a62006c0dd8053005706744e4401b8c923eb41d98117009100060158013042a0a74247833500360002015c00d003e05240098113045a0264015401f808200340a48013042a00d4108803b00da023c8d480290572015400b8dfd033a0b9404580e9003d01060068149007601b404791a9022e005a01dc00d002600d40a48215057219b4008808b001a0ae401a8a0100fa034a00dc08b2819005604380148027052400680410036070c0d1803b019e415c9048359002601ac02d821b0392022c05f405b841e074a020c00d00820ecc08b8149001a06748ba9339010237f44e382a71f510106006805300aa06744e483590f76010481f89c70006272c153864d06861a9c26f4055829245d2029c14900520294167834700aa1a443248ec3042e3b5c6fe9174803f06fc3228fc2801b069c006808b014a007c0ce89cd00a6299434580c9277620f43ec8a5b00ea135200fc08b014a00340d38a65146e296c080807509ad00661928088801b069c531808b14b602940468091001a2834053810d00fe37f402983c0801b04340d3808b0122023403880a5003e288c00c83b9001a51bc9a6401f94c6296c53382a70c9a043403f8dfd0b6219bc3d3800680330294038808d0122022c3cd8bcb0c4a1a1400c801f034e296c533855514920d0c35383cb0b021ffc45180f9104e14941cb401f97961a543cd85cf03060ee436e8b59003e019c1954019811a2f2c342879b0c4a0294038808b034e296c5318a2314ce0a9c00c85250a46043402d4071811a02441dc812d03b607cc0f4807112b201e2038c14914c629245118343054e01c2048c14922be069c0528a370202022c52d8a63216a027c086807f016502360a4915e81130ab45064085a2be008404980e70215020e0f286850d9d020610a82ee80f700d4866401f8306007a03cc3bf07ba00cc0ed812d03d207cc1a4807080eb04342d84005800a003a00fd081003d01ce093806480e31e6c85a937f289224047c3406f869a40fc0d78fc102a605740ac8f051bbe22cc768406381d2018a034cdfd0d9d019e05b8232803b0074430406580161bba028c573085d0136005909080970084826404380420382011c55f004501060899044807b002c0ba4037836a2752012c021004900ce00e81ea805f02dc5704027804e04a40ce89ca80570d4c0774025801605ea00ac025007200740a58015025206744e5801b015d00560da819d0029009600e81410d7e3c240748032802f00bc012802b002e00cc0a48037042200f40a4804100da4a5c0a58ebd01ca3822020c14b00de3b3a01ec211007a526449c814d0082037c0b68e9a8083037c7454037829200940158017006600dc01e893902a605fa01bc0370065009600b8033004a00bc10b803782a611da017c017001610fa012c017004a10fc00b8025042e085401e94990066054c7c380df1cf500ae00b80118082004200bc017004200bc00b8021087e00dc019804b008609ec02785f700f205446ee802b1b59012e00b80dd00420134019860702a2)) (q (ReplayFast.packedGroup 4 0x2c533800d021a00040018a63003225ec01980090c4a017c33283bd0fd6079442586850e7e01a2004c001000625ec019819b004202140cf80090142013c80a400d8002000c005897b00662734531800d00be2994086819b01d900360008003001625ec01985510042299c00380b7033e0034086819b002603041288e368027000c2c98a63077a0794342822900d20f341e588251446292482d87eb0c9650ca006c10d0011002e0008003000e164c0d0808b001e00cc010822f018a274418c82af1092212c306905d0e7e27245ea89db04b602dc1dc80510262067c20f812700160094032804d067206f418086d50c0e018a003c10d0002000c003808b001e00cc06282af045e0f1c0d089d1004204e40cd89cb06821b544128827105a20c43cc905d0e821ebc5ea8401092e0f844ed862513920d940de80730625001e0458001000625ec01989cd14ce298c0b985510aba043409c8dfd14920f2c00687090e0e149400886d5104e20b43d087411186121c53286250cca001a008c0010006298c6fe897b004200cc19c833f146e0654a298fdf009e3f9a006c001000625ec0198173139a00845318849109a41743a0882314ca02dc1068009000e0004001897b0042298c0198173139a212482e882314ca02dc106800910961cfc6fe8019077a) (q (ReplayFast.packedGroup 3 0x299435180c9104620dc42087990e86008c07c803d024e002c14e8019215e07e40ea8a49062a0ce4025801080170004001800514c6001c004820914ca25ec01989cd104620fc3a0810d168900260008003000a25ec01989cd14c6288c153808b14b6002453283ab001500260008003000a25ec0108199000d00160008005006610fa002c1a113b200144ed82af073a0024005cd07021a37f2004c1a10011001600281a10002001c004803303c6003a004c08b13a10016000800708f60012003c003000e0024019810d00161a9c3528593027229240d089ca8017000c0048033045d0026000843e800f022c00180070b26) (ReplayFast.packedGroup 1 0x1160004001800514c6296c4bd80330aa2001c00483d9139a0084104921f0cbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35138 : (runProg 6 (evenMask 217) (s35138,get4 s35138 0) p35138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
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
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h44 h60 h64 h72 h79 h80 h84 h103 h104 h106 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35138 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R Z7779 u44 44),(R u1 Z5 1)⟩,⟨(R u84 Z1024 84),(R Z5176 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6080,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6894 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4183,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1172,(R (R Z5284 u15 15) u79 79),Z1172,Z1172⟩,⟨(R Z1945 u40 40),Z6382,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2939 113),(R Z7136 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z475,(R Z4442 u106 106),Z475,Z475⟩,⟨Z1358,Z5541,Z1358,Z1358⟩,⟨Z2238,(R Z6568 u64 64),Z2238,Z2238⟩,⟨Z3209,(R Z7363 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5798 u106 106) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6760,Z2435,Z2435⟩,⟨Z3528,Z7639,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7824 u44 44),(R u65 Z31 65)⟩,⟨(R u84 Z1040 84),(R (R Z5223 u15 15) u79 79),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1773,Z6130,Z1773,Z1773⟩,⟨(R u113 Z2726 113),(R Z6981 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4213 u15 15) u79 79),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1205,Z5418,Z1205,Z1205⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6440,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7166 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z509 u106 106),Z4519,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1396,Z5619,Z1396,Z1396⟩,⟨(R u45 Z2301 45),(R Z6640 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3293,Z7506,Z3293,Z3293⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4980,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1505 29),(R Z5865 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3591,(R Z7671 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R Z7847 u64 64),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5242 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1828,Z6194,Z1828,Z1828⟩,⟨(R Z2782 u120 120),Z7029,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4238 u15 15) u79 79) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),Z6478,(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R Z3049 u124 124),Z7243,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z561 u79 79),Z4583,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u60 Z1420 60),(R (R Z5689 u106 106) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2323 109),(R Z6686 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z7548 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z904 u20 20),(R Z5053 u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,Z5992,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6836,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R Z7712 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,(R (R Z5263 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1858,Z6252,Z1858,Z1858⟩,⟨(R Z2835 u120 120),Z7098,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4334,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1333,(R Z5495 u120 120),Z1333,Z1333⟩,⟨Z2217,Z6525,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7308,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z594,(R Z4695 u120 120),Z594,Z594⟩,⟨(R Z1462 u124 124),(R Z5733 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2357 109),Z6738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R Z7598 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z962,Z5092,Z962,Z962⟩,⟨(R Z1628 u64 64),(R Z6028 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2578 49),(R Z6864 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3716,(R Z7749 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,Z7788,(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),(R (R Z5209 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,Z6090,Z1712,Z1712⟩,⟨(R u60 Z2639 60),(R Z6916 u64 64),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4198 u15 15) u79 79),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1180,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1180,Z1180⟩,⟨(R Z1950 u40 40),(R Z6400 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2952,Z7143,Z2952,Z2952⟩⟩,⟨⟨Z483,(R Z4454 u120 120),Z483,Z483⟩,⟨Z1369,Z5587,Z1369,Z1369⟩,⟨Z2273,Z6580,Z2273,Z2273⟩,⟨(R Z3234 u64 64),(R Z7381 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4935 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5809,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2472 104),Z6769,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3536,(R Z7645 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R Z7829 u44 44) u64 64),(R u1 Z36 1)⟩,⟨(R u29 Z1056 29),(R (R (R Z5228 u15 15) u79 79) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z6146,Z1789,Z1789⟩,⟨Z2749,Z6986,Z2749,Z2749⟩⟩,⟨⟨Z267,(R (R Z4218 u15 15) u79 79),Z267,Z267⟩,⟨(R u8 Z1215 8),Z5426,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6450,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u60 Z3009 60),Z7177,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z522,Z4535,Z522,Z522⟩,⟨Z1404,(R Z5636 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7511 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4997,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1509 29),Z5958,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z6811 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,(R Z7677 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R Z7852 u64 64),(R u65 Z69 65)⟩,⟨Z1117,(R (R Z5247 u15 15) u79 79),Z1117,Z1117⟩,⟨(R (R Z1844 u40 40) u44 44),Z6210,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2786 u120 120),Z7050,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4247 u15 15) u79 79),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6488,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3056 60),(R Z7250 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z565,(R Z4595 u106 106),Z565,Z565⟩,⟨(R u60 Z1432 60),Z5701,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2328 109),(R Z6700 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z7560 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z5060 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),(R Z6004 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6843,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3656,(R Z7716 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4122 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R (R Z5268 u15 15) u79 79),Z1142,Z1142⟩,⟨(R u104 Z1862 104),Z6280,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2853,(R Z7111 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),(R Z4354 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5505 u120 120),Z1343,Z1343⟩,⟨Z2221,Z6534,Z2221,Z2221⟩,⟨(R Z3180 u64 64),(R Z7325 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z601,(R Z4715 u120 120),Z601,Z601⟩,⟨(R u29 Z1471 29),(R Z5739 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2364 109),Z6744,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,(R Z7612 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u84 Z970 84),Z5118,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1647,Z6046,Z1647,Z1647⟩,⟨(R u49 Z2588 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3737,(R (R Z7753 u44 44) u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R Z7795 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z1032 84),(R (R Z5213 u15 15) u79 79),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1736,Z6102,Z1736,Z1736⟩,⟨(R u84 Z2670 84),(R Z6952 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4203 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,(R (R Z5301 u15 15) u79 79),Z1195,Z1195⟩,⟨(R u104 Z1961 104),Z6410,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u60 Z2962 60),(R Z7154 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨Z1382,Z5599,Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u124 124),Z6592,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3244,(R Z7394 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z715,(R Z4959 u106 106),Z715,Z715⟩,⟨(R u93 Z1497 93),(R Z5845 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2484 u80 80),Z6775,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3563,(R Z7653 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,Z7835,(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z6156,Z1800,Z1800⟩,⟨Z2768,(R Z7002 u44 44),Z2768,Z2768⟩⟩,⟨⟨Z283,(R (R (R Z4227 u15 15) u79 79) u106 106),Z283,Z283⟩,⟨(R Z1223 u20 20),Z5434,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6458,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3041,(R Z7187 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z541,(R Z4540 u120 120),Z541,Z541⟩,⟨Z1409,Z5653,Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6664,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7521 u64 64),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5027,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),Z6824,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨Z1122,(R (R Z5253 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u104 Z1850 104),Z6222,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2810 u39 39),Z7059,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4252 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1309,Z5464,Z1309,Z1309⟩,⟨(R Z2158 u44 44),(R Z6506 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7272 u44 44),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4608 u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1442,(R Z5713 u120 120),Z1442,Z1442⟩,⟨(R u45 Z2332 45),(R Z6712 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5064 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),Z6012,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3675,(R Z7726 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,(R (R (R Z5273 u15 15) u79 79) u120 120),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7117 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4364,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,Z5519,Z1349,Z1349⟩,⟨Z2225,Z6546,Z2225,Z2225⟩,⟨Z3195,Z7340,Z3195,Z3195⟩⟩,⟨⟨Z611,Z4915,Z611,Z611⟩,⟨(R u29 Z1477 29),Z5746,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),Z6748,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,(R Z7616 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1016 84),Z5137,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1655 u80 80),Z6058,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3760,Z7761,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R Z7820 u44 44),(R u65 Z27 65)⟩,⟨(R u84 Z1036 84),(R (R (R Z5218 u15 15) u79 79) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1761,Z6118,Z1761,Z1761⟩,⟨(R u113 Z2708 113),(R Z6975 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4208 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,(R (R Z5306 u15 15) u79 79),Z1199,Z1199⟩,⟨(R u104 Z1965 104),Z6428,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7160,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z502,Z4492,Z502,Z502⟩,⟨Z1390,(R Z5604 u120 120),Z1390,Z1390⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6630 u44 44),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3259,Z7501,Z3259,Z3259⟩⟩,⟨⟨(R Z721 u80 80),Z4968,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5852 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z7667 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,Z7843,(R u1 Z45 1)⟩,⟨Z1095,(R (R Z5237 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1815,Z6182,Z1815,Z1815⟩,⟨Z2778,(R Z7019 u44 44),Z2778,Z2778⟩⟩,⟨⟨Z293,(R (R Z4233 u15 15) u79 79),Z293,Z293⟩,⟨(R u84 Z1238 84),Z5441,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6470,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z3045,Z7233,Z3045,Z3045⟩⟩,⟨⟨Z548,Z4556,Z548,Z548⟩,⟨Z1413,Z5662,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6676,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z7536,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5041 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5984,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),(R Z6828 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R Z7690 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4055 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R (R Z5258 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1854,Z6238,Z1854,Z1854⟩,⟨(R u103 Z2830 103),Z7086,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u8 Z356 8),Z4319,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1323,Z5480,Z1323,Z1323⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7282 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4666 u106 106),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u84 Z1450 84),Z5719,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2336 45),Z6731,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R Z7590 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5069 u15 15) u79 79) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),Z6020,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3710,(R Z7732 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z5279 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6358,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2927 113),Z7126,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R Z4408 u120 120),Z459,Z459⟩,⟨Z1354,Z5527,Z1354,Z1354⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,⟨Z3205,Z7351,Z3205,Z3205⟩⟩,⟨⟨Z615,(R (R Z4925 u15 15) u79 79),Z615,Z615⟩,⟨(R u93 Z1485 93),(R Z5773 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),Z6754,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,(R Z7629 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z1020 84),Z5160,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6068,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z6879,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3765,(R Z7768 u64 64),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z7780 u44 44),(R u1 Z9 1)⟩,⟨(R u84 Z1025 84),Z5182,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6081,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6896,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4194 u15 15) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1175,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1175,Z1175⟩,⟨(R Z1946 u40 40),Z6386,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2942,(R Z7138 u44 44),Z2942,Z2942⟩⟩,⟨⟨Z478,(R Z4444 u106 106),Z478,Z478⟩,⟨Z1359,(R Z5552 u106 106),Z1359,Z1359⟩,⟨Z2239,(R Z6574 u44 44),Z2239,Z2239⟩,⟨Z3211,(R Z7369 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4931 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5800 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6763 u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3530,Z7640,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7825 u44 44),(R u65 Z32 65)⟩,⟨(R u84 Z1041 84),(R (R Z5224 u15 15) u79 79),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1774,Z6136,Z1774,Z1774⟩,⟨Z2731,Z6982,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4214 u15 15) u79 79),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1209 8),Z5419,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6444,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2999,(R Z7169 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z510 u106 106),Z4520,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1400,(R Z5621 u120 120),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6644 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3294,Z7508,Z3294,Z3294⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4986,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1506 29),Z5868,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R Z6805 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3594,(R (R Z7672 u44 44) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R Z7848 u64 64),(R u65 Z66 65)⟩,⟨Z1111,(R (R (R Z5243 u15 15) u79 79) u120 120),Z1111,Z1111⟩,⟨Z1834,Z6196,Z1834,Z1834⟩,⟨(R Z2783 u120 120),(R Z7030 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z298,(R (R (R Z4239 u15 15) u79 79) u120 120),Z298,Z298⟩,⟨(R u93 Z1286 93),Z5452,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z6482,Z2083,Z2083⟩,⟨(R Z3050 u124 124),Z7245,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z562,Z4584,Z562,Z562⟩,⟨(R u60 Z1423 60),Z5693,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2324 109),(R Z6688 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R Z7549 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R Z905 u20 20),Z5056,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1554 29),Z5994,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R Z6838 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3652,(R Z7713 u44 44),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4095 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R (R Z5264 u15 15) u79 79) u120 120),Z1137,Z1137⟩,⟨Z1859,Z6260,Z1859,Z1859⟩,⟨Z2841,(R Z7100 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z365 8),Z4336,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1335,(R Z5499 u120 120),Z1335,Z1335⟩,⟨Z2218,Z6528,Z2218,Z2218⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7313 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z595,Z4704,Z595,Z595⟩,⟨(R u29 Z1468 29),(R (R Z5734 u106 106) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6739,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,Z7600,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z967 84),Z5093,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1639,Z6030,Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R Z6865 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3719,(R Z7750 u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,Z7789,(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),(R (R Z5210 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1723,Z6094,Z1723,Z1723⟩,⟨(R u60 Z2645 60),Z6927,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z182,(R (R Z4199 u15 15) u79 79),Z182,Z182⟩,⟨Z1181,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1181,Z1181⟩,⟨(R u104 Z1951 104),Z6402,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z2958 60),(R Z7144 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z485,(R Z4456 u120 120),Z485,Z485⟩,⟨Z1370,Z5588,Z1370,Z1370⟩,⟨Z2275,Z6582,Z2275,Z2275⟩,⟨(R Z3235 u64 64),(R (R Z7382 u44 44) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4936 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1494 93),Z5810,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2473,Z6770,Z2473,Z2473⟩,⟨Z3540,Z7647,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R Z7830 u44 44),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z6148,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2750,Z6987,Z2750,Z2750⟩⟩,⟨⟨Z272,(R (R Z4219 u15 15) u79 79),Z272,Z272⟩,⟨Z1216,(R Z5427 u120 120),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6452,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3018,(R Z7181 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R Z533 u15 15),Z4536,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1406,Z5645,Z1406,Z1406⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R Z7515 u44 44),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z796 16),Z5001,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1510 29),Z5962,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z6815,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,Z7679,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5248 u15 15) u79 79),Z1118,Z1118⟩,⟨(R u104 Z1845 104),Z6212,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2787,Z7055,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z306 8),(R (R Z4248 u15 15) u79 79),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1299 93),(R Z5460 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u106 106),(R Z6492 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3061 60),(R Z7256 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4596 u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1434 u20 20),(R Z5704 u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2329,Z6704,Z2329,Z2329⟩,⟨Z3352,(R Z7565 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z5061 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),Z6006,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),Z6844,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3658,(R (R Z7717 u44 44) u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4123 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1143,Z1143⟩,⟨(R u104 Z1863 104),Z6284,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2862 u64 64),Z7114,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4356 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,Z5508,Z1345,Z1345⟩,⟨Z2222,Z6536,Z2222,Z2222⟩,⟨(R Z3181 u64 64),(R Z7331 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z605,Z4732,Z605,Z605⟩,⟨(R u29 Z1473 29),Z5742,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z6745,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,(R Z7613 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z972 84),(R Z5120 u106 106),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1650,Z6050,Z1650,Z1650⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3756,Z7754,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R Z7796 u64 64),(R u65 Z24 65)⟩,⟨(R u84 Z1033 84),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1737,Z6106,Z1737,Z1737⟩,⟨(R (R Z2675 u120 120) u124 124),Z6956,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4204 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R (R Z5302 u15 15) u79 79),Z1196,Z1196⟩,⟨(R u104 Z1962 104),Z6412,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2965,(R Z7155 u44 44),Z2965,Z2965⟩⟩,⟨⟨Z496,Z4472,Z496,Z496⟩,⟨Z1383,(R Z5601 u106 106),Z1383,Z1383⟩,⟨(R (R Z2291 u106 106) u124 124),Z6596,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3245,(R Z7397 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z718 u80 80),Z4961,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),(R Z5846 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R Z6778 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7655,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7836 u64 64),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z5234 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z6164,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2769,(R Z7008 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z290,(R (R (R Z4228 u15 15) u79 79) u106 106),Z290,Z290⟩,⟨(R u84 Z1228 84),(R Z5436 u106 106),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2019 103),Z6460,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3042,Z7203,Z3042,Z3042⟩⟩,⟨⟨Z542,Z4548,Z542,Z542⟩,⟨Z1410,Z5657,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z7524 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5037 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5978,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,Z6825,Z2522,Z2522⟩,⟨Z3632,(R Z7684 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4051,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1124,(R (R (R Z5254 u15 15) u79 79) u120 120),Z1124,Z1124⟩,⟨(R u104 Z1851 104),Z6228,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u103 Z2827 103),(R Z7061 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4314,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1310,(R Z5474 u106 106),Z1310,Z1310⟩,⟨(R Z2159 u44 44),(R Z6508 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7273 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4614,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u84 Z1444 84),Z5715,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2333 45),(R Z6724 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,(R Z7577 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z934,(R (R (R Z5066 u15 15) u79 79) u106 106),Z934,Z934⟩,⟨(R u93 Z1583 93),Z6014,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z6849 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3677,Z7727,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R (R Z5275 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6352,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2893,Z7118,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),Z4370,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1350,Z5521,Z1350,Z1350⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨Z3196,Z7341,Z3196,Z3196⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4922 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1478 29),(R Z5748 u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2394 45),Z6750,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3498,Z7624,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1017 84),Z5139,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1656 u80 80),Z6060,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3761,(R Z7762 u64 64),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7821 u44 44),(R u65 Z28 65)⟩,⟨(R u84 Z1037 84),(R (R Z5220 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1762 u106 106),Z6120,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2713 113),Z6977,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4210 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R (R (R Z5308 u15 15) u79 79) u120 120),Z1200,Z1200⟩,⟨(R u104 Z1966 104),Z6430,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2994 u124 124),(R Z7162 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z506,(R Z4500 u120 120),Z506,Z506⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨(R u45 Z2297 45),(R Z6632 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3260,Z7502,Z3260,Z3260⟩⟩,⟨⟨Z722,(R Z4972 u106 106),Z722,Z722⟩,⟨(R u29 Z1502 29),Z5856,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,(R Z7668 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z7844,(R u65 Z62 65)⟩,⟨Z1096,(R (R Z5238 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1818,Z6184,Z1818,Z1818⟩,⟨Z2779,(R Z7020 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4234 u15 15) u79 79),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5442,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6472,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z3046 u124 124),Z7235,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z558,(R Z4563 u106 106),Z558,Z558⟩,⟨Z1414,Z5666,Z1414,Z1414⟩,⟨(R u109 Z2320 109),Z6678,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R Z7538 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5046,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5986,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6829,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,(R Z7696 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4056 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,(R (R Z5259 u15 15) u79 79),Z1132,Z1132⟩,⟨(R u104 Z1855 104),Z6244,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2831,(R Z7088 u44 44),Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4326,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1327,(R Z5489 u106 106),Z1327,Z1327⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7284,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z579,(R Z4667 u106 106),Z579,Z579⟩,⟨Z1451,(R Z5721 u120 120),Z1451,Z1451⟩,⟨(R u45 Z2337 45),Z6732,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3427,Z7592,Z3427,Z3427⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5071 u15 15) u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1604 u79 79),Z6022,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2574,Z6854,Z2574,Z2574⟩,⟨Z3712,(R Z7734 u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z139,(R Z4162 u106 106),Z139,Z139⟩,⟨Z1161,(R (R Z5280 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨(R u113 Z2928 113),(R Z7127 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,Z4422,Z465,Z465⟩,⟨Z1355,Z5531,Z1355,Z1355⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨Z3206,(R Z7352 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4926 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1486 93),(R Z5784 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6755,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3505,Z7633,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1021 84),(R Z5161 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6074 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6880 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3767,(R Z7776 u44 44),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R (R Z7781 u44 44) u64 64),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),(R Z5188 u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6082,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,Z6905,Z2626,Z2626⟩⟩,⟨⟨Z176,(R (R Z4195 u15 15) u79 79),Z176,Z176⟩,⟨Z1178,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1178,Z1178⟩,⟨(R Z1947 u40 40),Z6390,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2946,Z7140,Z2946,Z2946⟩⟩,⟨⟨Z480,Z4448,Z480,Z480⟩,⟨Z1360,(R Z5577 u120 120),Z1360,Z1360⟩,⟨Z2240,(R Z6576 u44 44),Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R Z7377 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4932 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5801 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2466 104),Z6766,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3531,Z7641,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R (R Z7826 u44 44) u64 64),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z5225 u15 15) u79 79),Z1042,Z1042⟩,⟨(R Z1786 u39 39),(R Z6142 u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2734,Z6983,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4215 u15 15) u79 79),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1210,Z5420,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6448 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u60 Z3005 60),(R Z7171 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4527 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1401,Z5623,Z1401,Z1401⟩,⟨(R u45 Z2303 45),(R Z6648 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3300,Z7509,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z793 16),Z4991,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1507 29),(R Z5871 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6808,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,Z7674,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R Z7850 u64 64),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5245 u15 15) u79 79),Z1114,Z1114⟩,⟨(R (R Z1839 u40 40) u44 44),Z6200,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2784 u120 120),(R Z7035 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4240 u15 15) u79 79) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),Z5455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z6484,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,Z7246,Z3051,Z3051⟩⟩,⟨⟨(R Z563 u79 79),Z4586,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u60 Z1426 60),(R Z5694 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7550 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5058 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),Z5996,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6839,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3653,(R Z7714 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4115,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R (R Z5266 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1860,(R Z6268 u44 44),Z1860,Z1860⟩,⟨Z2844,Z7105,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4342 u106 106),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1336,Z5501,Z1336,Z1336⟩,⟨Z2219,(R Z6530 u64 64),Z2219,Z2219⟩,⟨Z3158,Z7320,Z3158,Z3158⟩⟩,⟨⟨Z599,Z4707,Z599,Z599⟩,⟨(R u29 Z1469 29),(R Z5736 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R Z6741 u44 44),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3470,Z7601,Z3470,Z3470⟩⟩,⟨⟨(R u84 Z968 84),(R Z5098 u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1641,Z6034,Z1641,Z1641⟩,⟨(R u49 Z2586 49),(R Z6866 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3722,(R Z7751 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R Z7790 u64 64),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),(R (R Z5211 u15 15) u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1725,Z6096,Z1725,Z1725⟩,⟨(R Z2651 u20 20),Z6947,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4200 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1191,(R (R Z5298 u15 15) u79 79),Z1191,Z1191⟩,⟨(R u104 Z1954 104),Z6404,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u60 Z2959 60),(R Z7152 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨Z1375,Z5593,Z1375,Z1375⟩,⟨Z2277,Z6584,Z2277,Z2277⟩,⟨Z3237,(R Z7387 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z696,Z4955,Z696,Z696⟩,⟨(R u93 Z1495 93),(R Z5813 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2475 104),(R Z6772 u44 44),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3545,Z7650,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R (R Z7831 u44 44) u64 64),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z6150,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2754,(R Z6991 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z281,(R (R Z4220 u15 15) u79 79),Z281,Z281⟩,⟨(R u8 Z1217 8),Z5432,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6454,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3037,Z7182,Z3037,Z3037⟩⟩,⟨⟨(R Z534 u15 15),(R Z4538 u120 120),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1407,(R Z5648 u120 120),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3313 u124 124),Z7517,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z5002,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1527 93),Z5966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R Z6817 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3616,Z7680,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1119,Z1119⟩,⟨Z1846,Z6214,Z1846,Z1846⟩,⟨Z2796,Z7057,Z2796,Z2796⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R Z4250 u15 15) u79 79),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1304,Z5462,Z1304,Z1304⟩,⟨Z2156,Z6496,Z2156,Z2156⟩,⟨(R u60 Z3067 60),(R Z7258 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z567,Z4603,Z567,Z567⟩,⟨Z1440,(R Z5710 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2330 45),(R Z6706 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z7567,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5062 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1568 29),Z6008,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6845,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,(R Z7722 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4124 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,(R (R Z5271 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1864,Z6288,Z1864,Z1864⟩,⟨(R (R Z2864 u40 40) u64 64),Z7115,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1347,Z5510,Z1347,Z1347⟩,⟨Z2223,(R Z6542 u44 44),Z2223,Z2223⟩,⟨(R Z3182 u64 64),Z7332,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4904 u15 15) u79 79),Z606,Z606⟩,⟨(R u29 Z1474 29),(R Z5743 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6746,Z2382,Z2382⟩,⟨Z3493,(R Z7614 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z979,Z5122,Z979,Z979⟩,⟨(R Z1653 u80 80),Z6052,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),Z6871,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3758,(R Z7758 u64 64),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R Z7818 u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z1034 84),(R (R Z5216 u15 15) u79 79),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1759 u106 106),Z6108,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2681,(R Z6964 u44 44),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4206 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R (R (R Z5303 u15 15) u79 79) u120 120),Z1197,Z1197⟩,⟨(R u104 Z1963 104),Z6416,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2979,(R Z7156 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z497,Z4476,Z497,Z497⟩,⟨Z1384,Z5602,Z1384,Z1384⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6598 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3246,Z7489,Z3246,Z3246⟩⟩,⟨⟨(R Z719 u80 80),(R Z4962 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5848 u106 106) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z7658,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7841 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R (R Z5235 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1809 103),(R Z6168 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2770,(R Z7016 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z291,(R (R Z4231 u15 15) u79 79),Z291,Z291⟩,⟨Z1229,Z5438,Z1229,Z1229⟩,⟨(R u103 Z2022 103),(R Z6466 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3043,Z7210,Z3043,Z3043⟩⟩,⟨⟨Z546,Z4552,Z546,Z546⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z6672 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R Z7530 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5038 u106 106) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6826,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,Z7685,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4052,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,(R (R Z5256 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1852,(R Z6230 u64 64),Z1852,Z1852⟩,⟨Z2828,Z7066,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z354 8),Z4316,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1321,Z5476,Z1321,Z1321⟩,⟨(R Z2160 u44 44),Z6512,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7277 u44 44) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z573,Z4615,Z573,Z573⟩,⟨Z1445,Z5716,Z1445,Z1445⟩,⟨(R u45 Z2334 45),Z6726,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R Z7581 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z936,(R (R Z5067 u15 15) u79 79),Z936,Z936⟩,⟨(R u93 Z1590 93),Z6016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z6851,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3707,(R Z7729 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5276 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z6354,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),(R Z7121 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4388,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,Z5522,Z1352,Z1352⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨Z3197,(R Z7342 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4923 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5749 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6751,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,Z7625,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5141 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1657 u80 80),Z6062,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3762,(R Z7765 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7822 u44 44) u64 64),(R u65 Z29 65)⟩,⟨(R u84 Z1038 84),(R (R Z5221 u15 15) u79 79),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1763 u106 106),Z6122,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2714 113),Z6979,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,(R (R Z4211 u15 15) u79 79),Z244,Z244⟩,⟨Z1201,(R (R (R Z5309 u15 15) u79 79) u120 120),Z1201,Z1201⟩,⟨Z1969,Z6434,Z1969,Z1969⟩,⟨(R (R Z2995 u106 106) u124 124),Z7164,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z507 u106 106),Z4508,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1394,(R Z5610 u106 106),Z1394,Z1394⟩,⟨(R u45 Z2298 45),(R Z6634 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3261,Z7503,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4974,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1503 29),(R Z5859 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R Z6799 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3585,(R Z7669 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7845 u64 64),(R u65 Z63 65)⟩,⟨Z1102,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1102,Z1102⟩,⟨Z1821,Z6186,Z1821,Z1821⟩,⟨Z2780,Z7027,Z2780,Z2780⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4235 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1254,Z5443,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6474,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z3047 u124 124),(R Z7237 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4568,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1416,Z5671,Z1416,Z1416⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3331,(R Z7546 u44 44),Z3331,Z3331⟩⟩,⟨⟨Z883,Z5049,Z883,Z883⟩,⟨(R u93 Z1535 93),Z5988,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R Z6832 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3644,(R Z7698 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4080,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1133,Z1133⟩,⟨(R u104 Z1856 104),Z6246,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u103 Z2832 103),Z7096,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u8 Z359 8),Z4327,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1329,(R (R Z5490 u106 106) u120 120),Z1329,Z1329⟩,⟨(R Z2210 u44 44),Z6522,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7285,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4670 u106 106),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1453 84),Z5723,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2338 45),Z6734,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z7593,Z3451,Z3451⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5072 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1606,Z6024,Z1606,Z1606⟩,⟨Z2575,(R Z6855 u64 64),Z2575,Z2575⟩,⟨Z3713,(R Z7740 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4163 u106 106),Z141,Z141⟩,⟨Z1167,(R (R (R Z5281 u15 15) u79 79) u120 120),Z1167,Z1167⟩,⟨Z1930,Z6368,Z1930,Z1930⟩,⟨(R u113 Z2933 113),(R Z7130 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z471,Z4426,Z471,Z471⟩,⟨Z1356,Z5532,Z1356,Z1356⟩,⟨Z2236,Z6564,Z2236,Z2236⟩,⟨Z3207,(R Z7355 u44 44),Z3207,Z3207⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4927 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5796 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6757 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3506,(R Z7636 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z1022 84),Z5163,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6076 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6882 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3774,(R Z7777 u44 44),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R Z7786 u64 64),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),(R (R Z5208 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6086,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,Z6914,Z2628,Z2628⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4196 u15 15) u79 79),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1179,(R (R (R (R Z5294 u15 15) u79 79) u106 106) u120 120),Z1179,Z1179⟩,⟨(R Z1948 u40 40),Z6396,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2950 60),Z7142,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z482,Z4451,Z482,Z482⟩,⟨Z1368,Z5580,Z1368,Z1368⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨(R Z3233 u64 64),(R Z7380 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4933 u15 15) u79 79) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5807 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2469 104),Z6768,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3533,(R Z7642 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7828 u44 44),Z35⟩,⟨(R u29 Z1044 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),(R Z6144 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2748,(R Z6985 u44 44),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4216 u15 15) u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u8 Z1211 8),Z5422,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6449,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u60 Z3006 60),Z7176,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1402,(R Z5633 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2305 45),(R (R Z6650 u44 44) u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3306,Z7510,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4992,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1508 29),Z5954,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),Z6809,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7676,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7851 u64 64),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5246 u15 15) u79 79),Z1116,Z1116⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6208 u44 44),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2785,(R Z7036 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z300,(R (R Z4246 u15 15) u79 79),Z300,Z300⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6485,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3054 60),(R Z7247 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4588,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u60 Z1429 60),Z5697,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),Z6696,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3341,Z7559,Z3341,Z3341⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z5059 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1557 29),(R Z6002 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R Z6841 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3654,(R Z7715 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4116,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5267 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u104 Z1861 104),Z6272,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2847,(R Z7106 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4351,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1341,Z5502,Z1341,Z1341⟩,⟨Z2220,(R Z6532 u64 64),Z2220,Z2220⟩,⟨(R Z3179 u64 64),Z7323,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z600,(R Z4714 u120 120),Z600,Z600⟩,⟨(R u29 Z1470 29),(R Z5737 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2363 109),Z6743,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7604 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z969 84),Z5101,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1645,Z6038,Z1645,Z1645⟩,⟨(R u49 Z2587 49),(R Z6867 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3733,(R Z7752 u44 44),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7793 u64 64),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),(R (R Z5212 u15 15) u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1735,(R Z6100 u64 64),Z1735,Z1735⟩,⟨(R u84 Z2664 84),Z6948,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4202 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,(R (R (R Z5299 u15 15) u79 79) u120 120),Z1193,Z1193⟩,⟨Z1960,Z6408,Z1960,Z1960⟩,⟨(R u60 Z2961 60),(R Z7153 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨Z1380,Z5598,Z1380,Z1380⟩,⟨Z2286,Z6588,Z2286,Z2286⟩,⟨Z3242,Z7390,Z3242,Z3242⟩⟩,⟨⟨Z714,Z4957,Z714,Z714⟩,⟨(R u93 Z1496 93),Z5816,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2478 104),Z6774,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3547,(R Z7651 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R (R Z7832 u44 44) u64 64),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5231 u15 15) u79 79) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1799,Z6154,Z1799,Z1799⟩,⟨Z2757,(R Z6994 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z282,(R (R (R Z4226 u15 15) u79 79) u106 106),Z282,Z282⟩,⟨(R u8 Z1221 8),Z5433,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6456,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z3038,Z7183,Z3038,Z3038⟩⟩,⟨⟨Z536,(R Z4539 u120 120),Z536,Z536⟩,⟨Z1408,(R Z5649 u120 120),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7520,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),(R Z5005 u106 106),(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R Z6822 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z7681 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1121,(R (R Z5252 u15 15) u79 79),Z1121,Z1121⟩,⟨(R u104 Z1849 104),Z6218,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2805,Z7058,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4251 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R Z2157 u44 44),Z6500,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7264 u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,(R Z4606 u120 120),Z568,Z568⟩,⟨(R u84 Z1441 84),Z5711,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2331 45),(R Z6708 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,(R Z7571 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5063 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),Z6010,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),Z6846,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3674,Z7725,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,(R (R Z5272 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1868,(R Z6290 u64 64),Z1868,Z1868⟩,⟨(R (R Z2865 u40 40) u64 64),Z7116,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4363,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,(R Z5514 u106 106),Z1348,Z1348⟩,⟨Z2224,(R Z6544 u44 44),Z2224,Z2224⟩,⟨Z3183,(R Z7336 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z607,Z4906,Z607,Z607⟩,⟨(R u29 Z1475 29),Z5745,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),(R Z6747 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,(R Z7615 u44 44),Z3495,Z3495⟩⟩,⟨⟨Z988,Z5132,Z988,Z988⟩,⟨Z1654,Z6054,Z1654,Z1654⟩,⟨(R u49 Z2591 49),(R Z6873 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3759,Z7760,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7819 u44 44),(R u65 Z26 65)⟩,⟨(R u84 Z1035 84),(R (R Z5217 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1760 u106 106),Z6114,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2682 49),Z6971,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4207 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R (R Z5305 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u104 Z1964 104),(R Z6424 u44 44),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2990,Z7158,Z2990,Z2990⟩⟩,⟨⟨Z499,(R Z4486 u106 106),Z499,Z499⟩,⟨Z1385,Z5603,Z1385,Z1385⟩,⟨(R Z2293 u124 124),(R Z6600 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3258,(R Z7494 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R Z720 u80 80),Z4964,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,(R (R Z5849 u106 106) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z6794,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,(R Z7659 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7842 u64 64),(R u1 Z44 1)⟩,⟨Z1091,(R (R Z5236 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u103 Z1810 103),Z6170,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2777,(R Z7017 u44 44),Z2777,Z2777⟩⟩,⟨⟨Z292,(R (R Z4232 u15 15) u79 79),Z292,Z292⟩,⟨(R u84 Z1232 84),(R Z5439 u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2029 103),(R Z6468 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3044,(R Z7231 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z547,Z4555,Z547,Z547⟩,⟨Z1412,Z5661,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R Z7532 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5040 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5982,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),Z6827,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R Z7686 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4054 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R (R Z5257 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1853,(R Z6232 u64 64),Z1853,Z1853⟩,⟨(R u103 Z2829 103),Z7083,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4318,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨(R Z2162 u44 44),Z6514,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7280,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4655 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1447 84),(R Z5718 u106 106),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2335 45),(R Z6730 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R Z7587 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z953,(R (R Z5068 u15 15) u79 79),Z953,Z953⟩,⟨(R u93 Z1592 93),Z6018,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6852,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3708,(R Z7731 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6356,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2921 113),Z7124,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R Z4394 u106 106),Z455,Z455⟩,⟨Z1353,Z5526,Z1353,Z1353⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,⟨Z3199,(R Z7346 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4924 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1484 93),(R Z5772 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6753,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3501,(R Z7626 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5158 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1658 u80 80),Z6066,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2605 113),Z6878,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3763,(R Z7767 u64 64),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7823 u44 44),(R u65 Z30 65)⟩,⟨(R u84 Z1039 84),(R (R Z5222 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R u113 Z2720 113),Z6980,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R Z4212 u15 15) u79 79),Z247,Z247⟩,⟨(R u8 Z1204 8),(R (R Z5312 u15 15) u79 79),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1975,Z6436,Z1975,Z1975⟩,⟨(R (R Z2996 u106 106) u124 124),Z7165,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z508 u106 106),Z4512,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1395,Z5615,Z1395,Z1395⟩,⟨(R u45 Z2299 45),(R Z6636 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z7505 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z790 16),Z4979,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1504 29),(R Z5864 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6802,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3589,(R Z7670 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,Z7846,(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5241 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R Z2781 u120 120),Z7028,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4236 u15 15) u79 79),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z5445,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2067 104),Z6476,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3048 u124 124),(R Z7241 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4576 u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1417 60),Z5678,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2322 109),Z6682,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R Z7547 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z900,(R Z5052 u120 120),Z900,Z900⟩,⟨(R u93 Z1536 93),Z5990,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2529 49),Z6834,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R Z7704 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R Z5262 u15 15) u79 79),Z1134,Z1134⟩,⟨(R u104 Z1857 104),Z6248,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u103 Z2833 103),Z7097,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4332,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1330,(R Z5492 u106 106),Z1330,Z1330⟩,⟨(R Z2212 u44 44),Z6524,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7291 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z593,Z4688,Z593,Z593⟩,⟨(R u84 Z1456 84),Z5724,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2339 45),Z6735,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3452,(R Z7596 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z960 u20 20),Z5088,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1623 16),(R Z6026 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2576 49),(R Z6863 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3715,(R Z7748 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4182,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1170,(R (R Z5283 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1943,(R Z6376 u44 44),Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z7134,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,Z4435,Z472,Z472⟩,⟨Z1357,Z5537,Z1357,Z1357⟩,⟨Z2237,(R Z6566 u64 64),Z2237,Z2237⟩,⟨Z3208,(R Z7361 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4928 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5797 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6759,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3527,Z7638,Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1023 84),Z5164,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6078,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6883 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3793,(R Z7778 u44 44),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35138 ok35138)
