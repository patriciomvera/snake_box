import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 57349) (lf 57349)) (node (lf 10847144912192639614982) (lf 138546921832464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 9298023799943902789678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 105564055535632) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 1135017067461705800) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 1135017065716875336) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040935598) (lf 1107963581577822222) (lf 16040935598) (lf 16040935598))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 14161191059) (lf 14161191059)) (node (lf 34638441930791) (lf 1134992876461064220) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098995421161226388) (lf 137998641659924) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16510779624) (lf 1062957271447273504) (lf 16510779624) (lf 16510779624))) (node (node (lf 1286299) (lf 783713199668314128) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 112162400469046) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130517866820010022) (lf 14832738461) (lf 14832738461)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 918821195603345438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528773) (lf 819754096684089396) (lf 4899528773) (lf 4899528773)) (node (lf 16577798375) (lf 1071986464089030764) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136398098436) (lf 116559172534356) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362477615) (lf 7379409283991684235292) (lf 4362477615) (lf 4362477615)) (node (lf 7449698375) (lf 129752774959212) (lf 7449698375) (lf 7449698375)) (node (lf 892977) (lf 936830091722489876) (lf 892977) (lf 892977))) (node (node (lf 117108525703317) (lf 963875884313002048) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968320663) (lf 774706005782396958) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130534358286712852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527069) (lf 1108016358136594464) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282651873428) (lf 14362001424) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130531061630828592) (lf 1843297) (lf 1843297)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1245310) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 9298023804341949300790) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 8781316788803793485836) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 878297595452440606) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 1130512367516958732) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 9076861016248450646038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 117660831432790) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 8265006123018195828766) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 96767425511456) (lf 1827037) (lf 1827037)) (node (lf 8389402689) (lf 8707745999584586399782) (lf 8389402689) (lf 8389402689))) (node (node (lf 35736342749213) (lf 1008901980485435408) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 810742499382820908) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1062950677531951160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 1135006072345428020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 7896125303430559924288) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 9003074034455920082956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214731791) (lf 13423108168) (lf 2214731791) (lf 2214731791)) (node (lf 134702322573477) (lf 7822320292945868685340) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260727) (lf 1107976775717404704) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6715326495144419672198) (lf 123155503644688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 105564659515436) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 828752501791981604) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 9076689904751377694788) (lf 3227913) (lf 3227913))) (node (node (lf 1400995) (lf 954868679756480528) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1098986071620747332) (lf 7315726437) (lf 7315726437)) (lf 3473723)))) (node (node (node (node (lf 286727) (lf 3408207) (lf 286727) (lf 286727)) (node (lf 127005875298439) (lf 783712107270357020) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130534362313244752) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 116559171977232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 1135019266484961356) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 963882478899740748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 7674638246268285353998) (lf 909421) (lf 909421))) (node (node (lf 46731190509587) (lf 95668451393582) (lf 46731190509587) (lf 46731190509587)) (node (lf 30239992635415) (lf 105563719991326) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 792718756500865044) (lf 5839151175) (lf 5839151175)) (node (lf 16510681272) (lf 1044943972181000224) (lf 16510681272) (lf 16510681272))) (node (node (lf 1286173) (lf 900806791724777488) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1130533259983028262) (lf 794719) (lf 794719)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3162467) (lf 1597587) (lf 1597587)) (node (lf 59926403964965) (lf 86871620173854) (lf 59926403964965) (lf 59926403964965)) (node (lf 598087) (lf 7896071253637961613364) (lf 598087) (lf 598087)) (node (lf 16040911047) (lf 1108015258624950299) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 878288799225069596) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477585) (lf 711654511487467548) (lf 4362477585) (lf 4362477585)) (node (lf 7449665551) (lf 1130484879725854732) (lf 7449665551) (lf 7449665551)) (node (lf 7047094321) (lf 9076861015148939018260) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136348821) (lf 918844280247222307) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7895990176750040891422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272597) (lf 747682760361295894) (lf 6510272597) (lf 6510272597)) (node (lf 1139548160517701820) (lf 7674674287159932289060) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022421519) (lf 864785690750451728) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 14228111444) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1130534360165761072) (lf 123709958095056) (lf 123709958095056)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3277175) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 963864888458526764) (lf 130303739125901) (lf 130303739125901)) (node (lf 114362699792580) (lf 9298059833138968330294) (lf 114362699792580) (lf 114362699792580)) (node (lf 9224444023324234301610) (lf 891789696731185164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579237) (lf 8264925057125391384604) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 1044920335097200652) (lf 5436448785) (lf 5436448785)) (node (lf 16980549875) (lf 891802890870751264) (lf 16980549875) (lf 16980549875))) (node (node (lf 87421443301523) (lf 85772107743248) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622745) (lf 7896107270340352737310) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 138001863180320) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 9076861025044543668262) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293663) (lf 918833285130780688) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362543137) (lf 7896071249239915102252) (lf 4362543137) (lf 4362543137)) (node (lf 1876163) (lf 1130537659237564472) (lf 1876163) (lf 1876163)) (lf 3522863))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 954863186761908278) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 7896161332227578953792) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 6493929531958414721038) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288473613) (lf 13691805772) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 900805695837372444) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 828740405016592398) (lf 7852433477) (lf 7852433477)) (node (lf 13798700558169410289718) (lf 936845484885409824) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900678) (lf 10469212176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466523) (lf 123156845821996) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 936838892849070116) (lf 6241820701) (lf 6241820701)) (node (lf 3457291) (lf 9076861041537218084932) (lf 3457291) (lf 3457291))) (node (node (lf 10773132750418740527108) (lf 918844280247222288) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412161093) (lf 1008900882987483180) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 936857584546742342) (lf 7852630117) (lf 7852630117)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 1008892088639291420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 963865986225324078) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1062977065811017832) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740152582149) (lf 13087260688) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715651726) (lf 116558434123860) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 963886876946251860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 7305739393590442262542) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182981059645553156114) (lf 900818892459933748) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104730989123407855638) (lf 123155906297886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1130512368053829652) (lf 65426781003799) (lf 65426781003799)) (node (lf 1007731) (lf 1044949469739221024) (lf 1007731) (lf 1007731))) (node (node (lf 85835946946058649289785356) (lf 86869874556944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685058205) (lf 112163608428616) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 828759098861748272) (lf 8523604055) (lf 8523604055)) (lf 3473693))) (node (node (node (lf 172037) (lf 3260777) (lf 172037) (lf 172037)) (node (lf 59926672416781) (lf 12215058486) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 7896107282434980642868) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130537662861443182) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 864780749122306076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879694508) (lf 109961632350236) (lf 11879694508) (lf 11879694508)) (node (lf 12322920488879407022094) (lf 738675560435449868) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 7986913395) (lf 891795194289324054) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 109964250038344) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7379508364282998194206) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054145634376) (lf 1044920335768289302) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1040509) (lf 7674737337554715590692) (lf 1040509) (lf 1040509))) (node (node (lf 105014031999119) (lf 1008900880973791248) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 15033417824) (lf 8523341855) (lf 8523341855)) (node (lf 15101296848) (lf 1130538758212337712) (lf 15101296848) (lf 15101296848)) (lf 3211559))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 864786796167823406) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112516) (lf 954863185017077814) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315693613) (lf 1098955282677235724) (lf 7315693613) (lf 7315693613))) (node (node (lf 95667109314694) (lf 11544059948) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 810733703289798684) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 1071941932861472780) (lf 14027423944) (lf 14027423944)) (node (lf 16980549845) (lf 1107975676205760544) (lf 16980549845) (lf 16980549845))) (node (node (lf 100615985504407) (lf 95667712540688) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 7822338308443889827870) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 138004547862560) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 8781587024572645507120) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293649) (lf 98964502642704) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194305118384) (lf 7527172396562072010796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 936856485035114564) (lf 1892547) (lf 1892547)) (lf 3408183))) (node (node (node (lf 1188989885118201860) (lf 107212987154448) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 61026049777679) (lf 954868684320047168) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 8265105220901695832128) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 828740400520101902) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 16912769148) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 918820094346887196) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1044920335231418382) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 1098975073886666784) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268885140) (lf 900805692213133328) (lf 10268885140) (lf 10268885140)) (node (lf 2056347) (lf 117659421818926) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 9076861042636729712710) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682631049378) (lf 109959619084304) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 7527082325669036064814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1062958374113345606) (lf 7852564517) (lf 7852564517)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 783713206781984798) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 7084369478396991160372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1099005862830047336) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217805837) (lf 1597592) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 86871887822876) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1135030259856408672) (lf 7449747527) (lf 7449747527)) (node (lf 7449747505) (lf 8781713106670514438158) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190675) (lf 98966986276916) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 1130531059751780372) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 1107999865461932064) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 12885426192) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 138551887888456) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1130512369932877872) (lf 8523603999) (lf 8523603999)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 14228324436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 663625) (lf 963869284760207412) (lf 663625) (lf 663625)) (node (lf 15638241481) (lf 639588115048153100) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 10470015004) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 828747552983023628) (lf 5436448785) (lf 5436448785)) (node (lf 16577880275) (lf 7231916392896497319958) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 7379517371482252951582) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 90170355646496) (lf 761931) (lf 761931)) (node (lf 1040449) (lf 9002947946860493013028) (lf 1040449) (lf 1040449))) (node (node (lf 999903581552459926) (lf 819750793317302288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 783720901618548780) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 1130512370469748792) (lf 827427) (lf 827427)) (lf 3375405))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 6936768500368374268044) (lf 1135002773810544686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053954476615417994) (lf 8265042170506912530496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429613) (lf 8707691942095406694412) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1140973581) (lf 12214255651) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 8265006121918684200988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 1107970729880502284) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 936839987327189024) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 109961363914768) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548459) (lf 9298167906335885885470) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 135248185573408) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 9076861034940148318264) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 1135007169977434128) (lf 303139) (lf 303139)) (node (lf 106115490054320) (lf 900814491930394668) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925283) (lf 1062957274601717828) (lf 1925283) (lf 1925283)) (lf 3309881))) (node (node (node (lf 145140366835716) (lf 94562496643088) (lf 145140366835716) (lf 145140366835716)) (node (lf 105015240155303) (lf 105563317846080) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 1135012667670364224) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1044913185855111182) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 954848891365916700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1071934784895041550) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 1107986671322202144) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269787) (lf 1134992876326060048) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 112162266251316) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1130511269750145062) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 9076861061328427384936) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 1008922871206674448) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 7379517380278345973806) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 711654513232298012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 864786794422992942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 107215269134352) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 109961364357192) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 8265096220299510841420) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 7674584203072756809742) (lf 16040902830) (lf 16040902830))) (node (node (lf 12013723795) (lf 900815587817930787) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 94568603549726) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306679992) (lf 1071964470836232224) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1302683) (lf 810734797835190288) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 117659958689846) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1044926383417786406) (lf 16980353181) (lf 16980353181)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 954849992622374942) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 7379562419573154644020) (lf 5436416071) (lf 5436416071)) (node (lf 15638257863) (lf 1130534364192292972) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 138549405089916) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 7526983236581629083676) (lf 3288719377) (lf 3288719377)) (node (lf 5033746447) (lf 130852286586990) (lf 5033746447) (lf 5033746447)) (node (lf 7315529777) (lf 1071938082556870676) (lf 7315529777) (lf 7315529777))) (node (node (lf 99516071190661) (lf 963877535526600768) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 6641611579735509680158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1130538756333289492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1139548161054703836) (lf 1108019656671526944) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990895282651873420) (lf 15033171984) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 138552156323916) (lf 4362592287) (lf 4362592287)) (node (lf 794705) (lf 1062946279485440048) (lf 794705) (lf 794705)) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3309941) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 783720903363379244) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 864791192469504054) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 738667307118886924) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239499) (lf 810737553727979550) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 9297933718055750565916) (lf 16308953267) (lf 16308953267)) (node (lf 663569) (lf 936833944040112140) (lf 663569) (lf 663569)) (node (lf 13724936101522781798484) (lf 747687700647411744) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10256777031044682629126) (lf 1135030264486920288) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639129) (lf 9298023791147809767454) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 138000520839200) (lf 1810643) (lf 1810643)) (node (lf 794689) (lf 8781532975879558823974) (lf 794689) (lf 794689))) (node (node (lf 53328528793629) (lf 1135002771930857488) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222010401) (lf 7379517379178834346028) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892581) (lf 1130533261190987832) (lf 1892581) (lf 1892581)) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 98966248079412) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 9076861010750892507148) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288473615) (lf 13423370312) (lf 3288473615) (lf 3288473615)) (node (lf 134702322573461) (lf 7896107269240841109532) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 69826975031351) (lf 828759092217905184) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7895918115861830975622) (lf 138548666662928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 109962706092076) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 882795697320525860) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681))) (node (node (lf 1466531) (lf 1008911876090232848) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 954857687458938924) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (lf 3506491)))) (node (node (node (node (lf 548871) (lf 3457359) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 864776900563173404) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 918829989951537198) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1130537660848177232) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 123156241842192) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 112160387612748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 9298167931624653324364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 8707655914397899292686) (lf 7449976913) (lf 7449976913))) (node (node (lf 46732801187861) (lf 107214061682734) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 109961766567966) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986667591) (lf 1130504671472320532) (lf 7986667591) (lf 7986667591)) (node (lf 16376463544) (lf 1062958370958917664) (lf 16376463544) (lf 16376463544))) (node (node (lf 18143888187405) (lf 918821190502694928) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 1071947981182058534) (lf 8523620447) (lf 8523620447)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 11543969836) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 8265006135112823734324) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 10940022812) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 94568469331996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322920488879407054918) (lf 698140415009931276) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 663601) (lf 747680004065984534) (lf 663601) (lf 663601))) (node (node (lf 117110136283269) (lf 918844288233209928) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 9297942726354516951070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167561) (lf 792718756635082774) (lf 5839167561) (lf 5839167561)) (node (lf 9335178535360133824700) (lf 7674728330355460833316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572614550798358) (lf 900814488306286608) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 138552827412566) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 1098975076504469552) (lf 123709958095056) (lf 123709958095056)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3309943) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511141) (lf 1008900884732313644) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 900819989488533558) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 936825693675978764) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 1008895937332641822) (lf 96217938911367) (lf 96217938911367)) (node (lf 29140480991253) (lf 9297942725255005323292) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 1130531059214909452) (lf 6510223433) (lf 6510223433)) (node (lf 16443662549) (lf 936838887815544864) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615582834835) (lf 86871619387408) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526425) (lf 8265042151815214858270) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 127553751547936) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 8560118009296671146032) (lf 3219847) (lf 3219847))) (node (node (lf 35736342732817) (lf 954862082686615568) (lf 35736342732817) (lf 35736342732817)) (node (lf 96716463925156082222497824) (lf 8265006130714777223212) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876131) (lf 1130538758749208632) (lf 1876131) (lf 1876131)) (lf 3244337))) (node (node (node (lf 891803995751956615) (lf 10939990032) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 61026184060943) (lf 1135007171857055798) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 8265096213702441074752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 738668406630514702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957261) (lf 14228676692) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025301) (lf 7822338307344378200092) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 882790748645785614) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086115580952630) (lf 1044931877552914464) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026205551422750854) (lf 774704900767711248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056371) (lf 138550008840236) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 1130517866685792292) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 9003083072441500418116) (lf 3195149) (lf 3195149))) (node (node (lf 10773348923200854310916) (lf 963880277192015888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1135001672554086444) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1134992878205894684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 9298167915131978907694) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 89620667891740) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 1135024764043100246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 9298167936022699835476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 8781478919489890746382) (lf 7449944113) (lf 7449944113))) (node (node (lf 10182981059645083369476) (lf 918833290969448500) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 138549069316126) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 936833944576983060) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 1062963868517138464) (lf 1007723) (lf 1007723))) (node (node (lf 85837127663781805736280084) (lf 11543085072) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 116561655005256) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 882802294390292528) (lf 6376054815) (lf 6376054815)) (lf 3490077))) (node (node (node (lf 303109) (lf 3309929) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 12886147136) (lf 33538124849165) (lf 33538124849165)) (node (lf 598085) (lf 8265060178308352278580) (lf 598085) (lf 598085)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 878307490923020316) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105564995961004) (lf 112160655638556) (lf 105564995961004) (lf 105564995961004)) (node (lf 1712209) (lf 747682759690207244) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 1062931982679539734) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7822230218758660702340) (lf 1135019269370642508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 171527639580724) (lf 8264952079822667284510) (lf 171527639580724) (lf 171527639580724)) (node (lf 189121772027976) (lf 1062934734277804054) (lf 189121772027976) (lf 189121772027976)) (node (lf 8523849825) (lf 8560226089090658467876) (lf 8523849825) (lf 8523849825))) (node (node (lf 122606218043535) (lf 1135001672419213328) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 16912466044) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 882806692436803640) (lf 843877) (lf 843877)) (lf 3260711))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 918829991696367662) (lf 130304007577741) (lf 130304007577741)) (node (lf 630859) (lf 9298167919530025418806) (lf 630859) (lf 630859)) (node (lf 8389501005) (lf 1107962482066194444) (lf 8389501005) (lf 8389501005))) (node (node (lf 95668115988618) (lf 11678277678) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 7379517370382741323804) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097868) (lf 1130534357749841932) (lf 15034097868) (lf 15034097868)) (node (lf 16980549813) (lf 792724797103849504) (lf 16980549813) (lf 16980549813))) (node (node (lf 118208171548823) (lf 98966247473168) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 918821193858514974) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 138004682096672) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 9076861030542101807152) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884652048) (lf 900819985864507408) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115624304824) (lf 7822320301741961707564) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1130517868833275972) (lf 1892515) (lf 1892515)) (lf 3178809))) (node (node (node (lf 1188989885118201860) (lf 1335312) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 91277957943850287122169894) (lf 963875883574804544) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871749) (lf 963875881829974080) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040495) (lf 882783596853854222) (lf 1040495) (lf 1040495))) (node (node (lf 82209907429036952849072140) (lf 16913031292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 6936804533563976614036) (lf 7896161312436369653788) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 1062934733740933134) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1107982273275625504) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165338640532) (lf 918820090991050768) (lf 101165338640532) (lf 101165338640532)) (node (lf 9224227824150015983770) (lf 123156980039726) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 792724804284579878) (lf 15101305037) (lf 15101305037)) (node (lf 3375377) (lf 9076870049835984470086) (lf 3375377) (lf 3375377))) (node (node (lf 1026915284114751620) (lf 1008918473160097808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 7822230230848925761582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 819742003801014302) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 7379517383576880857140) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1130537662458789992) (lf 7986798631) (lf 7986798631))) (node (node (lf 80999653353768227677749252) (lf 94568939978796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941189365777) (lf 6346391615862070296604) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436399631) (lf 85221547401228) (lf 5436399631) (lf 5436399631)) (node (lf 893033) (lf 9076861011850404134926) (lf 893033) (lf 893033))) (node (node (lf 117108257235091) (lf 900827140743299136) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 7895981169550786134046) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1062934734143586324) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 1108013059601661984) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 13422362640) (lf 121506572181645) (lf 121506572181645)) (node (lf 9298023808193998979228) (lf 13422805064) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 936845489918836784) (lf 15101321431) (lf 15101321431)) (lf 3440927))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 14362542166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 1008905281033994292) (lf 7047094345) (lf 7047094345)) (node (lf 128108541542600) (lf 8707502790911056789516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603766799) (lf 89620667678748) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 7084324429206577840156) (lf 3691421747) (lf 3691421747)) (node (lf 663625) (lf 882790748511567884) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 8707655918795945803798) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 1135023667417153620) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 9297978755151535980574) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 137999715434528) (lf 778315) (lf 778315)) (node (lf 8523620417) (lf 9076734923155465437220) (lf 8523620417) (lf 8523620417))) (node (node (lf 999903581552459918) (lf 864786790262095888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 936849887965347896) (lf 942183) (lf 942183)) (lf 3391789))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486564) (lf 95667713196078) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 8707754992490189996044) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143082831885) (lf 12215148598) (lf 18143082831885) (lf 18143082831885)) (node (lf 101716973740197) (lf 9298023790048298139676) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 698139315632504846) (lf 5704933395) (lf 5704933395)) (node (lf 139104664330421) (lf 1044926379994693664) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532435) (lf 112160387203088) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 1008893186406088734) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 138005219033120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 8560181070686570725444) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 100064014286864) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130533261996294212) (lf 1990819) (lf 1990819)) (lf 3359035))) (node (node (node (lf 1138699) (lf 107213926793232) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 954873082366558280) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935654) (lf 1062927584633028622) (lf 16040935654) (lf 16040935654))) (node (node (lf 82814444134824463330082835) (lf 918828892922937388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424645268) (lf 963856090620674076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1130534357884059662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896633) (lf 891820483057057824) (lf 16577896633) (lf 16577896633))) (node (node (lf 237595) (lf 85770362912784) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 891803996086911014) (lf 16980353237) (lf 16980353237)) (node (lf 3424531) (lf 9003083094431732973676) (lf 3424531) (lf 3424531))) (node (node (lf 56628540203047) (lf 116556688949264) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 9297978763947629002798) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3490125) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 10470227996) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 1130533262801600592) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 109964249595920) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 954875281389813836) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 954875279644983372) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 6494001589552452780046) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 747682760227078164) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16510779576) (lf 1107993268392067104) (lf 16510779576) (lf 16510779576))) (node (node (lf 1269907) (lf 819741997224149008) (lf 1269907) (lf 1269907)) (node (lf 8389107741) (lf 109964048269376) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 963857191877132318) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416071) (lf 7527136372163099492404) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 1099008061853302892) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 13087473790) (lf 112710479093899) (lf 112710479093899)) (node (lf 35737416605713) (lf 7895918118056491204636) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862215) (lf 698136016963354636) (lf 7449862215) (lf 7449862215)) (node (lf 860241) (lf 1107966880112705556) (lf 860241) (lf 860241))) (node (node (lf 117108257235077) (lf 105564056043584) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 85222217744406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703804) (lf 7674593222366639472676) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8117414155484147122316) (lf 16912449552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 13691240524) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 1130533260654116912) (lf 6510223393) (lf 6510223393)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3211639) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 810742501127651372) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 7527172402059630149686) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 792710503452639244) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154370575) (lf 864780749256523806) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 774704906270769180) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 936825696562053132) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798452) (lf 792723697592205344) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10256777044238822162438) (lf 123158389571680) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115288703129) (lf 864777998329970718) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 138001057775648) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 8560181054193896308774) (lf 3162371) (lf 3162371))) (node (node (lf 35736342749201) (lf 95665967710224) (lf 35736342749201) (lf 35736342749201)) (node (lf 35737953509409) (lf 9297978762848117375020) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 1071957876786708536) (lf 1925349) (lf 1925349)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 900819991233364022) (lf 1433647) (lf 1433647)) (node (lf 51132727140365) (lf 9298077853035035983936) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127393965) (lf 666610812324053006) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435957263) (lf 13690830883) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 8265042150715703230492) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 792718756098211854) (lf 1744981) (lf 1744981)) (node (lf 13798732086116386390102) (lf 882802288551657504) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026205551489900690) (lf 10201579536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 112161729380396) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 891802896575283236) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 8781713136357328388164) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1135012667535654928) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 963864886713696300) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1107993270875504708) (lf 7047258181) (lf 7047258181)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 900805697582202908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 8265096203806836424750) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1107999867945271376) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888523) (lf 123158389325840) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715651750) (lf 1008922874964869204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1008918475173527628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 8781442890692871716878) (lf 7449976881) (lf 7449976881))) (node (node (lf 10182836931262867980292) (lf 819754099167117364) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 112160789856286) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839052823) (lf 882790749048438804) (lf 5839052823) (lf 5839052823)) (node (lf 1024123) (lf 1071965570347876384) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521677) (lf 1008893184392282128) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980123837) (lf 138551351017536) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1130534359494672422) (lf 6510338079) (lf 6510338079)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 11678187566) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 9298023803242437673012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 1108015258960576620) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106114751783085) (lf 95667980976156) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322848423588385046542) (lf 85221546655756) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13577299093589848621104) (lf 792716001010778134) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 6641530511650192507012) (lf 963880284506996808) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 783713205037154334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510272585) (lf 891797948437413910) (lf 6510272585) (lf 6510272585)) (node (lf 8523800687) (lf 8707745998485074772004) (lf 8523800687) (lf 8523800687))) (node (node (lf 86441664369572614550798350) (lf 918828887084204048) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 14362329174) (lf 4228243487) (lf 4228243487)) (node (lf 15101313244) (lf 1130537658700693552) (lf 15101313244) (lf 15101313244)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3342711) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1135001674298916908) (lf 97318390243469) (lf 97318390243469)) (node (lf 127556839325892) (lf 9298077847537477845046) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389501035) (lf 1062926485121400844) (lf 8389501035) (lf 8389501035))) (node (node (lf 783713206178758790) (lf 89620801896478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 33538930286629) (lf 783712105525526556) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510223377) (lf 1062934733606715404) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 1062939679260966944) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 1245200) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 9298059819944828796958) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 138004279394336) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 8560172052492199690288) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777233) (lf 1008905279020367888) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691389105) (lf 9298023798844391161900) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 891820488761327684) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 4899086343) (lf 89620666875920) (lf 4899086343) (lf 4899086343)) (node (lf 25841409253391) (lf 100065759707190) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 9298113881832055013440) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930401964) (lf 747675606019473422) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3288604689) (lf 14362894422) (lf 3288604689) (lf 3288604689)) (node (lf 103915996881045) (lf 7896125283639350624284) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 891797947900542990) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 1062946276330831904) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 783712100156669968) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 105564793733166) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 1044925283906158628) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301))) (node (node (lf 10773348927598900822020) (lf 1008916274136809488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412128261) (lf 6715425586424339398702) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1044943975603830854) (lf 7315693605) (lf 7315693605)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 85772108546076) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 1008901982499110958) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1071984265065775208) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 89620802109470) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 117657945751638) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436432455) (lf 1135023662786642004) (lf 5436432455) (lf 5436432455)) (node (lf 909393) (lf 8781532962685419290638) (lf 909393) (lf 909393))) (node (node (lf 10182981059645553156100) (lf 954862087988478004) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 10604232734) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 1130517865612050452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 1071971067906097184) (lf 2072827) (lf 2072827))) (node (node (lf 85837127663781805736280076) (lf 11677319184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 117661166649416) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 1130511270421233712) (lf 1040479) (lf 1040479)) (lf 3522845))) (node (node (node (lf 565253) (lf 3342697) (lf 565253) (lf 565253)) (node (lf 59926403915789) (lf 13423018056) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028805) (lf 918833288486420532) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760200) (lf 1130538762775740532) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886352046) (lf 123155772080156) (lf 12886352046) (lf 12886352046)) (node (lf 6510223437) (lf 792718755963994124) (lf 6510223437) (lf 6510223437)) (node (lf 16577896691) (lf 1107967979624333334) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 112161125810252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171528109367350) (lf 9297969747952281223198) (lf 171528109367350) (lf 171528109367350)) (node (lf 189122443133000) (lf 1071941933532561430) (lf 189122443133000) (lf 189122443133000)) (node (lf 8523849793) (lf 8707800041680603316260) (lf 8523849793) (lf 8523849793))) (node (node (lf 855771350710796430) (lf 94566456066064) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130511270958104632) (lf 942181) (lf 942181)) (lf 3309863))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 954858788715397166) (lf 130304812884133) (lf 130304812884133)) (node (lf 614411) (lf 1135007170112225334) (lf 614411) (lf 614411)) (node (lf 8389500973) (lf 7674584201973245181964) (lf 8389500973) (lf 8389500973))) (node (node (lf 95668115988614) (lf 13087653934) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 7379562406379015110684) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 1098963530625744908) (lf 15034097864) (lf 15034097864)) (node (lf 16443547861) (lf 882796790993436704) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 100065759117328) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564861) (lf 954849990877544478) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 135247849324571) (lf 1728667) (lf 1728667)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 918834384642424848) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624304816) (lf 7896107278036934131756) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990891) (lf 1044942876092203076) (lf 1990891) (lf 1990891)) (lf 3211577))) (node (node (node (lf 145140366753796) (lf 1597456) (lf 145140366753796) (lf 145140366753796)) (node (lf 91277957943850287122169870) (lf 1008911879848591424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 891790796242812942) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1335422) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319253) (lf 1071934784021946382) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577650871) (lf 891813885987192864) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349284502) (lf 954848888546885648) (lf 12349284502) (lf 12349284502)) (node (lf 1548349) (lf 11677974574) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1130500274633703462) (lf 16980386013) (lf 16980386013)) (node (lf 3408145) (lf 9076843033735778336848) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682161262724) (lf 1135019264605519888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 9297969756748374245422) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1071965573368102982) (lf 15906709733) (lf 15906709733)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 864778000074801182) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 8264961099116549947444) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000833945388945089052676) (lf 98966986489908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719405) (lf 6420178592157042720796) (lf 3288719405) (lf 3288719405)) (node (lf 6376005647) (lf 90170356359204) (lf 6376005647) (lf 6376005647)) (node (lf 7315726417) (lf 675621310113693716) (lf 7315726417) (lf 7315726417))) (node (node (lf 86321931657349) (lf 918839888039215168) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015642742935) (lf 8264916051025648255006) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130533258775068692) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566573) (lf 1099008059235991584) (lf 8389566573) (lf 8389566573))) (node (node (lf 846763051944411276) (lf 13690830864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130517867491098672) (lf 15101321375) (lf 15101321375)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 15033630816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 860233) (lf 1135006070600597556) (lf 860233) (lf 860233)) (node (lf 1925227) (lf 8781289767206029213708) (lf 1925227) (lf 1925227))) (node (node (lf 2080514063) (lf 107212853723164) (lf 2080514063) (lf 2080514063)) (node (lf 12282405043) (lf 7379472334386467536924) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 1130511268005314572) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 8707745990788493377558) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 116561319805012) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 7379562407478526738462) (lf 12416639157) (lf 12416639157)) (node (lf 614427) (lf 91269867290656) (lf 614427) (lf 614427)) (node (lf 1024097) (lf 9076861023945032040484) (lf 1024097) (lf 1024097))) (node (node (lf 8191210140077751713934) (lf 900815587817930768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 8264952087519248678956) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 1130517868027969592) (lf 843843) (lf 843843)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 8707655931444491223180) (lf 900818891721736244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 900825487046672448) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 8707800028486463782924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740181) (lf 864776898818342940) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 698140415144149006) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 1062940778772611104) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985488007) (lf 116558433779728) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 1134993975972691998) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 8707755023276515573828) (lf 3178761) (lf 3178761))) (node (node (lf 1351843) (lf 900825483422728208) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1071964473856475204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 95668450738192) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 963880281621315656) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 9298167929425630068808) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 1071934784021987342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 1107970730014720014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577798329) (lf 936856480001851424) (lf 16577798329) (lf 16577798329))) (node (node (lf 253979) (lf 10603446288) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 12080627764) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (node (lf 3490067) (lf 9076870070726705397868) (lf 3490067) (lf 3490067))) (node (node (lf 10846928735012479320070) (lf 1135030259721961488) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7896071250339426730030) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 774704908015599644) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 900815591442022446) (lf 5839069255) (lf 5839069255)) (node (lf 15369543845) (lf 1071971070926241872) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 112163272884240) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 963882480644571212) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629901) (lf 8265105227498765598796) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976937) (lf 7674593210272011567118) (lf 7449976937) (lf 7449976937))) (node (node (lf 1220629) (lf 900815587818102830) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 100066161770526) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1130494775867523092) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 936857579513495584) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269899) (lf 864777994168942608) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 1134993977717522462) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047028807) (lf 7822284277342989189172) (lf 7047028807) (lf 7047028807)) (node (lf 16577847527) (lf 1130537662727225452) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288702993) (lf 8264852999531353325596) (lf 3288702993) (lf 3288702993)) (node (lf 6375923727) (lf 698139315498287116) (lf 6375923727) (lf 6375923727)) (node (lf 860209) (lf 7674584206371291693076) (lf 860209) (lf 860209))) (node (node (lf 117110136316053) (lf 107215269642304) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 7379481342685233922078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 738675561106538518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054572732) (lf 7674638258362913259556) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1302559) (lf 1032208) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 138552693194836) (lf 4228309039) (lf 4228309039)) (node (lf 794657) (lf 1071953478740197424) (lf 794657) (lf 794657)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 954857689203769388) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 8265042165009354391606) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943787) (lf 828739301008474124) (lf 16040943787) (lf 16040943787))) (node (node (lf 81604190059559036492267526) (lf 878307491057238046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 7895990175650529263644) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1130517865075179532) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724904574675183108148) (lf 882795691481792544) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10256777044239291965446) (lf 138551552360572) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526453) (lf 7527172388865490616350) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 107762541953056) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075))) (node (node (lf 53328528793617) (lf 864790088797028368) (lf 53328528793617) (lf 53328528793617)) (node (lf 4362543153) (lf 819749698637578284) (lf 4362543153) (lf 4362543153)) (node (lf 1990885) (lf 1130534360702631992) (lf 1990885) (lf 1990885)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 918834389742878774) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 918839885556187200) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 675618011578810382) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2214731789) (lf 13691543628) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 9298059818845317169180) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933445) (lf 828747553117241358) (lf 5704933445) (lf 5704933445)) (node (lf 13798732086116386258998) (lf 891809487940616224) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026202252887867526) (lf 711654505045000208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 117659287601196) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 9003074065242245660740) (lf 3326217) (lf 3326217))) (node (node (lf 55528894341157) (lf 105561572507664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1130538759554515012) (lf 7047258149) (lf 7047258149)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 918820096091717660) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520135) (lf 954858786970566702) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 1130538760359821392) (lf 7047274567) (lf 7047274567))) (node (node (lf 42333143932939) (lf 10939777040) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781442908838841073806) (lf 1135023664531472468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1135019264740130892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909417) (lf 9076590795872761413646) (lf 909417) (lf 909417))) (node (node (lf 10182981046450943836164) (lf 864790095440904244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667543) (lf 1130511268542185492) (lf 7986667543) (lf 7986667543)) (node (lf 1040507) (lf 1107994367903711264) (lf 1040507) (lf 1040507))) (node (node (lf 33537050976269) (lf 1134993975837704208) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 12885934144) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1130537658029604902) (lf 778327) (lf 778327)) (lf 3440925))) (node (node (node (lf 106501) (lf 3211625) (lf 106501) (lf 106501)) (node (lf 59926672416805) (lf 12080840756) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416069) (lf 864790092957876276) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995961004) (lf 105563585773596) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407054862) (lf 137998104789004) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1990771) (lf 828744798566613014) (lf 1990771) (lf 1990771))) (node (node (lf 7822122132367603810436) (lf 1135017070347386952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 936833944711200790) (lf 6510256201) (lf 6510256201)) (node (lf 115457101795695841518534718) (lf 8781532974780047196196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 954857684640038928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 138553498501216) (lf 8523341871) (lf 8523341871)) (node (lf 15101313232) (lf 1107982275759226928) (lf 15101313232) (lf 15101313232)) (lf 3162407))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 130304007577765) (lf 94568201568300) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557309112518) (lf 9298113876334496874550) (lf 127557309112518) (lf 127557309112518)) (node (lf 59930564993069) (lf 1071933684510359564) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 86871016292486) (lf 107212987940894) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 7896017197248293535772) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1130533258238197772) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549861) (lf 1098968476816801824) (lf 16980549861) (lf 16980549861))) (node (node (lf 87421443301511) (lf 94568200896528) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 900806795349000222) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 129752774836256) (lf 2056415) (lf 2056415)) (node (lf 3285391) (lf 8560181059691454447664) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293661) (lf 1135006070465789968) (lf 53330676293661) (lf 53330676293661)) (node (lf 869299194305118384) (lf 864785694911365164) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1130512371275055172) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 145136608657412) (lf 107212852920336) (lf 145136608657412) (lf 145136608657412)) (node (lf 34637770711055) (lf 918839887301017664) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 954868682575216704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 792711602964267022) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436088337) (lf 15033720928) (lf 5436088337) (lf 5436088337)) (node (lf 134702859460773) (lf 8265060165114212745244) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 936833944174329870) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1071953475719790624) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338640532) (lf 864776894657298448) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 109962840309806) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1062939682415673380) (lf 8389369885) (lf 8389369885)) (node (lf 3260685) (lf 9076734941847163109446) (lf 3260685) (lf 3260685))) (node (node (lf 99517413499013) (lf 1135017065582231568) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 7084360467899201519662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1130531063107223622) (lf 7852564549) (lf 7852564549)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 10604445726) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 1135002772065714222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1130534363923857512) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 1335448) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 138548666679420) (lf 1450033) (lf 1450033)) (node (lf 6376005703) (lf 1135024762298269782) (lf 6376005703) (lf 6376005703)) (node (lf 909361) (lf 8781587005880947834894) (lf 909361) (lf 909361))) (node (node (lf 86321931657363) (lf 963869287243235380) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 7379472335485979164702) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1044920335634071572) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 1098992666072973344) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 12214255632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 123158724870216) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 891809493645049904) (lf 778271) (lf 778271)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 13691453516) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094345) (lf 954862085505450036) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 5460875833932270125068) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707908) (lf 1008895937198424092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12886352044) (lf 138548935098396) (lf 12886352044) (lf 12886352044)) (node (lf 663629) (lf 1130500272888872972) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 7674584207470803320854) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 112163273293900) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 171528109367348) (lf 810734802801426462) (lf 171528109367348) (lf 171528109367348)) (node (lf 189122443116616) (lf 1107970730551590934) (lf 189122443116616) (lf 189122443116616)) (node (lf 1040481) (lf 8781587017975575740452) (lf 1040481) (lf 1040481))) (node (node (lf 999886538786652302) (lf 810743593928343568) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 8264925065921484406828) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 891813891691561016) (lf 827459) (lf 827459)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 963865987970154542) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 7822320312737077985344) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 8707601870102859120652) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 12080930868) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 7896071240443822080028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 1130537656284774412) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443547829) (lf 891803990382395424) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 105563317338128) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548467) (lf 963857190132301854) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 135250333057056) (lf 2056395) (lf 2056395)) (node (lf 3482023) (lf 8781532985775163473976) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516209168) (lf 1008906378532012048) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115624272048) (lf 9298059827641410191404) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925315) (lf 1130531062973005892) (lf 1925315) (lf 1925315)) (lf 3277113))) (node (node (node (lf 145140366835718) (lf 94568939094032) (lf 145140366835718) (lf 145140366835718)) (node (lf 97318524510351) (lf 1135012669415194688) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 1008911878103760960) (lf 121510062301381) (lf 121510062301381)) (node (lf 909359) (lf 936826793187606542) (lf 909359) (lf 909359))) (node (node (lf 1543675923) (lf 1597566) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9298113862040845713436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1071941932995690510) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 1071957873766367264) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12349284500) (lf 1008892084880637968) (lf 12349284500) (lf 12349284500)) (node (lf 4362575925) (lf 109963242962996) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 882796796832153638) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 9076861048134287851600) (lf 3457297) (lf 3457297))) (node (node (lf 8412526040113556504708) (lf 112158642372624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 810743598894448686) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 900806797093830686) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 9297978767246163886132) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 1130538761970434152) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017446539126980612) (lf 112161126023244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 7084261378811794538524) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747471) (lf 96767426125872) (lf 7449747471) (lf 7449747471)) (node (lf 7315726385) (lf 792714901499150356) (lf 7315726385) (lf 7315726385))) (node (node (lf 99516339658901) (lf 954868685058244672) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322647) (lf 9297933719155262193694) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 1071941933398343700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852565098911132447113276) (lf 1108015258624950304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990878240020267148) (lf 14227767312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 117661435084876) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1044931880975925296) (lf 14967038111) (lf 14967038111)) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3195253) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 16912679036) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449976939) (lf 666609712812425228) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154255887) (lf 10940039198) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 891797947766325260) (lf 794705) (lf 794705)) (node (lf 2007157) (lf 8560226081394077073430) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984211) (lf 117658683949142) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719513) (lf 7896071241543333707806) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 137999849668640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024065) (lf 7674638259462424887334) (lf 1024065) (lf 1024065))) (node (node (lf 18144022470673) (lf 918829986595848208) (lf 18144022470673) (lf 18144022470673)) (node (lf 864796144030826654) (lf 9297969755648862617644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843811) (lf 1130531062167699512) (lf 843811) (lf 843811)) (lf 3506477))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 918833290231250996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 7822338327135587500096) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 8781713105571002810380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 7527172387765978988572) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 85221680873486) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1071947978161569824) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 117657945423888) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 792723704772952100) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 8781541999571487998020) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 918839882200645648) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 918828890439909420) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (lf 3440955))) (node (node (node (lf 80396297311661228071944203) (lf 98966985670672) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015240155279) (lf 1008916277895102536) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 1008916276150272072) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1098956382188863502) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 94568939765804) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1008892086894460956) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364884) (lf 1130485979774369812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 1044942872669356064) (lf 16443580601) (lf 16443580601))) (node (node (lf 221203) (lf 774706000279355408) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 109963377180726) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 936839992360697894) (lf 16980353229) (lf 16980353229)) (node (lf 3522835) (lf 9076897092324469669996) (lf 3522835) (lf 3522835))) (node (node (lf 10847144907794593103878) (lf 123153758814224) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 8265006131814288850990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p28779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c431a4ed786661ebc42887d28db71b6c3934ed581fa04ba756c3bd0d0111ae229856108d502de0a9859f037902ce0598011016d131e26381c701e53aae1dd8f988a7305f41d680c5035906e60c181b888e3085c156829088db11b429c84709ccf284463b873118e9284639c873f19311ca650881cb14e90f662bf8728826f1c5439387290d6a17f42ee41318262004c09b43d787b20d541eb4e6580920ff2692c0210036167c067474b8ebe1d26006874b0e9111de0338476902f0ab47d9447787c21474316841a841f17e41fd420b8bf618ea06ac5331fee1d8a004c05100a6015402780e701d2002473a8eb11dce3b5c026827b03be083c3158f0d01aa082a20ac5e703d5035606a8151145a19e4520420f809a043e0ef820e801303a4073805100a6013c02683e1001234947338eab1d5a09ec31880d508363f6c2cf83bb037101b60ef8e6480130f8407480e701d6014c027804d001201b47748e771db210543188ee51fb501b600480e901ce01b4029804f009a043c20a84771dbe18a47f68ff3087e3b5223bc04d0c6240647ed8eeb064239e473e8e810c1a3fcc33f843f0c8239cc7e28e7a882b105473682811dbd105613e827b1cf9043e7378ed31dde0a1c775400981d2039c0758053009e01340048ee91cee3b6413d800b83be18c4107400981ce01b4029804f009a002c0048415021e40647758e78882b3fec76d410f83be18c413d8e790886043c80a400980160f8423b80e700da014c027804d102e00247368fed01aa3b5421f841502be054c5324009809a18c40048eeb9fb618c41f08ee581aa057c20d4817801603a4073806d00a6013c40b8fea9ccb0c54108481784f618c4026800980123fca087cffd042100260ef843f1ce600247eb88171cd611a47328e7b008e093c30081f280170f8407480e700da014c02a804d1da618c47fd841b1fe63bac283843f0c163b94004800b021e3b1427284e91d3e3bc407e804705e204cc80781591fc140660ef8625041d405e27284009f971ba42da86348017002c0008fcaa02b0f8422186230831404e15e8324a023012427c8132903340043ea474f8e9e2064299500781fa059a7fec159146934fe41b87d688ef03a4073805100a6013c02682fd1a7e11dc7338eab1d5a09ec7ed4d3f85fa03a4073805300aa013c0268e751dce3b5c13d8d3d83be082a23bc0e901ce03ac0368053009e01341f090111db234f47368ed31a7e401c06a80d1036600440438fed1daa10fc7f984150b86145c1ff84770ab53fb60268ffb1db60f847f68edf0c52106c28e8ffd0c1a3b82803d01100a6039c02680eb1db2013c7368ffb1db603a4769806d05023b7c7f5cfed1fd610fc80386871db93fb60268ffb1db6182c1f08ffd0836170c2e6862d1dc23fb422d846900123b74761824f0cd53ff60268ffb1db61794283851d1ffa3b82808c2fd009a077c405500f8c620f8407480e700da013c0268e6f050e3fec20d8eef1dd6141c28e85e50c163bcc7fecfed08b63ff431a500d87be0774025802aa0170b841778372a01311047fc44818bfe1204201500788f213427e3d0070c69210e00380011f8d1e0642987808ea31d444214cfb99f633dc2ad5007a00220ba802c60700960ffa801c8250fe5043e27580070002043a7e3c1131f8e14ca800c8530f4d3ffe28385329ffb20c43a784d31032168429a4ffb88863fe63118ff28f5b13ac53d40098c16179400480011fae18d404b883503d61d4e3a987ac8113061c044481789d6002c00085e50c16205a7e5c5e5102f18d47e183f2821f14cc7e5881710a602543c0810e9f8b11a47e24ff7906e20627fac3e108293fce1f084169fcf0f847f34ff18eae1e727f7c6410cf53fb63068fc49fd739cc772827b1da93fa640388549fcf18c420b4fe58c5e08427f1c4cf0b551e4e2bb8792824b0e540d0411b823604940154fe19dce3f6c76941a18afa06827efc3e108353f761f0863108353f460c08fd09fb7077c31882128edb211c3b64fd9871a0f527ebc60b1f893f561a58a409f9f06047e7480790c2201a3c1c8370f053f1e7e387809fa71c54394481390a61fba405c63104211d5e3ab880a8f7721643dd47558eaa204a7dfc1811f7d3f462c08fcf8716068a7e6c7f3104a1eaa7e5c00b00020fbc2998fc98fde3f1e42988169f1716047c5478f8f9e213c3c74fbf8b063efa7e2c00b000217941f886351f871fbc429882e9f83060c0c380ce9f7f0e640d14fbd8c4e19ea2e7c5cf0baa19ea7ddc5c30b8a19ea7dcc75910b93ede1d88b389f6b27c40df8b4e9f670e241e7432d865a3ec61b382949f5f07840f183729f5b085c12f4fab8f5e21443f64fa98eae1ddc079478d90b21e323e6c8590f993e9e32a823a9f4b0af47d1c217071e0dca7d0c17b0ade064a7cfc391023e3e0a7cec0c513113e6e0d1819f072204ca7ccc18302a206e27cbc60308013e563d2868390a21eba340c6810b9a1a0a414c6771cf91f2605d8e6e81a7034c00c80d48eb71d6c3e447478e8e20a42e04f9382aa05d23e2c83b0f891f0643087c09f2303f401541bb830606ea42bc85910ad3e3e3f4879790c21e5a7c6c8670f3f209c3cf4f8b830202ac3c9c39503451d663ac87929f1305ec04981951f0f03cc7c2c78d10b21dd20d0c181024206827c1c18103413e06324836d0ab5) (q (ReplayFast.packedGroup 6 0x1894108806d05fa3adc41f8f3107c2105c02890e2907f186441f50e7904a212a3f9c1df04211b0e01a84e921121b0c3a8c7510fe543963af8070a1c700d484490d7a03a01c2858c5f91e5520fe02a83dd0a1a10243fb87fb10a220dc3ae878700e2000c0a246eb9e661bac2fa90b121ae3ca437f8f39107e3c9402980770ebe1d9c42987e70fde206c843483f8dfa3cec31181df04220d0c41f8a40a1af17d4000875f0ece1d9442987e7104a1fbc40d87b521c63c940ed8053210e3ce437c90dd1e75421e31190d708823cac1ed8035210d435e1f0841921ae3ffa871c62303be438c10850b7a16e14d286bc4e521ad438e0008765104a1f64870c2fd066a0f2476550cf83be00043af88530fde188c8678210a1bf076c02990dd8c3640c203cc6410cd5000603b800100f1436e18b8210a19b0f6c01a83f2a1631bac7998f3100aa42c479281db0c3a42e431080770eca20943da81ff218f099482f86771e6d401e0b69006a16342c479950b584220bf419a83c71e4e3fae8639018907f1cb47f78f368dd73ccc79a90b507c21bac7928053219a3ca403b875f10a620fc37e86ff1e763ce4358871d0d86139427484ed1e563fac75350cd80a6188c1f080770ebe1d9442988250fde20fc3da87d921b60c0c1828eb71e76147486650db83b60f8410083330b76186c79d86f91e721c7416986c31d4e13942748f2b1fd711042fc8feaa1b3147475b46eb8c46077c3758f2900da3adc108805105fa0c5c03b8f3b0ece143c3f3881b109a14d4373834306821cec51946eb83be3cd4375880aa1af13a42768f2b1fd63a9a86ac78d0f31434e10f83728dd7077c31183e105fa1bac75b831b063a434c20bcf2b0882105a869c03521a601e480ed01d0fdd434e6b58d6907b600d41f983f109d601e427284691d4e1d9472a80fd104a01043ec802b0666020c163837321a3066409a46eb85fa014403b875f0ece1d9442987e7104a1fbc40d884d0fb20cd48678f3b0a1e14d439d86e78dd616ec37350cf8c460f8437a90cd8df2106479c84411e56432e01a9088a1933a0c0d48ecaa16b42d479950c7a15a09ec862cf3709523a0a861c1db0c3a0802860c62500d942fe0ed83032047408c03b50bd84ce07fa85dc26501ad42e679880551e7642bc3fb88510eba01da85acf311e6a42c4792861d03b601541ee80770ebe1d9c3b288530fce209441587ff0f6a42bc204820103fe3cec28382fd04ca42d285bc5a71d9542d63108f3107ba1bdc2ea86af0cfe170431f8f36a1670d0c51d50b18c4a077c798805500ee1d9c3f387ff103642bc79d90b11d6e0c8410850b19d963cc428685a70a6942be1ee86190a161022856c27d203141560ed9054a15720cc31a50a98c220c0c836901b212d429e12890a584820dca851c8250f69428634d8f34a13f094c058845b090a3cac01a83f0a137003c00c85e1213542661299098a13b425c31a909b9e6a17941298f2b2133121405850978bc218d284ac1db0c3a10a41ee8e831d96038403b87670eca1f9c41287ff0f6a10240ff84a90a16099479b8f3b2127189c37b85d50d094246765908f80623a9c07e80351e560f7c83e802d1ad635a407680e11e4e3a0c040802b03c607848468373036209fc822508d84a2066482e508b84d207fa844c3db0bde421e27483f28a4b069c3b1807500ee02f483e90371d05148e291854b0a493f9e0348fe6a10b1ad430185dca10713ac1f94f9787be3e5a840c051028a000c03a507f861e41b283ec033005e3952835c3dd0812050c83587faa0f718642898408a0f3419402a9077906641d603a832b904a1d92194c32906be0caa02bc0570352050a772c1d91dc941b60ed906ca0e7099434050718026003c0b04163801e058a837c1db03fe408403a506d8c220164100441387c2104a835c8370f0d0bee031841685f30bec1ab82f8a0d315c42cd85aa901701a4405484582a6167c29041698b821b944158853108905960b4801b02c919be07e812c8cdb19bc2e2866c90b7216c3dec83b0f79419e57f873115f941963078634a0c7085413a50618c0e07da279c4f30ab5417e320867ca0bb0204056505b87720c8a82cc0fd02c541462619050a0af3ebc01550558f5e02fc0ff50538e6e28a2828c0bf0cee3a5a827c3b707a5413604b8aeea0971f9c41a41eb83b200dc11a81eaa09303f4099504781020342822c0810199410e04080b094171cdc53c45b18c5e084a238c3b508e108660688219010209822d7c5b10a8216ba434c8690fcb0d4c3f587e4834706040d147298e5207440e68a0aa08341040e281cb1405410650581bf143940fe04080aea07b061c0c080aea0771fe481cc853107d40de04080cea06b0b74096503383c208640155031860a0802817c3b5079d40b600e85dc9ffb0ab47fe502b87ba01742044841906e2102814c2bd06e5409e1ad836d04b140960ef862b0bb93d1602980551e89408e10090218d061d7280fc0730f4f1e9c80ec8530ebd1f2e42387caa0371a0c416501580e6403e3fb88510eb91ae62ee87170d72156a7fec96913323fb60e0897c9fd701242004fe187b60fc27ebc7a51f8b21443fb4fb38a9215642454f99860a2dfa778c1d903d53bae0c5896892bf252c0e0895692ab257c4aa8141129510b61ed85e5085a0fc2772c2cf0bce00ec0f64edb8bca) (ReplayFast.packedGroup 6 0x178c79a8f39210a205632090b08f133ca402b86331e62113c02a87891d6e205479d8c051e4a439c496c07500023b2c84780e100be3a0a40ac05500ae183c857850b0ffa1fdc496882510a220cc3ae88150c6a3b6c03a85330bbe3cac0169016980b3cc479990a11e4d1e26798805500ae18cc2278f331e4e16e42868f2521de427c6024307860e1e247e5c60d1f9543d627783f387b60fca879c629216143c60ed82008bd3076c30885e88487190c12150ef84ca015c30783dd00aa10243fb88510eba1fe442987ef000201d4016800320fa41ac20bd09b034e02ec20b50e783b6015c30787670eca1f9c41288350f6a07fc13290971e6a19dc79b862720bd431606c8072a143427c85050b18d1e3cda850c06503be0c842d8509f84f609f4862509b9e663c9c02b80192136427c85050818c22076c10087b70fce3f2e41a884d1f95202e02b843d03be202c86d82fd21623adc3c4c7e70ece1e2484050b1909a20d402b82fd062e3cec3068fca828f014487081472161404676d86351e56178c79c82eb2021436e0ef90daa167077c40583171e76143c85950e1806201d2848c001212201d286ec50d0811422e0ed908aa1b70c5440550bf8c22170285ec0e900e542de2f19064a09718bc86d4f338d4e015a41bd04b0ecd1f5e80e807480af3ccc41b862300ae107421987d6a16303dc0a250a3a04201ba843c62320af10747f9502387c2019c28e841890c315e427f48498c3e18ea3ebc7d71e5520de798842900ad1f6e1e283348faf17e431d47b38bde13bc3634787860a3b5c373477190a21dc2374c02101ad080e43087db06a501de03b87d6828f1e1c03bc8370ec5015e7998077009a015c034806700c63c9475b8e8303b6408c37e86ff1e763ce4187861b0a1e1ac43748849109a20dc3f387b30ec61e241018145028e000c05d8070a04701a479281db00c63a0c0338eb7009a3ca4181905703fa1ebc428875d2046000282bc06700d23c94794804d00c63a0c75b90570c2e41cc79b5057a04642fa82ac1db01c6099c000902103f909de275803d0225015e799807700ae3cc437e8f3b04ee43a2818c4ed0a653fae323867e8b83076c85e40579e523cc402680571e4a16e475b805f1d06408c02f8f310c3a0f7402680010ece1d943f388250ffe1ed420490c30a0e0bf484a45b98a1a16e202bc04d00ca018475b8e8320463cc42868feb00063b2c02b85a70f12170429a4feb8a1a01c43b387e7103642da425c5f500f116e61ee861d0b7220ae18190c28fb3077c40545058dea0ca2280c5010a861412372c05d0dc917063f3881a88030f7c20045b9a14610220cfc57d033d14961b3828a882f4114741421190a21e1203bcf3300ee170431182110bbe105c37f8f390bde438c79544179e523b2c2e084170c460f8410885b90b6603840768e831e4e14948768f2500ea1d9441287b50dce080479d90d90df2106479c84410bde3caa30cc5b90b6617a618182008b833cc402a85c11e6217a472a907d105517a67948f3100aa08442f48eb71d9603b484786188bd3177c2db85b30a1a1f642048f3b0fee1be44288f39102a17a42f785331e6a3cac27283df008a1214201482b81d2186630c8f268dd70f7c02286ea8fb316dc2da85b30a2641ec18387fd21ce1ba230cc2110b6618647f58f248dcb42bc85186e68c33015403a875d10a2415474190e1010243ca2e0c6fd1e7642bc13bc50b0fee214440a90b6842309dc29282111e521bf437f8f3b1e721ac42e08f31082e01d43af876710a61f9c3f7881b206117061ee90af0a1618643fc87fd10a6209441587b510961b943968f370c3e42b479281db03fe1704132863d0cf91496029804f21de3c92108c5251e62105c03a8765104a1ed482b8f3b0dce3c9487882111ca91b9e0ed90dc84231494798841700ea415c79d8765104a1f643b387e7109a188c13b8d6b1ad2077c1089019215a0bf41dc8f37066a0f043738eb70636429c15b46e78a1e1cb437350578ece1f9c40d875f10a61fbc20b86f91e7240c684390892161149613b8feb1e4a43cc818861d00aa35ac6b48081208e438413f8075005a000c01a80310a4a3cac7538eb707be03f48469056a1b30c1418190d91e7543ce72a80e71d95105e31183e1006a105a878c0e901b23c9c877ce8321db09ec80c50eb8ba2174c01550e183b61d9441287b503fe42e613280d0a16b0f74187907b2186428e85187fca0633a0c811c0e11d9520fe1f085f5008a1104375c48507fd149630e8053060614340a2906b0f0e20dc29242779e4e03b476540779e6601dc375424384ee090c042822080ef16e42da85b320623cd485a8f3b107e3c9402990231e521bfc85c8f3907c2188c03b85ef0ece1d9479587e7104a110442687b5083207fc28382650dca1cb482f8f36a047014c1829022907f42d4870883f1e5143860008765104a1f6431281df21c20842867c7370dc9431e1e3833488e711cc2ad50b580021d9441287b50b6640c479a90b51e4a014c2dc81ff0c42431a85ac6fd1e5200043b288250fb218840ef90cf216a3cc2818c5b90b6a16cc2f485eb1e723cac37c86ff07be3cec79480010ece1d943f388250ffe21343da90e91e6211048758f2500a640c2875c1df0c4a106428386e905fa0842874c055215d438e220863a907f1bfc79c8f3b03be))) (q (q (ReplayFast.packedGroup 6 0x20361ee907a900b017441547eb81fe40d220ac1d908291b6e38a86da88d712d4235419382f6064a0d6c17d03591c7e386871e83d307640f441ed83b207b20cac17b0329065e0bd8196832305ec0c843ef87b60fba0d7c17d035d06ae0be81aa83fb076c0fe440987ba10220ffc1db03fd1cbe387872e8b6b10c42da40fb8fd603ea3d0c7eb0f411e563f587948ef31fac3bc47df904e1f7a3b4c8270ed1200e413880c8fcf209c40247678fce1d9a3fec8250ff901fe41d807e900320ec401477790761dda3a6c84f0e991f3e42787ce8fbb21643ee477b90b21dea3f1c85910011e8e42387a28ed7214c3b5474590a21d12359c83d0d6514fe411853e8fc3207c29f47df904214fa3eec81d0a7d0d4e3f183528eff1f7c1a9477d8fc20d4a3bdc7dd06a503ee3bf80fa8ed31df407d474d8ef603ea03fc76900fd00363a6800c8e8b1d14006492d8baa19a20cfc181033d23be3148412909b01748614835885243a217dc3e105f5206e0ee906083d717b40f540b7830602da1ecc71507b114e62cb8538902f0f7c7324815876a205a107c3df041d2046312820a8f2706043c946bd8e2e1af2110c1e1044108360ef820c88b30f8c22c419d830206720d2c181034907de0ee81f683eb07740fa41f183ba07c20f9c1dd03e50ff61ef83fc88070f7c20146498e321922393c7150e4d1c9638a87248e471c54391441987c21062162c1e3058906de0c181b6837b060c0de41b5830606d2395c7150e550ffe1ef83fe87f70f7c1fd421380ca084a405c62d20451fde03290c08487078412147ef80c243b23dbc0691fb51ebe1ef90048f0b139429b476588f60ffa375c4dd0a3d105e0a4802a84c710c420b42018c22076c18b820084bb09741ac82628dcf42247e4853689ef14fc1a984f71041057e218815e8b6b00f40af45b1804202b228ec6291fe5146e2ff86ea8a2f0ee47d244f7904e1f8a240c62b0cf511ce163813287e300e404b83f0883719042ee4417807a3b6c7e1815e86331b9c18bd01b0c690c1e00880d08427077c1908fe4828f077c18b862f0419050e0ef904a80af015c21e800480db2164408400584263c94029805704263c94308831907c201b42398ea7000a3adc28b851b0836428402b4005828e084c79280570c223ccc79390a11e56001431a90970bbe178c79a8f39102a41f41838074800b11cc753805700da084c792861121423cac02481db0a0e20bc416883310a6214441287ef0f0a1ebc3b281ff00ea00041328005000641f420b814288e701b418c82131e4a015c308850721c21d9c3f3881b106a213429a86350b6a11cc75b851d219e3cea239c06d028e084c792805721c21d9c3f38507103640c479c83078eca20943da907f0df63cea109c319028e01b4283880a82bf0f6c2f29082828f01b42838f331e4e015c18c8147009a014c028804f1e4a3adc74181df0c62147413d8f3b04260bf40af8fcb0fce1d9c0008009208a39520a3c31907c2015c0368147060e145c28e851b1e761834850841b9e56106c41988250eca24b220dc04900ae35ac6b48635212e177c2f18f351e7213e4201848108e50c1e794831900ae01b475b83071e76106c20680691e4a436437a8b7e883701b402b8f2906323adc1838f3b083618b41f08f331e4e13dc2d8860b0c223cdc792827d0d0116c602b90a1180a3caa27bc0571d6e20b44198851104a1ebc3b285e900ea00048428f2488373ca40ef8f2521b21bd446d41478632015c03685071d4e43843b387e7103620d44268535028e147479d860d0c6a16d4867414780da141c79480571d4e43843ae88510f0a1d9441287b506323ccc7938eb7060e17a40a380f71e763c9417e814303be01a42d8827b21910c6602b806d0a0e18cc798844f07ba183c02a840921421ff43fb8f2b104a2144419875d0c6a425c03a85df1e6a1bac83e406d80ae13dc477806d1e76183418c816d01fa106c03390db200e3c9417e81db00a608043db87e7106a404220dc05700da3cec3198f31089e142c5ca431991de01b479d8ea706323cc403383e100ae43cc20d481580ae094c24288150cd50c6602a90af201e4382036c8ef09ee0c640368ea7200e0134033806500be3cc484a8f2480db13dc47780571d963cc431680670df601b479c8f250bc6184441bc0530c6a20dc8704ecb8062015c83c85e3211d23be02b8eb700a23b2c79288ef1e76143c187908091df3adc47784f700a23b2c792909100ea41f4016800500ae18448508f2b1e663c9c316909d105e214c3f7909b00ae3adc477862d1d963c94308805121423cac1ef841aa13b0f7c02b909d00463012477c0570c6623ba848c0570c221d9c3b287e7104a20d43da863520fe178c79d908f8df63ce2765c4f700ae18cc85988ef9e62113c2868b948f130f7486e44f780ae3ca43c483e1213e019c27b8f250c22014c7658f3b0c5a23ba765c05300ae18447998f270dce0c143db87af0fce214441a875d0fa6425c03a8335211e3cd2477c05721423cac4778833104a1d9484848ef980a16bc76585a711dd428601a90771db5427e79480571e663c9c75b805109ee3c9418185e921521ebc79a88510eba1f4c03a8335211f41f41e08253056d0c1e2878306a10b41f47998f271d960384741901784f6411a27bc78900d23f72279c4f709e5301602b8635212e) (ReplayFast.packedGroup 6 0x66c7a980e3009e3df42548f711ff201a40378f490eba185c341881e9ffb019c7fc481988b611f62f98fe084ff188c87742198c2e00bc06c90fc8337066c10c8f7708fa09fc2fc8f7d09324362246c5f103d909fe7bb8e631ed2123421790b8843309e40cd8e6304323da42fc8ffd05f508660cd8e63005e09fc3eb90811e7a17cc23e819b1cc600bc13f908904323dfc3af85f7200218ec778862307e220647b8447da1023cf423e906b1eed11f620e819b1cc600bc13f8f7d01d601cc3af88131e4e11f47b44f278be63c9a835c41d20d542060cd8e6321ce42047fec6231ff942062fd863b22063ddc873906b8336398c2218ffd9ee243cc40c48998dfe3d6240ccf7d0c2a066c731802f04fe01cc3ae84a90d063a6c3f78f490cee07fa23ec44109323dc217dc4450c75094615e8326843300bc03a806f083a108406c8f711d36188c17d419b833600b401990bf1e79066e13f8f7d08fa3d2430b819b0eba01d420e90831ee2188c17d863b1d3617ec1388f3d221207fa0cdcf7d0c2e066c7ac827f0d0642cc0ff8ec104ca09c41588e9b049a094402f821888fb066c7ac910504fe3df431287ef1d3611f403a87631a7e12a47b884430fb2204431d82fd1e7a17dc19982d11efd11f6312841d2106204431d8f711e7a177c2fb87d91efe0bf416881ed079b2064199427f80a6013c7a487ef1d35066e8828279033600b4022804300823da479e8ea909d617cc840908f04461fd415b8767069601d451a80550483110c7b8419ba20a09e40cd8ea9048228d42228f6909d628e437f850084f3437421991008483066c754803106960ad415b8223049a090479e827904fe3d2474d8f1f00a643d4070806e84830d2c15b82511132441423e819b1d5200c415a82b70446093412083cd1e7a3b043fb8f49052a014c87a903f00ea15dc20e84d69133066c7548031220a0d2c15a82b7044609341208f3d079a3b043fb8f49052a3e0c02990f5207e01d423d881788663da21e6c24d1e7a088c01880f70dfe3dfc2f884ed05aa3bc4835811285bb13ac840419b85ba06640cd83cd1fa60d2c3f5ca3f0e6229021e6c2dd1e3e0ad415b80a3079a226444b894d146603840e281d11d36285c51e80cb04fe167401580fd03710f361268f3d00663e2c1118199034205b476080510dfe3dfc2f88ef10f560cac03a841d0866205c7b442dda20a3c7c7be87eb02da3b0402882dd079a088c1268f3d00661bfc1a58f7f056a17c41328ffd1de203843d28e9b0d061fbc7a4905d8c2e07fa1e6c34b056d0b7678f87eb02da0b7415b905d079a06d216ece2b1c5e3c7c3f5816d0446093479e803306960ad41de90a7036a06e416e80ff207e167409a847b09aa13947b4841d21011fae7178e2b129a28143f580e103963a6c519908d20ba0f34852510980661ed4195807500de107484191091ee1420e8418421008a3da2884c62305f6441e8608e9aa20b3ddc881c6951ef943d6019875f20023bc42f890f481df03bc78f51018bf23da287fc61700a6039487ec27121f701cc87cd02103fd43de84490f58dfe3dfa879c0e71e3d43be22182faa1db118c80250e9a1ea3dfa873c5fb21bb107421490d99ee2433e311863aa193019483e50c388820ffa860c0e11e3d420e20e84250842420a85fc24d213d42e62318b90a16f00dc1168ef0a16b00f416781eca167016418190f0a1631a9c7a950a98c0a07d2850c2bd07720c9a7d6c38f1f59427e2fd81f2a13b169478f509b8a9616aa84ac03f0be6423c16790918fea1d4c0f6508f89d60fca842c6d90a01420e7bb8f690bf21d92211c50d08461022840c5f31de23f341f9507d8c4a17ec28bc7f3021e07d428b81f28edb181c0fa400d8eda003283dc60703e53bae12681f28ff7016c286874f8e9e1fea06dce631d523c7c0ce80db1dd541e683c8f709f8f3b942f38fc6a0f3126c7bb506f88b61342835c7830f51418681a87eca097047c1c885811f051f462f3863488e73d4c1409046862300fc1f981ed09ca11ca165c75f0eba400434181ed1de207fc878837b059608541d3877b0fa20c42249c05321c1123624685450925401601e9004a06b187402e8683217207fa602c28718091e264178813097210b202dc05b0f1140c636485dca0470dcc041c2490c86020a10fc21f0bb9088627c84028107020c110501b876e0f52808c6d909f5401e30f905ea00b13ac1f74f37a15e142c79b4fe58aea1c8a7edc26505693f2e02c85e89f930ed41e94fc38ae2156a7d3c5e50c693e967fb85369f37204c4178eda9f2f178c31a4eb780723ada7c4c5ef07e5286e0d48a1a9f030e2c7c14f3b876e06d279cc03d21113cde3fd8ff70a693cd62d98fe09e671e8429f4f3186860ca2795c59d036d3ca627c8f9688af115c0444d679aca359c2ad432d87720cb2793c4631fc13c962fa863a9d9718440ff4eb788c610b2753c70b0d6a1c22741c5ff07fd39962ce81ba9cab0bf437b4d6b8a9613fa6b4c27d180b18ac0874b7f837e2b9242cc6310831214e311841890a303043a4484f80b641aa361c4330d85211e029906e907b10ac83c483b83023e6a415c3811f110fc61ed83f08633184418c478780a61e1a2dcc05d0b71209e38c8f80904b0e0c7d3476587be1d92411c427216d208602790be903f014c2e0461980b2186240ec05d2169)) (q (ReplayFast.packedGroup 6 0x3a6c21e90c104f300040a58f491d36013c3ae832b0d0620cc1658f790c2210f413c90f121fa0aac7ac42cb8ec63fdc0c78e630136012474d819b0c3e17e45b18f770872126c7b88441080213947ff841284f30cac419814b1e92184421e8634831f026c024814b1e923a6c0c78f790c2209e47948f7f0bc610f4884427982963d240c78f790c223a6c20e90c50eba1a0c02790f1065620cc15582791eb10aae0a58f490c22026c02483031d8218d407e85df0bce178c79e8f7f05e213e40fb91111f1604d213cc14b1e923a6c0c78f790c22431419588332239063e74d87db0bf221240cd40f9808a120c1ff40db806210cc847409b9d36430475480db01360f0413c8f5900623a6c027806f0ec634fc07c8f3d066e0b1c1698f7f0c0a07c207cc7631a7e0b3c19b40db81363aa413c8f5900623a6c0278223071203e47bb82cb1ea64304037875f200207a406d8f3c81f3088c04d83c11d52052c7a480311d36013c072806f0ec21f2c07c8f5304ce0aaa07ccea9006209e47ac82231d36013c072806f0ebe40040f48f3d01360e2406dc24d01b5026e75482791eb2052c7a480311d36013c2f485b30b6e21447bb80e500de1d7c3ae90010d0617040ff90f11ea60994136826f05fe0acc111809b03d23cf204dcea90062052c7a48e9b009e0394037875f0ed6076c7148e2d04460934731807d013e026c3a4845d08ca063c07c87e5093a14fa428c5e90b663aa40a58f4900620b2c7a988511fb6211a0f4c2cf03d121462f485df0336107421e88491ef117a675480311d36013c890814b1e9221447bc86111d5209e47ac80311d36013c3ae832b0d0620cc2f48ec120ae20f47b85057833618a403390570c6921464288f7705963d4c75482791eb200c474d91230eba1a0c15a82651ff9448e0279121a18201ba7fec14b1e923a6c0278ffd03fd0b2e75482791eb2052c7a480311d36013c0718267059601bc7bc875d0d0617047fec1fd0c3a0c0c7b88ec108863ff2428c4391d5200c474d804f01ca01bc3af88511ef2066c30f881309363dc48478f6921c717e487148519d5200c40a58f491d36013c072806f065620cc308843b0c6909e675482791ef20b2c7a9814b1e9210f42498e9b009e1d743418ecb04ca3c7c15a803104f23de40a58f49087a124c3af8e9b009e1d743418ecb220e0cac41987631fee1d843d1861103b60f042d386350a6e075c0ea85b70212214288ec63521fb177c2f385e31e7a3dfc0259100a1bb181c87e42cb82963d240188e9b009e038c851882084f300c474d804f059609e403a42cb84f2066c3ae86830ebe204c0a58f4921ba3cf430f832f0062076c74d804f1c5238b488e8f7107ba187424d81ff1eee0994061867f0e92171407b82fb059617cc7b4511d806244842ef85f9223944860cd861f0c761bfc2208f7f21123da286ec19b0c3e00c474d804f0bf6437437f8f7f09da4304038875f0ec6204c7fb90890a6e3da42d182fb1eed447e1958072a23b423c7b4511b8be20b5403791198f4e07b288bc047211944362198072862317cc18850b18b3e06ea0a5d10d1ea6052c74d80e3129941e67b885231d82143451d414ba1623de474d814b1ed217e40cd862b0c761f6e220844520f1052e74d910d1ea6038c027803502963dfc037875f102610cc844414ba1623de40a586ff02e9115e01a84e508660fca0a5c19b0c5601940a587f2863b1adc162431b9a7e0a0e1e38336829744347a990b11ef21fdc7ac80651d36038c0278e2f1c560bf40a5831b1e7a41f401682828637013c019828380de1d8c69f833282970c6c18e819b0c5638bc715814b06e60a0c7f5414b82960bf48868f5321623de474d80e3009e115c7b4803500de1d8c69f87da88af0d6416390b11ef21fdc7ac806503be38bc71583df0bf243d479e82d1059e3dfc754804909f2434401584570805434602090d08a2f181c0258516a1d3177c303860521d23da288ac0470c0a0bc40fa50b1a21a42c2889c5e7216d4446303804b0805443e01a8074a21b066c13e86810335442e3058634a2133df4862510584f60ac2862c02f009e4312881c0fd05ce04ca880c2e903e943f60258400a0ef01440179076a157116c7f04f7d865642aa3b2c43f0ec909062f290e683373df40cd868f1ef1066e0cd8f53048203b478f50c38be6423a853c5f31fc23bc422d822320852d8e2fc84450ec909068538f7108523df48538f710c2a01540cd8f5321863da42fc82411e9209a424c81ff1eee1ed4222832b0eca01cc0178e628483430c7b48f7d214e3dc4120819b1c5e38ac03090f516c612647bb50f5809641f25b1c5f9088a1d947318f531e7a09741168b62a1df01247944765808a1d92861cf7d214e3dc430a80550482066c7a9803500e61d743b186831f8a34fc84590c31e91439e1f98fe10aca136486cc46f10021f82861d0c300b63b02861c62500c21fcc17e87db8fee3d643ed8f1ea17f3c9c7b450b98bf2430a845c6172115429e0cd8f531efa090413f86991eed09061208e9aa14b08b404f508d8bf641ae17381f48483066c7a980e31efa41ac7318241005a00cc01a8f3d1ed217ec846875d0002107421c87651eed4236341908109523d247b8908380d24022120c2411ef9420630b881e891b0b44246506b9efa00bc120c49f095241ac1208f76a0d7) (ReplayFast.packedGroup 6 0x82a06ac0d51d5244547bf819b0136063c7a4805302063dc40d4851d02be3de42f18611008e18d4417881321963da430381f505ce1c1a0afc4411ed2041601a87d7211103560d481031ee2066c314809b1fbe141c0c78f4900a600c40828f6900ea13ac06a410d8062438480e815e820b06a40818f71033618a404d8fdf0a0e14740c78f4900a610fc7bb90e10ec63fdc84e8534820706a40cd809b031e3d247178e2b048a3de42fd82df1d5200c40818105021a3b0414482db05d20b947bf81d303e60bb41708f6907be40cc1b981b106260d240b042ed80620b4e02987d683a700c404d80110096074c7b4428982060b7c7548031048a3de42fd81a90336026c0c78f4903ea00440258f690dfe3dfc0e9d06105c1043616f8ea90062066c04d818f07863d22082c10305be3aa401882451ef217ec0cd861f0136063c7a4861d035207740298e2f1c56004c0fa82db05d20b9408282d31d8104160148021020a1af42ee864706e60a240d880d682070b7c7548031048a3de42fd819b0136063c7a4861d0352014c7178e2b03a601d4423875f04ca1e041768021002603d408180d703ea07cc0d882c7071e0432176c19b0136063c7a4861d00a60b7c754803100ea1d747e284090a0e1a0c42682fd03a606a40bb816685c313bc7c442df848a3de42fd819b0c3e06a404d818f1e92014c023908d03ea074c16f82ed01fa0b843ae846500e90b8607e819b0136063c7a4861d00a638bc71586831f8a21340ff840905fa0994283816b03623fac1b94245848a0b847548047222a0b9c7bf81f50bc61172170c2450336026c0c78f490c3a014c01880750ebe1d7434181ff04ca0b841748f7f05df178c41e42e18062204c87481a901360c1c0fa42458336026c0c78f490c3a06a40298e2f1c56074c2418ea9006201d4423875f0eba0cac13288130f021a0c7e2883321d2213420482fd0a0e3e5c7bf85b90bca3da402581f503e60b1c17082ef048a00842db81b102d50916018809b1c5e38ac06b900d036203d4086cf1f06e60434122818b1cc516e60e984831d5200c441e45b78022021480581f4890706a404d911501fa3dfc2f1883d08cb00d40178f691cc60204806445d8c0e3da422bc035107909b63ab87e08353066c04d818f1e92018c7b8861d00a6017c76081a91ef210ac13687b503fe099406981a708ae000c286884e88af10ac1e1c61d00a60b4e03a82cb8eba3f1402d426d8ffa016a0e9c19b0136063c7a48ec10b723d620d4c19b0136063c7a480631ee2017c760800f0bf607d416381a91eb220141818ed68353003c2fd81f50136017c031834920f1063e0308c048297184431a409b85963a6c027818f1ed200d48838073065620cc0a5809b1f4e3de204dce9b009e0b2c0c78f69006a441c039809b0ebe204c0d4414b81360b2c74d804f031e3da401a910700e61d7c409814b1e9218447bc81a9806a43da04dc2cb1d36013c0c78f69006a441c039875d0d06052c7a481a901360bf40fe826504ce17a2060d07303fd026e04d846501fa04e47ac82cb1d36013c0c78f69006a441c039875f1026052c7a48f1f21123dfc24182d308ae16dc3a6830105fe030488382cb1d36013c0c78f69006a01cc3b087a30ebe204c8448f7f0906026c07e845705a616dc0a58f49065620cc3bf8f790ec63fdc3ae86830c3a07ec7b88ffd00ce3ddc2d281d30a6a069c283816a8183052c7a4818f1ed20b2c74d804f006a441c039875f102642247bf848307e6139c3b087a30eba1a0c1ed809b020e076c7148e2d03fe09b42d381d303ae03041e1845c8eff184476d474d85963a6c027818f1ed200d4883807303521d74341814b1e9207f482a82650bd30ad47a9446582ea3d640a58f491d820c0c2328e9b1e3e06d450d44659eb20b2c74d804f031e3da401a910700e61d74341814b1e92066c2328ec1060641cc0fe44658e9a17a40cd8ead08c91d360cd83b90d0117a60ba8f5905963a6c027818f1ed200d488380730ec21e8c3af8813013603f478f90891efe120c16984570b4e16dc1e481d68b6f026c0c485b7026906a60cd81a9076a1a02232c09b01fa0b2c74d804f031e3da401a910700e61d747e2814b1e9205840b280670a0e3dc430e840885a7120c1658e9b009e063c7b48035220e01cc3af900105a6026a0d4cf1f07820b2c74d804f031e3da401a910700e61d843d1875f2002204c04d81a908ca03f42d081d7031242247bf848308ae16dc09a82d3858e0b4a2dbc18f1ed200d41658e9b009e441c039875f10263f84800809b008e010479e8e6301323bc224ec38b07a5119604d9107035203f409c8f591e3e0f041658e9b009e063c7b4803500e61d8c69f87610f461d7c40990891efe120c1f98fe1066a116c232818903ae16942698f768907063c7b4809b0be6445479e446582963d2417f8301031e3da427384e505963a6c0278035220e01cc3b18d3f0ebe40041ed809b020e076c7148e2d066e0b1c09a804700823cf47318ef1044e08cc03e845d8efe1d343a442d383da0bc479e41a99e3e3d640a58f491d363b0419481b5060606a44c242cb831e205a155c07d03fa031c09d874884f3179c0198611009e1d7c3ae90010d0610540f688211d9643c415d837b04da09bc10187b90475063e0c78e631d360aac7bc8b631eee039421c82788557)))) (q (q (q (ReplayFast.packedGroup 6 0x2d1a760c387068a0f4a754c215018a09d25a7c11f03392d2e30081f288bb0eb433b859708a6031422e445984ea11642574b49818a3a325a3c1410e5e3e340d74b31962e09d2593c34707a52c5e3cf87c693130e2c3ad474d8ae21252237cb4f08de14f63988b4c88df1f6c58b846f07022a841bd8b310b063aa459e838d0bd111be5a7846f0e6e2d2a237c46f1d522cf41c683d90afe1c9c32587db162e2d3c4c48b270e9a085433c875b092a1b4c59c8b491662164437185b70a7a05ec4318aa10f763f440458f4893132cf41c683b507a60d2c50f446f968e11bc40b8b4a8a7b2c9c3a686790e5d11be237858313122a82237c7db162e3aa459e838d0ac22d3c387875b16720eac50f834b07a60ed459382151e7a3f4c393864b0da63b0459887b90f7e0aec10187e70a7a16942374f538af60e342dc4f49842a0a7411d4f3d811602647df8aa09d830f5c1e98297076a3b0411d4f338cb615ac38f4f2987323f4a78fc39903413b5e229846e9d8308545934ead8bfa01e2754c739169d2c2e102905a931307344c447db8fb62c2a74dc389180a2142741c11f02ed38be1c48c049c531b4471747df8fbe21724c2c1c5039227b23edc7db039207144f687db038a070439f897113de0e544c247db8fb638a2731ce2d18b538be1cb85750e4d38a671783951c5138be4a88e2d130a316a716c73118b938a656a81bf13b931fe2bb87931f06010405181170055254662c81c713b9213e03082908f97165c3e547db8fb625447da884f15d131f61c48a1b86960f4a4a8cc7f038e27c23edc38912a2286c1eb87db180a2dfe5bf81c7038625c25bfcb7f13d930167df858304a63f4a3edc7370fb52ac608f82f694370d2c51a44c787120ab42634951909e25441c487a3130b15d47e98665102d25460df8ab0929715d424a489988a612ba434c12705ed21461a583d6909f3e2c40bc4d10b5d1f862bb85750e622b9a3edc73118f91f2e06281ae8f471cc44f7477d87660d041e745b78e1e1b8c15d85b68eb70ecc3ad476187660e343adc34107a51d361d783b1164d1ba631684128a2303142cb870f0cf212bc404880f0eae1f743d08865035e1444397445d88ba12ba323c4dd09f514ee29d846e825304a47c145e98da61c9a2dcc6d10e4d16de434872e898f0ed41ea44978aee3e0224ac59b0b591196232846c8907042c0cb44738ae216b2232c455032d11767f881ae88b31d6c407445590021e421e1c4590ab50cfe0248e82862717ec0f8430d8aee3f3a184c57703450c1e0338ff485db0ecc19f83d285cb025c05d829b035a131c16fc7770f390b6e02984290c3a01d48078408846717cc85b422b92a203144a54227891a0b441e64225809e038c037407f83b20f743af875d20021a0c7e28ef1109a10241158225061a0c2409f877d0e92115403f41d780be3e42080c1010055075630e81fe83a742dc074901e835303fc162419b80be1ba40b540d58bce00cc3af875d20021a0c20a81ed1d960dec10a80d4831b00cc074901f222503be03a80090001035630880531d960b6c878409b813602e40cd86711c5238b40c78f4900a6035479e8033035203bc031818d00e61d7c3ae90010d06074c0ea90471cc6075c7bc86110bce105476590f103da08cc11382db85760e9c144c2750f8a1df20ebc19b013603bc0e98063208e398c0d4818f1e92014c06a8f3d00660634039875f1026057c2218441217e3dda0eac1a90336026c0c78f4900a6035479e8033031a01cc3af900101de057c0ea8e63216e444c2f98f7908823da20eac1d3013603bc031904683a706a40cd809b031e3d2402980d51e7a00cc0c680730eba1a0c3af9001102603bc0af826505023b2c0ff8f531ef216cc85b84411de2398c7b482230102036c7f08ea908b60104058418d8336026c077815f0352035479e8033031e3d24029818d1eee09fc21f8f791ed2043475481d304ca0a047658f530f6203a440990011cc6010485341d3813603bc03180d1010243cc731418d8136018c0cd80eb01e211cc73140ef9ee203bc06a8f3d0066074c3d28ef1044606340cd82890135074e7b8819b0136063c7a480c18c3a014c34180c0831b3dc4077819b0136063c7a4861d0352035479e803300a602e43388e291c5a01cc3af875d20021a0c77881ed109a07fc1bd82bb074e08543bd87c3053a09d2077c1d301aa3cf42f985e71ed23de42228f7701de074c06a8f3d0bce3de42f98f69088a3ddc0cd85f11efe026c0c78f490c3a06a4019805300e6125c24a875d0d063f1442681ff0812108c13283a70a1206a40cd809b031e3d2402980d51e7a00cc03987610f463ddc2d1818d0b5e2e2c78f83c91131063604d8ec100be02e47148e2d07820b6c7318f1f03aa075c0d7818d1e650b6e04d808101ae3c7c0d381d483a7074c7bc819b048b187c7dd863a83a706a404d80d51e7a179c0e9805f1d821a947bb84d120ca116c06a8f3d0bce06a4019882f20ee204c7318fe108f63da20e9c0d51e7a179c019809b033609140e987a51de2088c144c2a71ea60a0415841d38336026c0c78f4900a61a0c81a8ecb010a074a122c1a91335074e13280d50336026c0c78f49054640d47a9808105620ad41c482608353026c0cd841d02be10a47b8415f80c6147206ac19b0352035420e851d1ee210ac7bc81038c3e) (ReplayFast.packedGroup 6 0x15403a4abd87c2365c02a83df1b26107c01c88fd157924e61f08d9707be364c2a885490aaa1bfc37e8dab09f636bc28f84e90a1624e2570c69503e2077c6b981dd1abe0d6c1b682590bb217d40c2818106c615241b486690e4e1bfc37c86d10da636441928daf026a0c1468482cf1219221e0c2818721d51a560f888870d292af6570807091fb10cc3af875d10263f1486588351b561be46d748878bea221c31d84431b2e3f047f786c399ca12a46d346af8952339234ac8fd1b26005400b81f10bea3ecc55e86950c82177433386af0e361b246d585ef0d851a566d386951b352af63118c7b157a365a63dc36d06c6061c0c1861f0c4a0a3406b4bd19b2e12646cd48fd83e20db41ad804b04b223f255ecd9b09363392443c36d06c6061c0c1861f0c4a188c6d3828d1b2e12a444348fd91fa17d41fb84450882366c6cb849900f2369a47ec0490a92155447e8479041e19b436884fe91fb366c21c887b830609d46a041f190f607c46d18cb5157a364c5e8841d085210f447e4bd18096357c0168aeba0ee07aa55ec1f1196a368c43d802d0ab206042a4855507ce17ac2348491157a08d46af80471a1213f421980db09d62a143fa8aeb18f61d9c049807100aa014c0288d971ae634ac7ee840b02b21fca47ec8fd1b3d2b860738d40957b15242ac83e7092207c465a8da306b60db412f846916c923f67fc8d96915b3f04679478193562af404a8bd084ef09d46a741f18d420d6c1b6825f10f623f46ec802d199a41e46b7804703e21a9c70841f19bb207c420e84211ff237c20f8cdd920f235bc2fd8d1b210a1d7c3ae876310261e043418d3f05c2389413b8ae11be222b46c3862503e23f6c3f982c71b822f4e17e8332915b061c0c1861d11592b8668d8dd9030215242aa84fd200a13ac2318e0308862f4c04c8ae084ef17ec00381f1058e09da83cc0e904661eac195908d1c2241e46f88055084201ca846c2330f560cac0748435218a01cc3498cf300a6388445a82871b0d41e611987ab20060cac84390c51e4e33cc13f8e0291fb3334016804b009223f46b78d1b20f242160778225085210e421e8cf31be2380c13f8e10a0f333343af90011de2444c0f485f11c22370437f8e2481bb01f406e809ea0ef1eac830c32b01dd415e21484391bd140ce86b8fe0a01f061c0c1900b850e035a7ffc18b1a953fae06b8cfa91fb23f47f58ccc91fb08b41188d6e91f723ec13582671b1523ee2ac85510a921554671826919f522d60c3818301ad221e06b8ce490f70d6c1b6825f0ab206142a4818710f6368c65a88871abe08d447d88b5092123ee6af8235030a061c47d84691b2622d61ef88d10055221e65a8da306b60db412f8559030a06042a4818703ba403401584911b2611a447e88b50126221a7fed02100e523ee0c2818711f623f4015487b8d420d6c1b6825f030a061c666887b005607746b7822d11a121ee1ad836d04be21ec6c38ccd030e060c1ef83e11bb237c401c861d00ba3ffc6b7822d0be63bc47fe87a49fff17240f94ffd8d0622b62e081ff217633ca43dc559030a15240c381df00560f7c2e484910d42333443d81f31add21ee0c0822d11fa22b404a887a9fd708bc65846db8af60e4c36d474f8a161d3c85745178c6201a428b498583a226127edc2e903e13e3604c819488ab12d42b08099032a11547c64fd183c2077c145412b825642127dacfbf00823d627cec1cf1291306e1788c1a9f2308741484f8d8ac23b5a7b4c563039a2a7a0dac3bb02a206d20dbc59f02a606da11ec59f02a606e20aec3bb02ba06d211cc23d069e08e254fc381012606524f8c96f0386261a4c2c1cd038e2a7a4a8c57d0da23da2237c5770b5909d613a846f13e226144a84f298b063ca27acc5831eb13e262c18f6987321c9a731c5fd0cd2175436e4c1b8c0a07da149c5831ed10a3e1498361051d067e090819e969f0e445a749f184ea11bc4f88e63183616ba7bfc73118b527c639c846f038a27c27bcc56521b13dde2bb84949ee315dc7cf4f69823e3d661cc8f829e7b1ce46254c1b9836205c74cc3991f7e11fc1ec4c8190021e7260dcc1b15aa07144b84c1b837e07044ee4b7f8aea3f4a3edc62f041909d651a846f0fb609d45bf838b0696286c5dac3d70f470ed4158430b8ae6134213ac7db08de28d45da82751f6a2ba41c58577061a27c450d85af102e0ed423f868101a6301c3f080bb0cee320432a8e9884eb11bc51a82750e6226f418587a2937b0e3417647a393de06fc573430b87662f5213ac46f07621f6c51a8bb50616274c0df82a715a60e2c2bb830d1f06022c08f8c1b06f61cc462487e10c96286c1da8bf9042a19d405d8f4904ea1f043dc430b8ce611bc51a830b0f461cc405e89bd13de30c61da89eb871a286a3f0c38d1fa51e8e5a387e1037e27ac2cd87a297b30ed45eac38b14351f865ea859b0fc216b25eacb4717290c2e237859907621c3c3ed8a35176a05f414e821517aa2f645a3827513d61f0c3e387c5037e1e7c4328ae3035e1cbc1c585771f060c2c08f877b06f630c25ecc46f01763e725eac215053a166c5ea80bb0f4716b42ba87a297ab166c2cc83b104ea1f1c3e2879f10ca06bc39781390dbe16b42a18520976b26ac0df8abd071615dc5ec82ed14362f0c1da8bb5017619d45a3849517a92d1e2cc83b10dc6)) (q (ReplayFast.packedGroup 6 0x16f688081f505ce13fa2d5cd870b7a037c25985510a92060c0628d4f0b5616944c645bd809e127c710849b1be2019c23b86291fe6026c20e861b21f2431209dc1db0ee21a0c0ff81fd018e16f409d8744a27716640d65139830e060c03080d6a263366c703908b1afd44b66fa91079a6a32ec6c550e59b3e10ac6cb50bf9ffe3eca84ec06900153ffe24f8feb893637d27d9c5590aa215242aa8cef19f612646764dc599c6362c24f8d7e99bf03145814cd58c52417a65dc50d05b52b8657080ed01ce32d2570d09d1a81220e0c0818310de21c40e0888292e300fc2f98971046526be7e08cde935735c42548ce092e7025405e8ca492e33f347f0496b8d263342495ccc9045a35b2084c109197524a63128f24916b15642a885490aaa32fc1168d668a3b33c41338d8287df27a44b8809913550c561b68363116904261168d62811b126c675400d86da0d8c0c381830a3a00344948de90212381c046828d01ae12a4677408d862a1474570800d011a1894084836d06c6441c087410983e2190418a8ae10a3a0034046861f0cfe0db41b1810904b33f04145410983e20c54570851d001a02341b6835b02120fbc12c41098c8217d4425866902123eca1f7c187030a0fba494c6ab062921e62ac836d0aa20d8c2a48555030e060c1468fea87df4034224881082130f7c1ad8549225e409206ecd711b8a445c68f408d8ab206140c08549030e33246ff8ded005e42fc21283dd00aa12dc06e822d1ada0774806848b0896375456f89291256023401580471a2e4394409874902120fba06eccc91bfe37b485f84b700aa109401780730ebe1dac06e83f99f8233c2006c51d15c20c548968dff001a1a6470a400d862a1474570912d217e37fc6648187030a0f8466a81df005600b42ac81810a9200342458dd508c60fdc6b680471a2e3ffc4b943f7885e44c2006c1f10c822b848968cc9030e06141f08cd503be00ac28e831506da0d6c2ff900d04b235b40ec822d0cd6012468b90bf199200b40c0845b07ee0fe40af8cf1135e25ac43c804f00fa0374084800ca25b335428e81f1225a17d41f08641204a18c42ac854906d215543ec90e30dde122c35e86c90ccd44de0ef8fbca26710cc21c8dd0a25b0c5428e86ab0d2e381a876c2751a8d3ef62fa83690aaa19042ee86ff0dfa1af266ac3150a3a42fc7de862303e217d41f0855906da0d6c2a490ed1966014c899912d091642ec65d80730ebe1d74409868321163344320866b0cce09640ee90890bba1b2466a513580e640848455133a1da147421c8cc2a1db3ef484390eca147014c851908aa1db0c5428e90bf1f7a188c0f885f507c215641b6835b0a9244b424590ed0c8219ac333825903ba1774897c6c90e4d43b601783e1030a061c89781dd0056011c899805300e61d7c3ae88130d06422c7038ddd21da347a899d12f030e06141f081dd0056011c6bf8d771a0a118c000875f10264012897c02f225e35fc6bb8d5d226308cc7e68f26a25f00bc02980730ebe1d748008683211635c41198ddca25b40247de50d78c46438a7dec51d15c20c541b6818506b6061c6648dff1b0603a47de8dd5201a09646b6822d13253ef602980e9005e118c21780730ebe1d7440986831fc216cc40f81ff21ae33c228ecae11f7a0c5428e86971c2944a66c58d7b224712a467148b5851a22d285dc02f006a32ea7dec315217614741b683631f7a441e7e082909f7b147418a88b5132a406447d4f958aa215242d684d49e8b3e540ff451d83e2190488e851c9c3300cc0178cb08a3b07c47de907915c20c546648dd5005e03a470c8d6d046617cc3d5832b0a3a074c862805319e2403c6c1451d883a108428e8dec9c33441c70c86090c5218ac7a28d8300e61d747e091209c3319048918e19009e403c6784e198c0201e422d90791baa01cc3af88131fc217bc70c8c1b200a345a60dc04718354486341881f19e13ef60f88ae1062a0db41ad825922423324320910701d200bc7de9128a25709d46a551298c82387480a8ded224f18a433d501580aa405441a51258c824472891c36d06c6061c0c1867f019e0a2a890c61f1fde07c288ec61f0cf5442627488eaa20f061c0c2900d083a147487ec4330852373287bc6931bb943ce3498df4a1d70cac4198fa6a1d332ec83cc5ff20f1435e13288b4a1831aa43498e06a17f03c40748cc2a17703b484ec0e919590f161e783c503162aba846c0490cdd41e623c807895c31a9c18a477f80aa102234ac2f10269106e3209024862b07c465a86951b3e0c546c8802f087a03bc3af832b10264004419841b07be0f846c98d97086f183c76d441b886e364c2f290890efe3b6c3068dab1ae618243058daf0bfa1ad40ef841b1b4d10de0c28187201a2b846af802b0bce077c31a86111ae50c560f886951b3e0c5421b81831a8209d40c2818720c200ac65a80e710e541861ef83e108990c5634a8d9f196a15442aa90791ae6050c6d783150a42418420e842710b2365a830cfdb20c2183218ac1850aa215540c1831502d6436c28f4437883a10c421b90859b26366c55ec5ff157941e621e86111fb632d431a9061805a41844195077828614847ef4ff98b9a19aa7edc5e50bce364c0258d5e8c1b183431a4ae1809601246af8ee51a112af623c83fe8d2b32d40c381850d2a2b8455e802a98f7) (ReplayFast.packedGroup 6 0x1a0c666882121023852666cd8312731a4c6c548b3887e184a427c00b083a184c21e87d18866375228eccf1086a33aa211c00d15c218f4211843d087237fa211c06300ce01a402687d1199234c46788d830a3a108a3e8c04d00d2019c03186a9027733bc6978cc31afe0004017807d04ce04ea31ecd9f0d4a366a309c4790f5d149e1b6836300c20a441064513808622ca0a3c36d06c6051c427814282d3154431e8da70fee34ac0ec862503be17d41b485551b5e1f4437f86130e5a365c2938dab0d7a0f7428986b10be205a231ec62503be24e47de416982d2250431e85dc9697011c04747b38096023a189c24f06251d4686586b10ea21eca4afc62b04fa417a465c9ab1acd231e3108fee9167180412b81f2915b3ecc7ff84a91c0d220e4418181030622b446381cb115122b60df81c51165221e23f903c8d2b06040c1888b116e06fc465460d8cf60a520fdd04103f509ee2fa90ce83f7257c4a441f186b61524336866b0bfa1c9a09fc185030e175c2ec802a81bf189c33f408f849e2d2a005c08f1be201540fd8dd9001635bc01f8887083a01d4443808f03f611346f88dd9083a1d7c3ae88131f8a432c41a80de811f07ec6ec800b1ade00fc443841d027e01d40f88d1b001635bc0478e03110e110c70881fb1bb217cc01f841d03021d7c1958813200220cc86583f303da183471284e5058e38ac09884770df605d20f8c08f1c06221c2218e1103f6376420e810d027f013402788ac801707ec6ec8887083a023c7018695001e00b4021804703e2346c09f8df1088638442da8ccd0fea1d9c24980711b0e013c005827b19e5333634a800f0086333406c88ac827f1a5402a8043199a00b4443841d1a6604fc0384d338d2a221c20281fb089a37640238d1b09d60154016841d0ebe204c1708d4f1c491a566999115110e107434a8e11011e380c2218df100aa34cc68d81fb1bb213ac6a7c6f90e9e026a699c6951c22221c0478e03088637c420e81fb1bb2389486587f50ece0154887469583f637642f281dd110e10740c28181030e00d46998df107c200ac026810d1a3601d43af881307e6432c27286951c4934ce0fd8633110e10142264b0d8c0a44022d5c2650b55208e02a803500e61d7c3ae84a70946204c7e290e70efd07ee0478e03104607ec6664823811e380c4438d4f161a35bc303804b030e0614806802f087e37c402a84451c22183c20e818300ea1d7419586831f8a20cc3bf805b1046141c6998e2500ca361c42682fd220205dc0b24d4f961a35bc025808f1c06221c017843f1be201542228e11083a06140c08075065620cc4118e25194313e434a4b0d811e380c443802f088a38442f3843f107a37c2443c08f1f2a380a2d5c68303fd108e01790c500fa04ee09d875c844b099c1818225204207f20fdc04508f640f209fc0e71a9d037e71286f91c55023e21c81fb07be023c666804508460fdc6c380df19e6013c072813f1ade00cc650817900e643fc13c8e211c2218a4871442381be16aa1fbc185030e077c034802a83f712cc6ec80df19e604fc6b7808f199a07ec11180e5085e013c13bc5f3007e407c77840df827e35bc0478ccd0966061c0c182771b4607ec11180df00c60fdc0668dd904ca0a0413d803f0be638846c3861700a63d1477840df84ee368c0c180df081b0a0406940df81be37c21fbc08f199a011413b8da3030e060c03180cd110e0a0471090e30d22384213bc13f011e3334259836d06b60a5c12d81fb8ab206042a48187016602b40228488827f023c66684b30ab206142a48187008607ec2068df1161a023c66680430302061c09f8da3049a02b209fc439030603c4000827707ee361c21c813f009a1d743418fc508461aa4708413f811e333402184b30ab2152409f440d80ce34cc0318cf3009a10e41fb8d87011e3334259836d06c6060c75b824d1b460a2c1338b0516de10345b8814120a90fde1fb806100d216ae2d58cf29d6f010c2ac81810a92061c05a907b09112c3624d8cf287ef023c6668187008612cc2a48559030a07ee806813f891240f206fc4991c41023e04580df19e610e40478eb71b0d023e1fb81dd01d6037c67984b30ab21524045848f030a06040c3808f201a376423188e9156600ac02381fb1a9d023e017805300e61d747e286830ebe076c2ac85490116123c0c0818300c6017c6f88d3307ba18744268409028204fc5868a99011e1d221fbc02f01d6037c65081791ade0fdc708843b20da361c029869100e6063406a506d81be33cc0458eb780c207c413d913887ef037c679808b07ee361c3f7806100190fde6b783f71bb210e4029802f01d6037c679818300e61d743418fc504ee108e0c184411be218744268423081207fc17e8d330a0e09940cd43f7805e03ac06f8cf3085e0fdc7938da30fea1fbc3b38d871b83014c03941fb8316346a06fc08b01be07ec00680690b551f463fb86250aa21554034907683f7037c0fd827d213a16ae24d8df083f7127c71040df88724314810807d01be013c6c3849f1c4216ac699802f096615642a4808b091e0d8c1b490c50ebe1d741958813027620cc24d8df10c5207ec878906d0c36384404d86fd0646438c5c084631bb107ee25985590a92022c247830303f60c3c6e0809b0dfa384475b8dd921f21f446b750f98a92155402586072222))) (q (q (ReplayFast.packedGroup 6 0x3504228827483b3031c0ec8241085a037c1f083f7084609e2216c00b0302061c07880ad094a3f34216427984f201ca211c00b0ebe204c354842c84f3014c2114241a07a031a0ecc0c700161aa421541798a26358a06fc0c70016060c06f824102f200b401a803304f212cc2d5848503b116ae0c08187016a095c6b1844f0a3509e6309800a82f3002c0c0818702f21aa40578887015a16ac11182570fea09e400245ab88b604f428e41d9889643b20bcc00b001e05e40ec845b0b56204c09e86a90a3905e60218045001e022c2ac85510a92155411185ab1026400420a8d671ac605e40768d388b5716ac31ec75f00e916ae0c3818300aa014c0278d7b201633b20ecc181016505e62f283db02f2015430780730eba3f14204863d0e221c4c64e81d90e8d09060058181030e365c02a8241085601cc3af832b1026400441984a5085a02d47ed9064885b116c23f84851b3610b46c944a58016088c12b84151abd10ae0c081870b55090602a800b0302061c2d5800b0302061c12080af110e02b422d84851b36088c12b8d93085a357c3fa82798ea61052120c60f193e022c0bc8181008a010c7ed8d931abe09e40598223082a1e943d58fc5200610247f084530b1e12e41204279801611fc2618d9a81bf031c00580df04f2365c6d38055094a00b421544a59b4e221c5e8442b8c1e327c045800b02f2060402280431b26357c24c8d9b08fe02cc11184150f4a1eac7e2900308121294250824084f3002c2ac85510a92155407180f10d2633ec7038109110d037e06380df085643cc045800b02f206040c380550c1e01cc3af875d102640047e284090d26328c361863d1bba09e424284150e8b088c05a463d8b1e1794354863d1fc11b0e651858f011605e402280431bba35c42f2847d0d5218f622990e68c2740f428ec47f090a3742215c00b005a00d4019869304f306040c38ddd085635c206fc0df04f214722d5c02d0b5509e60308fc081bf0db41b1828d01be365c6d384a904f233922d5c0350066364c6af842b890a0b2e12b80b484f3060c0694109801e3f0206fc0df00a6031c04581790d26328c084800f005a010c0398d7104f221e2084c00b110e430206fc9391ae5031e00680c700c2037c0848ccd1ae5042600680c700c2037c0058109059610ac2d5802f12d632d22d5c00d009a2b84039875d0d063b2c33b800d00c2017c896442b801a01345708d9f1992360c70a802f2269037e084800b01be0b2e31e8429059637b206fc0c700161904006805f00c204240268ae1085616ac65f8d7b1a5a00bc039875d0d063b2c83f826501be37ea2d5cae1001a013408480c700c2017c0058641085616ac3538cb48b57002c320802f00e61d743418fc50d8634a4765826501be405469b442b9bda33246c18d31005e187440e80731c3a1d742d580de88471aa46b940c78212031c6f686a71b2d0b2e21d8de9083a10d43098dcc818f0424006804d15c2031c215842300ca0b2c01780730eba3f1400680650d861a9c69546c38c1e016a165c60f085632ac16580008847183c215800d009a002c1b683630516108c0178cb5194a32cc41084a90f6a33443fe86410812037c2858cd888470d8c1b6828b001a10ac0268ae1001615642a885490aaa01cc3ae868308463394671908b19f6190480a80df19f9108e215800d009a2b84039875d0d060d8c1b6828b001612a42118da70c82037c80a8dae884720843409128827b17947f040c7801a01345708d9f199233c4017842900e61d7434180c71a6201946c181378c3a207a063ccf11992003457080c7021204e4035800b001e10a42548e150c560134300801d003e04dc11181f2826f002c320807d005e0d6c2a480730ebe1d743b58fc5013e203422d8e1d026e199a063c109001a0134570800b06da0d8c0c190271c3218f4039875f0eba40047e286c307ba108c132828b040a0a4403280c71b3e35b46648cf11a6207640e9822d00fa1d242d98b03027a1022063c3dd15c200340268e1900e61d743b88fc5204e183c204882319c232c4693807d018e04f40a088d90e89208e570800d009a01cc3ae8fc50c1e10241ee87710ebe07644118ce5196a34ac03e8749027a031a411c5e70c1e002c0bc818d0d52326c652882321d2330a361cded1b2e22d420a8d648c7b409c87284291bda10ec21a8de91b9a41e48794423a04e04240c184230a3a18f421488b519da337c5af463d95c2042421185590aa215242aa899511962b84006804d1c3201cc3af90010a3a19dc14e84151c2914763618d96884704242118e19204e00340268ae10016190483c851d21ca367c6c980730bca1d7c4098fe10cfe116c2e180788a3b2b844ca902715c21472211cae1030625f44ca80c519ca33c43548cee82132b84006836d06c601a4031828b0846409c084863d132a147614e899282130034034842306c6018c1b6828b009a003c0058cd5125604246c18d5d1ae632cc28e8d76925710fc55e4109801a01340848da71c2a35c46688ddd0a3b10d40c641099c32409c006804d15c2213c3da832b00e614741388b5f19e6042421a892a99e7367c21a8d92909f185c84581ff04e23392211c363001a018c1b6806905160134570800b08463354459884f1b4e364c6b98ce51b3e32d421a8218909f213c6798cf70d2633c2679c0010eba) (ReplayFast.packedGroup 6 0x341ee80db005a002c06385f50ab20db42a883630a9215540a38291021a189403281690b6616fc30a8cd119f634d40e9807d13561d240fa80f7041a0b1c5e980dc82d30154039875d1f8a10240b4850d1a6905a6254850d19b9051e02a8ae100e61d747e28683001a018402f8147081205a4845850d1a5105a6006806100be441a0a3c6150c3a362a086c405225223ec0ea40db8016036c0a341099fc23f3477840db82d2366c005802d01b6365c08480c7089204345708cb5005e126480a8da7118e36ba086c00b005a04320b4c00b005a036c6cb8109018e050c6c98887006a365c02a8ae111fa01ca0a3c02d01b6365c084887a8287111455e4109883a1084212908481b700b400580db087210cc6cd892b1b25036e06d806319ca0d8c1f0802d07ee0db41458d7300a6031c311800b028632d410c81088287036c1b183e1005a0fdc1b68063051635cc02980c70c46002c21580750eba1a0c4278109a0be369a06dc3e1005a0fdc6b98053018e002c0c28181030e0034015842b107e07746c98d5f0be610cc03a875f1026400423e8ef108b61d12016c00f001a011406d8d930866003c006804101b634240218d5f008a364c063800b005a050c84a8d90805b036c0a38d97001e00b4063800b021235cc6cd81691b4e43fc7e08ce482d3188c7f74147801e003402080db1a12010c6af80451b2600b400580c700aa07c46c88143224a369c18a86ae8287050c0b440db801e031c1b6836301b618940a381d90522043a0f8c27920ea1eaa0ecc00f001a060c81b4147818e036c3128fef0015036e0a380db0016031c892800f1af6362c18a9122828f036c007800d008a031c00581f900a643f4892831511f6051c3ae8683211607fc30e8df4828f00b403a40df80a607e407180730eba1a0c8458feb2261036e007800d018e002c06f810900a6188c0218041008a00b400a800f002e002c2fa9133028e036c6818d1301e201cc13b875f0eba088c409868308fa422c22d884b1a3d036e022913300a643843af875d10261a0c84580db0086002c2d985f303fe35c40bcc26520bd051e8998053001634346b18dd101e24384851911b0eba37746f086830c82177435a8de50c36207c7e08cea81bf031c0078ffb02f2037c0638623001e00340218041008a005c00585490aaa13f40f880f11ba2344c0ec84eb226e051c7038e0d0e5a2ea20f8c0c7001e003402180df02f2011401681f1048200043af8763102634fc16e8db32186358216ec00f001a0114020804303b215542a484fd05ba358c275835b0aa20d8c2a483d10b520f1c2d18c6a85bb0b3c14142798be642d212cc95302162522120c555001e188c00b800b0aa209020f8c0df03e109063fb9137028e14847ee41f1801e003402180411a06011468685f31a2600b4063800b00021d7c409900108fa3bc422d82231096003c00680410d32347a0eccdd11a26015c84a8dba82f3037c063800f001a010c0208045005a002c6bb8d051aba17cc0848d7f01e2090400041098c46110c79240df801e421c063c0df087a037c063800b083a146c3e840df818e037c6cf81791baa00d412c8d8303b237b40f882790c3a014c039810922421d720f8c0df04b2360c02980c71b3e002c0f885131ad9076606f82591b06014c0638d9f02f2375401a800b0302061c16e800f00c607640f88cf100e635b43af875d04ae204c34180b50b82116c79a42dd87c2037c0638185030e0b746b681dd008600aa16ec0c704b2037c6c18d9f00a605e46ea803505ba01cc3af88130be607c4020908f1a2d096606f80c71b3e05e46ea825907c20fdc03480410086345c6b685f305ba00043af881301b50b7607183f884b305e40058181030e060c6f682591ada095c02180b508fe112c895425980aa05e46ea81f10082345c12c827981da352a12cc5f300aa00d403982418ebe204c84741f182f237542f98035001606040c381d900e609dc3af8223102642ac05a41d981e2221c6ff417980160114086c4852079037e063800b0302061c06f81d9021a00b401a80330a3a05e405a82dd04ae0012086c1d901be031c08681f104b209040f8800b0a3a0f841fb900f008a01040218ceb1b2634346b1804f01c601cc3af911b200210546f04259818e037c08683e104b20fdc02290f71b25096606380df03b204340f8800b04b20b7470386931b3509666c98d7704f2014c6c98ceb01c6096403942dd8bfe1d9212ccd9311f60b720f8c00b0a3a003c81e410d83b2037c063800b03e20434007804d00c6221c6cd82591afd04360f880df0482043212cccef01c63ff4410424180160db41b1825919a904360f881d9018e09046b98d9b00a61294020810d1a111296443800a848309e447d8241009e0b74211c0e300e50b763ae86831d96333213cc0b904831a4c12041f183b2037c06381f104f201a47e08ce501c2350213cc2dd00d2038c13c42dd87c20fdc021804100d2403c21182dd1b3610b60718cee85bb002c0c0847f0166088c16e804f02190b7616e8ce0884734240718cda83e3031c06f83e107ee010c020806903b2002c2118d091a06344c349847f1a3e19048078cdb009e09dc11181f0884700043af88130b69105620a85fd044601e213ccfc104821a4c67242418ab215442a485551f8233ea0ecc6a903b2031c02284b30306)) (q (ReplayFast.packedGroup 6 0x24160f282f4920702547c348fd898603ca1b0c0bd1c7109861b08260822b0de40fb411196e602ec5884003822a000c088487989863ba240fc71904360dca20bc599103d053e0a78416815702ac43c48fb9f521e7215fc0d31cdd06161d681ac8197061415f8fa28193032c06441ef83de048c17c476981760eb43b448d98f7a1e42465d045001e410a40cc1bb01022062087c065021d231e26c8310916b00940674295819e0a52064c0c900551af616086bc83e70bd417b804703e522b615f802a8fcf14e41d68b308cb70a6c10a83830ad6196c04b86c30f7e1f9c3b8488790021dc243dc7e30ee921e62c081a490b30a344118290843f3ebc10f8372909f0a7c1528bb6907f010c84f482380c21fca40fc0bb0359207657a81f71905206e5d081f7156920660dc81bb00be0342406cf8f07951ff602284028fa311fc26947ad817a165c0d6477189723b5a361c65b0d851da62c981ac8ea7086c324474580863baa094c39102511c4e0a0859303551c4609385008de715bc54f42078bba1bbc10383248ddf1bbc37985dc8d87025c11d42e5875a0b9235ac03b2235044e01d81128d6710cc3d6422580a6089222ac38108a91abe02980748d5710a463d4697806e2baa33fc429202907460e88f9c8ccb0e44558461b872e3012077c02f01dd124e21e849283d300ec0f442fb8bf20bea309c0371e4d170601e908e82ff011484c40fb82fe03ea2dfc17f0ed116ae38886b28b530e0421242dd87260b72141c38505051696030901688fb00fc23e41d580ba075229bc4332195149e1c18f32825315f4094451d876e3992171c38b0341076630081d8827f0b8c09f40df8c06037a252c04b20f5112e1c68b7e885b01a442c442b8096206a11ec3b7047910962b68f8c882b16742d643f983463ed405843f78ad22a7a0fbc56d03ed0db636c84fe86c70e5463f435b854e20aa18ac3ab1f6d0c4622985650a7d0b860a883bb06450b76369872485970e34155c3b714350a0e2b7819484831324079422181e61dcc3ba87970fc614ec0d642198b02068a0fcc66507b107de04a819483b3010c12b81f682d300d42f2883c828f00cc2f3883c822713b416a8112827f03fc18e413b80a63b2a084c81320020c4206fc0490441036e01f85f307e5031e0078ff2816b0c0c100408d88f2199a03ec5f300f901362f9803f009901f601f8108809b0b8416a9090805b30bc3988c2c801b00fc2f98ef0800b002c0168005001a031c87e814320ad0036002841d01b600b4063800b06da15441b1855507c2188c1fb808d001a019c031828b01be23ec02684131b8a148403e84391c0d01f61b1836d05162b841b486fd064626e403e849f1a5e0c0c6dd407d99ba0c0c673404d87c200b41fb800b018e00140a1804d086635da026c0c701b600141f0802d07ee0234570800d00c6002c1b1836d0516037c0a1807d08660132046c02d01b6002c04680f101c6221c67780631f810236002841d0016146c063808d04fe44ca046c00b07c200b41fb80c706da0d8c14580df005a001420e800b0a36031c046800b006a01f46e88ceb093e3772046c005083a002c28d83e1005a0fdc06d84331aee01368518ddc800b036c016800b018e0db40c28363030e023403e800507c20fdc221827f0516335447d890500560134033888706c60db414588fb1206241c57080730ebe1d7434187710d2e15642a885490aaa33446c58cfb055634d2002c00b018e00b4046807d000a036c252800d15c20134039875d0d0602d40308d7b211644946fa40b58aa200142a485590aaa002c063802d011a050c6e684a5197e036c03e8ae1001a0134039875f200208cc6b387631a7e1d7434185f5224a37d44278d7b0c4a07d429382c705fa0cf41998db6811b036c002808d0d5637a2046c13b1f820f8401683f7011a014c0278ce2811b0d8c1f0802d07ee0db414580db030e061409d802b03ba04fc04680c7001620fc311867f016904ee04680c7001620fc1f0802d07ee036c1b68363009a018c14580df0a2602d206fc62320bd02d60b480b50d32374489880351ff902d60c081871ae23774019827700e6088c3af80b510262062046c02d01b600140068ae1011a013400f8de907ee019c031813a811b1aac06d400581b600b40638185030200140178031011a2b8470c8ca7222e32e400087631a7e037c09a82c70505037e063808d000a00bc57080010ec63fdc005802d00fa330c27285a30a6d023600580c7005a001403e8033006a036c2fa808d00ae358c07884850806139469c85a500023e943b1408d8016031c016800500fa00d42028181030e060c12b80b5090a037c6a3407d806600d40c08187028642ec6b1847f05950016016800b00fa221c002807d080a036c04688ad03060436030903681bf112413a408d86da0d8c0c1828d01a610147d990bf01be35fa002c07d01b6002c06385f50c82187c08686670cd211fc1118257000a002c242847f0c3e190402a867f04ca051c143816904ee02346e8416981e210b20a3c00b090a11fc22d8055028e03c46bf851d03aa3eac23e414780aa01cc13b875d1aee1a0c0ea400580aa001407880730eba1a0c24d867f19c2099414381d51ab90436005807d005a06040c380af0cca02b206ec01f205901f600580c7224a015457080730ec634fc3ae86830ebe) (ReplayFast.packedGroup 6 0xb7a088c61b196502de39c823702222f4c73380b7194a186c43c40b7846e329463184c9072e16e46358bd315b205ec1be81f7012a1e443ca877701e629d405c8bff16fe1c3c1de80b7118e31c2366c3ab0d992ffe5e98c9f17fd044608888511479044608882370e62186c5d742df85be09025b9c3af082d2da67f88c92846f1ce411b47a38f460f4a3dec08b1f7d08de0888b8b046e0ed45ea8a3c846f1ef41588cb316d22dcc5888215046d32fe1c6877c85af0ddc16b4cb984a60aca35ccfbf1f6a0fe48218f908c5b18b435c4cb5842a0a6c1c1477b842a0dec3bd4cb38716406a658c679192532ae1bf871e994f3d647da813290f3134c43c4907920e1eb2651c397225d2036198880c99370e5c1b94aff8c02199a3c7c37d0f1e064a482c023003a03321a8c02100360342088cbb1022224142638350920b1ce45c542c385860c9240dc3bd0ba6176433d890483f3174c2ec867a82230d440c88aff156a2dec0888bb116220df450887990f1a206c0fc8ca51ccd07e655a819116f60df4588811114221e643c6881b06a20e240fc8c7f8e622eba120c2a304811b362c886cc98f719d45a34c15810a097a57fcc7f06a2326c6518aff182a329463d8c8c994b0e5c0fc4c7b98ee0a7c1bc8c7a994731fc651873917fd328e1a88c9b072e07e463f82a30e72327a463c591118d327e0c88ad91856318c1be8c7b812a31ec0fb4c9b98fe399a63dc4c918f516e62bd85b89927114c25c84ae92d719cc33b8c148f1f042c3c744f589ea04c21a8cb6906a225aa423c4290c3a211a330c57f0cc1321e0858e3e96ff02f45a049538da21c121a8cab518fe2dfc588809307021ef46438351017a130c1ad80f30aba1dd43f087bb12a5321e63f87bd17c22c4263fcb7f181b0b2c51e4727871a1c9a330c6610d9e1c8a604c57f07b21c9c32e8661206108de1d6823697c3024c4954bdd876224aa46cc6230bb916de36887228b6301042d890d0884b3d2446c8424874f0e9c33a85910b6d209610a8824976f0ec43d64ba18bf607d2598c6f502b2141484e852283270df42b4810b03251c4e1d48712963b188437b4afd80961db23e7c7cf0f352bd632a8af48f1f1e3c16b46d58daa177257ac56f070a2cc41414aef80460054057445987ca0f7c27d419183222bbc7df8ba1137215fc22c84d30986392a577c1910d8606445d086f301652b863448e4e95930e4c5934ac185ee011c17a410d852204341464a9f8032003c0584a4b8b320ec40d54a11876244ea0c8ce67068e399c0c883871f910e7e1cf83ca8477195411d490583c2077c14646d78c0219a2366c6e30e5d081e15e86d70d9a081a443c71921a5216e05e84c311f62072427c5cd0cd120761d487ac85f3010402182f88f7b0a9c5b446f38afe26e2243c00f01a1064637987bd07262e8463f82af0da606447df8e4508b215fc3934191974206443de86d307260bac16e8727090e02ca22cc459158202545ee42eb85d63e223dece670de70d1c0c84459812641320c8c1910d86321a1c1c3af017e19e42ca84b908a6116211dc3830476216c38f46c38da63e2211bc0bb046d0ae62b586530e3d08de54f841683e70bd430081f28443085436141919742327c0c88393046e08845648ac105361c9c2bf80b315de025c40e4221846e064464f83930e4e15fc5778ba11582025c392864b0db62bd4564829b15fe0ebc1108aa7076e1ef211bc2b90de606441c98c9f17421b6c39287270c9615fc059823717962f744278095103b0acc72246f397420ae415181910726327c36d87250e4e192c2bf823717ba1bcc5f447bd85620f42379c09517421b6c5f083af04422c741658a4a844302ec11042f38166393215ccba1176e024c0c88393193e1b6c3928727181a192c2ae857f07ee221c60442378702024c14d8215103a080e46c823a8323419c5088ba10322328a0f2c05f02c106465708387193e2e841518191057a0bd417b81e5020e326c5f38afd0702324a0c8cae105460e1c64f8ca5042a1bcc62983a703221c3c64c419181260e040bd82f3020e06443c5879104061ef415c8905046d32965d08ae119362f9a649c21519260642651cc7517fe1bcc5e54c9f8da6321e6438e66993b118423e46f38126085415186f28d870e0c293885b0d851f9e33b87e6903b0e041fb881c8e971d2c03a4c9b99360a8c64e873115fd327610a80930de71bcc3c887bd1049326e5f3873117d1324e46c823696631e545984c879742304e15883d695c32b846094afd97ce024c57e4c838aa6151c27e4c7f96e60a6c5b44c0589723012175c2eb1eb131ee3c88777180b02fc0794bd385522e2a585c15516152e865d0896b92d62e2a5d0c34717412f462e885d70cf52e861eb8b7f071e0f4c1af838f0da60b7412782f48d7b0e147d044e189c21bb436686bc96ff2af45d74b3190be1c7a0ddc1b900be06ea581ced31cde09c47774aeb84d23c82570c73118292af63988bb0956301946b447db8fb61edc69e80650a452a7e33a8b3093730e4c2f449ab86be20623dfc6d9024e0be2179c09302f61efc11b81e505e60be415c86d90406324c3c583f68f7f05ec3dc87bf04061d6415c83f705ee1b64649496b8e722ec2443c8870f21254e325823a9257130c49549398992321a495c7ad017a23ea110c4c90aca0882483d0d503ed))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c3d986a1091d218621e88d90866375c2a783e103ba151c38c855706e2181c3168e1f0c62361420e90dd0f5e2bf468488611c35342616382e91a11218616385530d7e21841738d098f0e36fa46cc1dd0bf62362682c67b1c45340e3548d988c631c6438b83e10c61023638c8715212e33f468186931c1202347114d038e321c546d2808d1b3933f635486911b51076617881d899c3011c881425f99ba36843148e1704be332c12b8ce084bf33743148e171b420dbc1ae808b04be22cc34c8e0099ef1a2470b48d98e321c5c1f088d88faf1f5c8664cef8bc220f2667c02f006232a2650c04b19411d9666e860707be1c642ab83710a9e151c0ee862d0c521d94719868701351d9666e86290eca388c6c685e100a610f418c47658c0e0f9c343869119de381486f87650f6a333c195802f087a1aba679c02f01d601ca678c4691fc133be6c08d791afa22cc6c446d78e321c5436b4ced8e32449a36bc24f0dad33ae21a910e918f10cc2148dce83930724463898d13c607044bb4cd999b23652672c6931c11338e378851e99c31a347094cdf9b0201746f54cdd8e321c5c0ee83df0c0e1772658c3e10e321c5c0ee8cb10bba18243148fa719b31a4c6ef4ccd8d26388a658c6010c0a32c4308869f1b1132c634f8f971c4d2e5e2f285e31bc52df686e84cf2221236e1178ef0825f04bc76081349083195c32a89f4833b0e2c0ce45e9872615d42f447d58b3a0edc0dc47d3806a17ac1f947a7845e1e9a2ddc30306661f4c2dd86830c3116ee3ea87d320721a0c2dd45198a321ba241fc3e90c4218ea3d4c8db11ba0cc446b4723805e42f2362c03300e51a8612684a48beb143429945df849a20fa2e2c61d205516ee36385bb21650fa639183e90bf217d42fd86390b8a177c37e86f90c422e5c658842908661b143d486a116f91ea6344867b1ed51b16344867b1e5d1a8601982d103da089c3d287a905fa1a0c69f8841066e1b142dd86a107923bea350c80b0fb23334859805303fe1a8413282b51d713336344867b1e8532c621484331eba3d547968f67101600cc75e822705fa0c0c3ec8f40972f1cc45c2c73f171d2df6344867b1ead1c8e1f48639170a2df42fa86390df22e6439185750e862e5a5bec3e90c721cfc7164b6b93fa1cdc5004ab7a09e0f5c1c482b093d31cf4373c73113fd191e39e80b68b6302dc4b044cb899613344f4452d89d21b9a1f4c5f90bea17ec31c85c70dfa1be4310852d07d22df43238b6b0ae621441588579156e12542d683b5196215345ea84910b6205da323c3e90ae60e241e983b30c8d32c63ad86f696fb28fc29643e987d228fe398873d17610fa65b58cb107d21cc45d243e98af22adc51f83e90e622df432986c11ecd32c63988b9a975f0e1c5af83d296d732c43f54a3f8e622ea2296c6f90bea32c42fc86390c422e642968ba3147e2eba55bcb5f1d8128fe65885c5147e15e45d383e90a562eac11e8495162615dc5b58ab7037e26925b5cf010cae1a245b58f03098e19f22bcc5710af12ebe6588bae9993195c5b54baf975e330e39b8bb28c8f125437b452d8bea17e431c86f919622e64658852d175e15cc3238ba70a5612545d546478ae615e627d854b0b5914b6296852f17562e9c2bc864699630e34392411b8022003c08d4c9fa1aa06aa434c2bd067621a263fc623082531c631b84468fcf03143f34c5f80c24062619c3b1035d1aae01986aa86530e5c19446cb87521b2a288c38b209d11662b8841480ff017403f403f807e429a095c3b10a21040636c8459025640440808500982728e42978a34981b0e741b947bf86921efa2c3c58b0b1a161c5ab4bff8b1616344c84bd380ca41620c2c0bb03091dee1df83728833019c20c46318c621772242c4850ef52e2e14d8bce96ff0a7c1528bb896f731742978c6e96bf0d7c1aa82f49623008400980b084b7077412d4aa38b061caa17cc2f9207d2a6e1c3902e810b02141b9425b83c2096a2afc5610abe317a002c64b000927c62c18fbf01020fe24c2c5f9080123e656e8c67012a279a43ec095153521de47c887d053221da47cc2a5053e23e2066c011001e03323fec5ff07f51dee2ff87fc83a3025c0498aa2839f16840e8872912ad07264c289f1039e07244b346d58daa1dea4c9c391030222b67d788ad06e51f0e13582671dbd1dee5b687c316c11b563bd86d48f870a6c4cc46d58daa26523bdc2a5053e2d7a36ac29913251b2e2c98141035d16de36586d48af715ec2db44258132195c21243ab9f123ab4794411b823605da139c6750b3205f415d83ab0e1e0a743bd821510c61e643e1872f03560c3c1394ad98cee3a32381c5f50bfa1c0a0f8c03503e11e9e03a87a71de115f62be81a2954f1a3c73e41e58906079208ec0a7023a067242cc21710b107d685481f50c021c92243c011090d1aee008800f019d120e010801b01990ca633186cf0e490b1635d82c4816f02dc5d842098b2a02fc65840b78e7202da0aac1550686328c37785dd04120ca220bc37d0ad2120a05bcb8b18fe02dc51e8ad9154e3a6c20b4ad998fe28f46188a3d156b0d2c6094aa7981a31fa53ac2b11965231e46381cb038a2a9a463cad9037e2d0243cc6d910d1105e55a81bf16210e9e10a83a6816f02dc5d840ab872a02aa16fcf8b186502de0c880b716f508de1d884170176) (ReplayFast.packedGroup 6 0x1c5c2a387150aa607741738dcf1bde0f6c2f585fb051a445c1008d110a0637e479c84ef0fda0ccc2ee871d12750cce304861f0c4218946fb8dfd1afa18fc35881db0e8d0a3603b828d0c6e01dc2fd81010e321c5c0ee85dd06663664346867b1bed0cce2fd80771b9e12243a288e908d23302146c0a1041636e41b2836b0c4218946fe828d1af90b9e08088d904c633b467b42638d360402109c2650275080638b87151021040603b81011b9e37cc2898cc1007208046f786d71b32028438c80e90d2637dc173848108b635f409e901d1b81080636b8d990a26330430080a10e321c5c0ee80e9040235f431285dd17a222443398df6840303a438c80531b821d74341908b223a37da080c0a10e321c5c0ee83e111b204046eb8e130a26180436b8ccb0c6217746d080391b0a18243148e17031709a40b4c0e900a643ea080c719224e040436b8ddb1c46182c01a8ddb014205a4713911504c634720b4cf9b2111040666c80a103ba04040b48ccd0c0218c465841698bca02848858da8820302844178813020236942898cb7007204f422d82e6820320bc40980a10d26388c2898cd3007216d4844876e80ef01dc080836d0e321c540b48aff1bb505a603b81011ba605a434e8dd682d317ec03b81011ba61c6438b81dd0d16377c30f8bd10bb9040603b836d01421c6438b81dd020208042fd816908c2062c5c84169840217ec0808169020e01dc1b680a103ba084c64187170e2a1b7437c82c71c1e13ac3d74213820e1c6438b85470e2a154c2818e0b07da13bc0c58653174d08060808169020e01dc1b685470e2a154c10086050a06084c34e8e0b09de0f12109ce011c3611842778b9c840304042f58169007a01dc1b683dd01421c6438b871503ba08047008461174623a44728ba51fc219342ee87ed0d1618243418e170e8e40943138d851c3e1b84426420182021a7408085eb00ee02841098745198e080419b4213820201dc34f8d9c820301dc1b687190e2a040457f8e04820305a40838077080a028438c871703ba320c109860509d62e4c4758100842705a40838c8300ee101405082130c66111c2758b92842705a40838c8300ee0db420280a10426115c2778b93088e0b9c1994213820e0d742a3808b08c606945ce8ab309de042c70d8b79146e0d241094201902620bc21b41698a8e154c0b4911509f6080222bce270a26335a0c5c8e903150fb638a871d17310806100816900ee0db41738e05222a382c38a84e9078b2e9c3298b9c866f00e467842e78e321c5457f420182d2445403b836d0e321c54100846105ce17ec33383338bf61c6438b81dd1c4e44242ee861f0633126471143058932334a173c46308c202841738b9307d60fb41828ccb00aa10dc4198789223d0c1628984571c250b9e03b8405088d084e6e488e90e321c5c1b2836b03ba17ec2ee86250c420c946c78e35060a2e02100c07706da23a40508b91080a1c6438b81dd088e17ec0c5416980ee0db420280a11a2a05a42248b9082d311842318d1d0a2632a2080cc710bb901de05087170e2a18bc30780770c0a445464186dd05d205a42f28edb04c620b468586831f8a016c67f81011a46084c683805d040207fc2e282fd04ca141c849868f1a41040620287190e2e153c2a986df0a16040428f88ed175a341c81286731a4105a603b86050e2e1c5488a8c830dba0ba41ae80a11a1e36d4163862f0c1e151c6a48f8302d2376c84b88311a7e0f2419b41699a9236d41ae83650a261b5c65e83c51b2901de317860f00ee101405087170a8e1c542a981dd09f62e5c0b48de30c6a20b44188fc51a7e210c2768d0f089a0c6441a877f058e0b9c6f385071b6a122c19985c31ca9210e2a9854709f60284421416982d218be03b84050142151c2a98dd70c5e13ec70d84e9108711345c9462f80ee1c5c38a8605222a320c36e82e90c5d2046302911505d2320c36e462f9906375c68c84eb0c5d1ebe28588430e9d18be6a68dbf06ba153c1b2854707a616b42d383c918d50dbe38a836e89171a0c38c871711c62e6c2ee862f0c4e35e46ef867903a90dbe5488a8f0e662a3218ccb9917261b045bb428d864a3e62080c05d063103b6023906a81bb1a2404d407781da01dc2fd87190e2e077431b85dd0a9e10142a986df0a3e142c4764077891603b42fd80a10e321c5c1ae83650a8e077431b85dd01ba009400b8ba1020201dc6ca8de70dfa0f44146407786ba0d9401a80770df21bf41e8828d221236b2146c8750552237a03bc2c700aa0a343f982fd067a372c199807700e90a366d8836f06ca21d45e882a3051a23523b7ce31222a3482245c4890dae03b42fd87190e2e151c38a81dd0c6e177406e8025002e2e84080848b0ce61dbc3d7873112651ebe38a865311e51dbe38c8d0489171c5449b8947127a194c6ed84eb09d2347488a8e2681db03b424585fb109202841b7836510220a34394cb9b0cea2dba076c5fb109202846a980ed1b52122e24484d081db03b44cd418b8c6e1772050c0a109163374310862515fa0b1c20e90dd10c2062c88b84291bfa35f43c38db88917218446344898aae151c36b85df09210db62ab85470916144c244418b8a8e154c1b640a1887a21842148dee80073534073818b0142000c3c1876e839f1ca40e789608d43123c3d7425f91b2097c252448f8aae)) (q (ReplayFast.packedGroup 6 0x1cdc234401f97a20cdc012801f019e005c08684bf07c23e2c2698e771e2a12a478342518766094219cc3392025153e7708f2104e23a022a3c7c31605140e19b83890efa2f442e883b510b10cde00b810d066e0d92277c7371179094619c825087ab0b2c1ea44ed9c923b2411a8f0a866f0d2c00b8337071a132e3d183d6897327ac1a58bb4891f005c08687371121122e05e83e2884b0e0421244898b161634467448191f606b2238c65708a911a644881c7119d115e22b886f038e22a222bc1c308ad0f3e1c583ce88af073443843e5898a132a1f1c563039a20aa1efc73712150dbe36c871086c312dc76b42e9870e0ba20d2c39903490bde1c982f686330edc76042e9876e2c9a124c017021b02dc44640b19926201c3c540298aa216b200bc87507aa1c542d78319099e15d400b8025005216b42ce810d016202bc30d824911be1ce41ef424987aa3e2417486ff07ad0436012801f019e175c2e8867b0aea1c542e480e706de19cc335844b07bd039e07380e11c7900a61ea85af0632133c2ba85d70ba2007c1f183e506c219ec014810d0aa23f043398cfb01b23342086c5d70ba219ec38a8575003e0f8c1f280250ab6167406786731c9e036473e40298e2a15d4174801707c60f94012903d016202bc2ad861b1e523e242cd859d04921be40148eef0e5a3bca014c025003e033c15482a30052230433980bd1cf900a61f08029003e043426383b9124605ac05043618b5e0c6426783d50aea1c542eb85d1003e005c1f183e5004a0d8481e80b108ae156c15482a30cf61674493890b019e11c21b0c01f06c23f040c08183126e233c4b988bc86c315d438a801f07c60f94012855b1f7e24dc2ce88bd019e0d8446744578aea1c5417483e1002e0f8c1f28025207a02c4057855b0c363e242cd8ee712821be42858ef286330c641744447882a09d2095c453097204aa1f6c0e71c750d8604a836087ab23dc39888f286df19cc33b83df08e2242a174c2e906de41841ea891a87bf224449383e307ca220c0e2855b0b3a233a1eac73912610dbe1ea906105d20f7c498836f0b3a16b42ba8731125d0f7e174851d119209d405e8e7917a22a9a1eac2e920c222121e2c3b721610dc61a28a9a86df007c45a436d8b3a11ba1b5c5ed11b508be117800c86cb1cdc452431b8e860c6a1aec429087a10cc7ad43378666250c398894486671cdc39e894686371cdc49342e988520ba218cc5c90ba218ea182c095126d0ba61ef83e1083a17442e4843d086618ec7ad42e7870e0f52146c7950621098e2f687a684bf170c7fc4201809e039421d8072839f01440c5c03300e9049e24280df034904062318970818317ac19b40ab8b4639da050c0a11d62143c78740a18a1a142c75a408d89363a0203bc5750e4d000e0ee87170e32028403b83df0c0e2bf466e82c70182000c0558dbd011a1394888848f1b3a04047008127204a3392093c3df0e32155c1b8854f0a8e3604093862d0f0e383a093cd811bd61b943498e0f0c4e3822080c003018201dc0558dbd19ba028446c86210c4a37ac70786e51b01023600180c100ee3374050808d1c02236431086250201023600180c100ee3374050808d1c1218a43158627020337ac66f874f1c1d02360608003015636f403b8cdd0c122bf41638607014219c40808d9d011a0c6c41841018182000c03b87b30d0e3812055c0c1000601dc57e82c719ba181c05085470aa60ba40768e0b09fe345488884ed091e36740558e010bc63394314862b0c4e37ac66f81011c1d02ae03b8afd05d2181c07685470aa613fc86e863719b9000e03b8127087e02ac03b8afd00060ba488a8cdd0a9e1c542a986d919c6062c0e782010e622eaa100c52902ee28f20e7cbad0a522ec20c5cba90e622e9a093c00300ee2bf436c90dc815701dc57e80030db22df2001c07715fa129411181270c0e03b42a3855309fe2df486e84452222116c055847b08f2000c21f8ccf0316389c6778df883170d1c1a481cf1a0213b41b74003858e346470d8ccb09da00c4001412780ee049c0c590dc824f01dc093818b888a1c2a093c07715fa0d741b582f7024e028451a41018d6242bc81d86c68183098c03b86070182040407682010316236412f87b31c25062e03b8cdd0c1202846f98def1a22144c3d9861f0c4a00c46608d991bee062c6be420180ee030413182011be61ecc6814201820212cc03b8201091e0a3488841018202030403b8cdd05ce097c6f78d990c3e1a646fb42e782020304681820180ee33743148cfc8203030413180770c0e07743d98df31b86236431887651c25030613184b300ee337420280c10d421ecc18c861f089d030638c807707be1c5c30380c1204a33743128cfd04010306131807719ba0b9c06086a90d32040470b8e230c42144c1828e33005e19fa080c07719ba1824050861f1c2636142898ccb005e0cca060c2e700aa098c03b8cdd014236946ba8513196e00bc0808da119fa01cc060875c8203187c0804333a0e605a2173c26301e203ac6d28513196d098e03b8cdd0d3a098c351868b1b42187c6d44263896601dc57e82c719ba1a842479111051a1a2c173844f0c52098a173c61f0c4218947198dc70f0e3632146c0770c0e012c2a385530b79098e34e868b1c2d080624c8e16820312646d4407784c6040403b80a10e32) (ReplayFast.packedGroup 6 0xc8e00585750b5a167444a431f8af61b4423c850082e7005401180ad194a2bba048c5d90b9616e42bd83970cd5002e2ba841500161c540f081e30b5a15441e68173068626f418f832307720f3c1b98881072e0242191c9250bb2174c00e802312021a1406b8679018a3a4a18fc3cd07360f341d1823106ee15d420a800b02e60d0c4de8323003a12542e985ad1fbe16142a8871503c2078c0118ef50a1a142c75781ab1df21e5c18f87e906e60f2c0678397052e3f4443b43238aea12541f841738aea125420a817306960c8c1f8c9210e7224fa191c575092a10540b9834b0ba6176c37b8027003a05ac1e6801d0aea12542e98fdf064602821e6c575082a22fa005c00b117d089e46287391199002e1e683cf0aea1c540f081e30b5a27ac2a88373072e002a0b9c5d3002a007401385db02d61bdc0b989530269002e00a8023015a2374113887311a2002c3d443cf93d60c8a1e6c32f002a009c1aa85b9026a05da191c323073707040e2886c864722c40df888085c31594095423582b21412118c231065e15d400a84950b5e246411a857b0da215e40a1870a846b15d42d6859d118605f438785af0966161448b891509b208d41cc8f290346192c045847f12261594167c45321b108d644e8015003a009c09a817302d626f411a423184622272157c575082908c62ba8231082a230a118c5750ba6007401385db034e125448b823112320d0c1a5890d0dee05ac48786e302823ad40e2887e846308c42dc891502fa069c2d787150ba6078400e81e30046245c26c85930a5624442678fdf019e21fc48980bd0aca114c6748ce71d221f741b9850d0f320e740d742358e72243a118c38d121e1ce448c421f899e16ba10cc1810e2a0e647d74199859e0f34772409191a202440f081e303ba08c40cc8caf1c8632b4723821911ba0ecc170837311560e341c388f111ae0b4457a4219812208c40cc8e47195a32bc2e985cb0bb6078c1e082a51c8a0abc1dc821f046a089c1c98218844f0f040ee8e43002a009c46b839b05a20b3c72882271c7d08d60ee8e43195e172c00a81e1003a176c0118fbf0912235c16888971ca2067c36e41998462174c2e580150bb6078c01180ad030206646a2823505c2237415783b9043e0e6410cc21911e10b860c0864c846b3b8c15288dd07660f3a0ccc015004602b40c082310ba6172c0f0801d0bb6078c0ee823511ba0a941708d431d8a0c8c27683f10772087c244819911ae0b3c74f44ed82a2225a191c1df03c60c8c82d83bb07e3234c48287c9117d0b8600a8023015a0adc11ac3b3093908c61a1889684331cd447a40918bb2172c0ee808b11a2025c048863f04323efc1c582af0cd208c2048c3b90bb2174c0ef81e1003a008c04880cf0c190246468809710360adc31f838b0431002e19781df03c60bf404882e1064a0c8c33d81dd0016036404581e103c6199c1b98671046a202c27683f10caa228a1f8c1df03ba3b3476e884d0f6a0cac355423583c2199c0f181dd00160dcc26183f0846308c4766822d1dd908c611a82311d89002e69c823500150fc620e8093012e022c0ef801d03ba008c338889f0d0e19fc1fa847709da1a3411a8ec31cd63b1c81a88a30cb21fb41f8468d83be00740ee80231d9a39ec76e8f01206a1fb423e46879172195478984cf0e7a22da33fc015004e160441d467b81220b8406c85d90b96007433386690ce226bc7d74671873218c2333c5d90b96077438a8d3b0cd208d46a842e1812e0d5410cc08b0c7e08644734091812218fa113c6d102690246333832f03be078c1708091003a077401182fd044e03640678e6a8ccf022c5a785cb0bb63efc0cf86dd0bb2077476782350cd23c72326c3b307163eba31fc8d1012622aa318c8930126226a317c5450c9118b625b88988c57025c04a8ac48c5321044d68653136502be148841b0515006600c800f015d189e23986dc8c271c342b387dc8c130ef473240b1816207da25ec58f097a12c620384b0825705f40954605871615dc18486011f051486271815b0a4118063ea85bd0a39080e04982031ed117ee27f908d09f51776045879284ab10bc18d4247848e09541b945d78bae1cc439c8b8c8baf2e145d945d1816e222a2e4c035085e014c81945bd8102010400b45b7886600022dac5750b3a0e647c183091f6a39940dc8081002d155e1cb8ca306523f4c32f83e08847013c211455380c63fd22a3cf1901ca3a02281c59b0dd513be6b5847283af011424284030c061caa00bc01703ad046e00b811a891f005c4564489802e264a234c0170b6d055600b8154829f005c0a74457802e3022103c017040d032600b80c8843f005c10f441b802e106a1b1c01706c50fce00b86ee87c3005c2ee402b802e00aa1efc42f19390f563088053006601d42f38f7c86cb094c82140d580a60354124433f808e41f219dcfe11ef20fca19bc479067d0cce020803e8637184c80e8cf2860b01542148f368493014c36241ad8cee19cc6084163809612947d6876c821b004c0b140258676428200bc249002e0c6a00fc0b90a8d005e247801f002e0d94086401f87aa0cdc00f82ad0a05007e00b810d07be007c00b810d08ae005c0868489004a1cdc46740258546005c08684cd066e0eb405d81ad0f3a1ddc079833309de1cdc6528304803f0f5400f8017021a))) (q (q (ReplayFast.packedGroup 6 0x3440d8808481f300ec06bc6a71e3501fe7f38f0e80d71a7c04d403b807601ac74085f900fe111442490d71e4212a4787407f9d023c6424d807e80d700ec740806b1d6a019c787806f80de17e4222884901ab12a4790406b807604e40b880d500d6188c2208a3505f610e478c40d59d02189403482fb1e1e01be24d8f1880773a9401d806300c23c3c770803107da0b6a01dcd5b1aae00ec76890091e1e0e9c770804b1d4a00c4214806f1de6023c2ef909f1742026c7298223049608fc357875f0eba1d8c3b58fc51fee171405080d51e3203ac24c84671e42027c140807b01ae06c424740d5888a135486e85a10f0901be01d8ed11aae0e9c7708ea50062014c65d82db08523ad428380750eba1a0c19c8f2100a601d43ae8683109a0bf40ea8265033606cc0d89007052e012c34181d504ca427c5d0838f206a206460a403b9d4a035477087ef1de603e478c8b6304fe394c787822d007603a402a86b500de3c8c3af900103d204de37f8ef881f33a9406a8ee10fde3bcc07c80f10872266a07cc4411e1e12640c78f2081ab0354787844102be09fc7908f190d1609ec04d40d58076011478c8b631ca610a402980750d2e1d7404d90350022050a03fd0091e1d0116019843900a6035403f8f1b008a110478784390d0640d40ea808104ca12647298f210d2e401c04d404580fe3c6c21c803300a617e46ab8d5b133623840758e53008a020407c840107fe00ac23a84df0ab634944298f0f206a03563ae807480ff0174779807f1ca602040bf83f880ff02e402e8d551ab210ec075869101a9017603f8f05086604ec78d807f1e0a17cc019805300ba3c3c01b8e53026e3a0413f8f1901e213b42e482771e42116c23082231096026a09bc0e3026d04ee03f8f0500ba3c3c34f813b0d26026c1328cd51e4101fe029805d1e1e01fc78d8169211620847908e8102be10fc3548f1882d300cc3d8868320021404889836b083a394c28d809a80ff00cc029805d1e1e110403f81691d02099c211875f0eba4004341836b03fe026c2d9851b216e394a0b4c05d1e1e09fc0af8f1909da3c8203fc43900fe3c6209bc2670be604dc1b5800d0136088c0b4813b02f23c6a09dc053086a04ec341850082f3212c7908433094905a622d847f0b923c6209bc7ab065610cc211407f80ba3c3c22186230bf23fec00784d508261d34200405d885201fc30e805d006605e478c81371ca600dc07481690bda1294132809b200e3c820bcc03300fe187402e849901e23c84124861f0ebe1d74800868306d607fc0bc809a826f00cc03f8b631e0a17cc09b875d0f4a1fb4211836b1de211f4740809b0446116c24441378c3a0174341908b03fe41cc790407f80ba3c6c2f38137006e01fa09bc4271e3501fe72985e70c3a01746aa8d5900661404341813702763a04132808101a2017c75a807f00e9140601985e70eba1e9403982a71de113b607884a58492408419c4489a08619b47da80b287f31a7404d43f1863607c472985bd1d490fb602f806301410f362b584530a7d059e329809082130e6455140f5806a1f5a003c03501ea001c084863c820b10cc08240b58026003c0b3405980b202d20e9c33d03a5091e26083cc8007000c12343cf8006145a19fc003067d0f2e029872282e716340b943a7800643d21bdc00321910dbe001907c8673014c8454235868608d2191c59f0a41086610c85b485cb0ecc19c423182da33820aac5991865007600e8154840f0dec1d341d38772081a0b9c1c705c900de01b81d2815b0d2443c40238f7e12941b7401f8e2a326a00ac01f160639f41348e6c80170e8c4068712800b001400a800b111500560028737111d001600a80050795005600585d0800b002c00282190ba20ed41f68015001608c400282190ba20ed448285d90ba619f47df808b03be0c8c0f180bb0f3a39b473e877704d203cc25980aa802b002c11885d1038e0c8a002c231071a002c38a8173076a3ebc00283cf0d2900160b98715000a005401180ad071a0ed47d7863f195900161da82ad000905ce00585d1046205cc191c737119905ce11883ed0bb2174c33e83cf120a078c05d87991cfa1e341918f6902e638e404a8737126a329447f43ed8e6e24221e7c1cd038e229a1e6c29b017e0f8a1e5c7430e6e24920fbc37d03ed045626489030229002e2f4800a8463060c38a82308737078c05d88fa864722bc33a88ba863f031433b84b71d2d0c3e1a18b3080531524014426b84e209ac79f41a58b060692167ce851d1e0c3c734425b8cf203145a341e38b1a071c0c241e18386064a002c1e103c60e2412d800506e508c61db838d1f5d089e0df8e7c8017002c06788f083f30e8c0e287ac81c303841f640cf8e6223d2013c0bd11f9002e2ba801d0046002c1cc8f2912a2009c20a85af034611fc06783f90c36214411381f911120b3c48f41f9873215d424a81df003a008c06783f903f2186c147885104620b3c39c888e859f077c0fc828f038a0b3c39c8908859f0a7c581423191022484492891d05c22402013c00b12a2009c653409182fa165c167400b84620054013800b025a0c8c048831f114205cc08581a70e2a0074011886b037e064c3c58797019e0e6c05e83970c6238da1cdc1e103c602f43d68cdb181902462ba86d109fe024484d431f8016224a048c31f0121) (ReplayFast.packedGroup 6 0x3be2017cf19006200bc003803f82ee2532018cf1901e2151c3f78ef2805f1fdc75a805100023c1421780071d4a00f4038875f10263ce4019400780623c640008f051aae00d421780071d6a01440178ed1067e44540308f230a8e17bc038875f10263f8423084630136144c729402f800e3ad40188f1900023c142f98051085e00d40e782550ebe394c409900107be3f84778809b08b6088c4258f21093e0004782842f008200fc7404007800e141c3128065005e3f7c787402f9aae019419f8ed10fee3be40008f0500623c6421781df080a01541f88e81089200ba018c0070c4a00047828035006210742218f0f014201543fb80651df21fcc17e80750ec634fc19a83c71de61fbc85680d51d0100c60008f05000e141c2168f0f08421894792809b03be355c0508065021e0cfc0188ed11d021a5c0b84007800e000478280370fe23fdc37f8f23086613a4299403780023c1437f85371e4500ce37f8f22805f3c6407280011e0a10bc4cd4007805e3a040038625006242741068f0f00023c142108b95061e28d2018c07f0c4a3c9404d80311de609f406a403180023c14210803508461d7c800822f09523b440818f20805f001c31280011e0a355c03087ef031e0cfc7798f211da200bc78c827f1e4a3c3c04d842100aa18541178fd7081100be0c78f21093201fa003c1df00023c146ab841d005e3c3c22180690fb23c6419f82fd1da200c43f78ef3020203c472985b70b7a01043ae8eb502ea08440288007028900c60008f051e32151c2db87631fee168c29a402f8c4a10140178c5f2032043c1068e8102ba05d42918a57018a2892017c055083a00047828d57005e01843f7818f067e3bcc7908ed10c2a17cc20480370ff2394c4099001066500be7408169083a12cc02a80011e0a00d46aa8d590952128c2538f2104fa3bcc07185b7020a1d7c3ae8f23102640047e291150efe3b442d9826301b608cc273833a8003000478d80451d6a00bc7878067201100be01880011e3600cc76891171df2355c02480451d6a0dec770805303b603f40ee81071aaa356c6ac83dd0852012c740805f0b7a005c729807b010e00bc077874b108e0b6c3af875d0a0e14243b58683109a0bf418082ff02d616fc0d984f321ba4444222845b1e3203ac04e809f070208541a9404b800201bc78d40458062000478d80331da2445c09c8175008a148c0508a3a808b00c40008f1b00663b4488b813902ea3be42fc80490882402484190b921de100400d8ee11e4613942dd82c708563e2c096403380023c6c01990d71e1d00ce0008f1b0852015401980451dc2012c75a80750ebe1d748008fc500b61854790805900de3a0202cc7ef050e3bcc803836b0135012e0228ee103be00c40008f1b0096116c019804901fa1fdc0328ef900561aac001807b0ebe3c8c3b590ef088a3c6404681df0fde16f47798e5301e24292022c03100023c6c2148049008a3c645b181431ca61a5c04d404580660112025c0330062000478d85f9009242e41ff8f0f088a3c640258ee1008b32ec75a849b1d02017c022404b8062000478d804921723c3c06f8f2300063be42fc83ff088a3c6420184e5083a1fdc75a85230142073c5cf87631fee12d429840038be200cc35582d1223100060008ee101f23c3c00181471da1000e00080031dc10006076841d00621844000804b0ebe1d748008fc500b20fd40bc843f08f611e47878e530136016c0f58eb504623b4202cc04b065620cc076841d0062037c79185e30295012e02980ed083a012c0c58ed0809700040258030800303b420e80311df201ac1ea8ef31da207740c6817f1ca609342158c1b1e46178c02c8eb50b7a000423d9111025202ca000c41d0a8e00020c6c61101da1074018875d06561a0c4198fcb1f2e3ad479180fd01be306c7c58ca082ff00bc20e86ae80d703b420e803100d6394c0bf8ee10c220f541e58ed1065644540cd417f81da107407c8f0f00aa06340018ed080d703b420e806b01f205fa035cee107aa3b44289806a82ff1a4c790818f0361000e0bf8ef301f23c3c02a860f03be03b420e80311aae181c3498f2103d2394c01780e90d3e01cc04d832b083620cc7cb8f2318361adc00182850d0107a6787860f01da107431981e91d6a113c23d87fb09ca44420f4c0310b7a06c674080e31e1e183c076841d0c6600c4227800108f60cac06f819b90663e5c791417f81f23c3c01881471da2181c3a28b4b1ca6026c0178cee81f303b421f8f1901f200ea0b8c5bd1ca503e6076843f1e321aa4779895f07f103b601890ef0c661c02025c60701d900ee3488f20806303e4779803b1e363a946ab843d00623c3c0bf8ef9033205c4768804b161a0f3c7918ee10bc620da0b8c03b1e3603e477980311e1e066421e8ea50bce05c441b8ee082e300ec78d80f91de600c4787817f1df210f486d806902e235a451a8f21087e1a4478c41998c22182c7708f2100d235a20bfc0311e1e00ec78d843d01f23bcc752817f1da20f547e381991dc2182c17e8f2104fa1eda0bfc03b1e3600c4787843d1d4a355c1e78ee10c22124c1958833212e026c45981798d4a3c62018cea500763c6c21e803101f23bcc30781791df23f1c41e8ed10bc21ecc04d417980763c6c7528031028e3b440258b0d05de3c8a0b4c08d1e3104ee7f38ee0810b)) (q (ReplayFast.packedGroup 6 0x4dc07f814b027604442ce83850ade06244d0834b082a0ba423988150ae6053c0bb8107032e1e5442f838502be046a09dc111027605a20bcc093163505a64d0868101a605e40d68227020104ee0a5808d01fe052c2d784b3022226840b487310ade30446448b570ca604ea0b4c169026d057e398818f0571044607f815f076a04dc5ea811082bf04dc07f815f069604441c58f8b0995057e0a5813701fe26840af811113420b8c7b8846f0b0a05e408d81ad0e62063c61c837f19263fa415c415f8b3a01141db8ac715da286c2398ec107122bcc567815f157d03fe39f80fe83331324079418f98721b04648411d872a04720c6c2ad06e1062e1a5881482ff1cdc57d4179817a02fc5944171a1aa3da20b4c34b156d057e3608220829f053c04b8095157d053e5ed809315d9052e32389a08293133449c41478ca619545ed4137826e2a4a0a2c0950211050e39c8b56827b0e941d18b56827702540df80f2826f1cc454a41298ca61dc208dc7311911044e2b386c1195504463988afa82133e1c141410391f62842080c73116ad03fe3988c7281e702ec07987730eea1e5c3f1853b030903ee39b8c7281f31cdc5f240f78e6e2a52078c1c7144903be39b873d192d03b639b8b5681d709445e982e481d30ef430481b9029200da072c5970cee031429c8ff10c59038e207844c81b70ab41a38a9a81af0e5c65283fb0ffa180c39240d58de21c12067c6f10dda00aa064c677075a3aa2054c3490e09029605280a9003d030e2cf83c5076e3efc7ac804f0371030665983b707160604794811104860ac41b980ff006d01261cc858303ae069402480df080617fc084406b867a01aa04fce990b5d027634d8f0a811b15cc20a408788263fd42e1800f07fd02162ba85ac80ff15cc7f1407b896616ba03ac387205101ce01b81bc80e306444fe406f812a061405d82a311f501ae15e82f680d30e642c186b880cb11e43fe405f8b1616345aa405d873227c202dc3471ea604c202cc01f025a04cc051857c808f011c5d04053872a068a028c35f1f61001e16a8750800b0014003404f800a16f2026c0050aad012e0028600808b00143024043800a046a01fc00508d100f6002814e807700140e94037800a032201ac00507e500c60028362805700141f0401f800a00aa005c37700150016067800511e1005e1de801e801b1cec5004007871a115a000c0071e3600047828431002e0004003844d0019005e00b8ef3000e3c6c0cc80011e0a001c78d85e5062e00c47408063006a00dc0778e52806f005c77980071e36169482382131dc100d60008f05000e43ac78d4031800e3c6c0008f050bca3df40038f1b00023c140278cea805f2c446534017800e035a006c017001a3c3c0008f05006a001c78d8833065600c40178f188063001c78d80011e0a00d4417881320de04f2006c0011e0a00d40038f1b00aa10dc417883310260cac09e807308b61e24006402f84023a040af803a802f000478280071e36179483286351e1e001c78d8611027500362688f18800f000478280071dc2014c00681051e45003609b80071dc200047828035005e00343da832b0d5d00360038ee100023c1401a82d3001a3b440038ee100a600047828035002e3c3c01b8eb500ce3fec29b8f191e4600f42d985eb03fe026c132900700623c8417883391d4a3bcc80285df08c6394a01ec0011e0a3f842e0846108c63a9404d81d91ca500de00b8f0f001a3b440038ee100a600047828035060642cc30c81fd0c2e3f841328f21200e026c06084611ca63c642ef827f1de608947404017800e3b840008f05006a005c3ff87670d5d00ce02f808503c9005e0038ee1109a0bfc0ea8265100a003476885c5002e026c80386771e41005e02980011e0a00d40ed85eb0fa63f8400b875f0d5d00c613280071dc20c4c8038aeb1de5005e2c78eb503ba000478283db1aaa35641f585c11d4a00f4023874900f6030c00b8e80801b001c770805300023c1401a8d551ab217cc01781f11d4a00c43af875d102640043418fc508fa036c00681ed091a159411182c9059a00cc78c803704fe3c3c0ea884d0b8a085418084d90b1e114c27b40379e4617dc11180011e0a11f422d80db1f8a1a0c0038ee10be6076c1ed8d551ab23a0401b807901360304114864f1ca62a7c7fd8f0f0c3a07542e2874704de13643f285aa807b136c07d8310806f3b84790854f20b900ce0008f0508fa116c0038ee100ba3bcc029803506360f7c729809b0082212c1b28f2121fe3a02018c0071dc20004782802f006a1aba017c00108663c12003c0011e0a001c752803d1da200bc77987ef1d02013c0188ef9086607c2018c03d1da2001c75287f7006e1bfc75a87f11e4603dc3c18112805f00f47688031005e000478280071d4a038c740827f1e1e108402a81f1009a00cc77c403d8062355c01e8ef301d2038c7298e81008601841b7403d80621fbc2ef8e8101b2394a018c02f00023c140038ea5007a189401887ef1d02013c01f875f0ec6204c8008ff7006e3be413c8ed1041610742218f0f09d617d42548eb515623c8201fc001221a3c12018c0011e0a001c752803d1de600c4740804f007e1fd43b3910c807f001c01b803e806300bc0008f05000e3a9401e8625104609fc17e8f0f08420154038875f0ec6204c69f8037218e) (ReplayFast.packedGroup 6 0x8402d823d000e169c06b8ca50101056e18787da80b7016c00380211ea6020202dc0070102008400383890b4e168465284d3097e035c0d683b701860ba412c83d300b63a820acc5391321035e0a3873701ad051e39b89c481af264407289f681571cdc01940078042131c003405995d214bc57c4033817a02fc596400780420e242d385a1000e015c652868101a6134c2608059006602ac31b804d01ae1c940ac870481af151436487210ea6065a055c6810066329426983291ea6083c31d86231e2a3bf4783841f0e510166260868106820d2c3ed8ed901563c5413881d880af1cf4661400780420edc1c4800707a500ce19487091d4e1bc40678147009a086c3174007804208f41db859f030601641c485a70b420d041a383c50372056c06b841d00ae1c547a98ca50652016c0eb8001090e00cc26984c103ea100c18e800680af008411e8062800f3bf47508057000e3c5a06bc021047a01642d380630b423d4c652805b01ae135c1f28efd0d663a8202cc02100b23d4c6528f890b06012479486c9009a197c0ee8197081611320eec02100b207744288f531825077e39b8b7483bb0164717802080b33e2c02c40db8e7a315202cc02100b20d1c28880db0b4e168426084d301a6077202ccf8b0042169c2d084c109a6131c0ee80d306a2167c11e805883bb39dc39e8737017e305a0edc0cf0e11033624180cd0265076652d8a190222294a0ebc0cf058a207a0ddc7371481063e632873318cd008601080a98e86049a010c021194a014e3a181d680431d0c01081b303ad00863a181d70042138436981cf0de202a450540218982168426987430abe169c010873718ce23e40dd858908a61e2c3c8880710021dc4235868907ce2dec2558405089100863a184c10b42134c0eb85a7033a160c02680210e6e31bc5a280bd00a60534291840b031d014e7ac8fbf1cee006c81b402183ae3ca432f8583033a060438a859f00a600820ebc7370e7a31e20eac0bd017e2c920e9c2a11329073e0a382dc837b1cdc5a941bb98de30bc0c98adc836f315c56a81931845005e10b8016835b1cdc4fd41a584b225720abc97d132a03944ce414d82ae05340d240218042329a0d2c1531f7d06762c186f10099065e31b8639005501ce1de807282b31bb40a340218042138c1e1402582b200920c7c52f18b9054e05181ac82971cdc4c84149868a2b2436982dd10a2093c5af41438e6e2aa208ec7371689034639b873d16b9020639b873d1401018e39b873d152d01661db81bb072a034440c801100b20672006c0630e820032031c9e70e662792029c11d036e054c2918323108a018c2a1801f0102014a09dc73715b9049e39b89e681f71cdc4bd40f780f2131c4d080c101fe03dc0bf858701da32942d0814902d201bc07d40f781fe01e416580f68183030407f807901e3214430d84b8818303fc2c180791f9e03041c689a11ea61b0c3f08f89194e12140938b1108fe132c37f85af08a202dc26680f11e223bf42188a7c824f030403c80ff071a1d6c0b285831f9e1f843618f591ea6006c6538f891342131c129848307ae1bec09d8d3d161e2dc45c180bb059d006e00d800f026503ee39b8c10818301e407f82cb01fe01e4058cfb50b063e0438a8f530d86030465380fd1e7501e64d080b1037a01e40a58ad7037e2cfa03cc0b1037a268403c81c5028501e64d0818f01fe06f407d8b3f14e63c7c6348fbf01163ed41cc85751f121b3c79485af18e6027c3258079024e12cc821870f18c2159405e86730122139c74a418f816203fc0de80fb13423e2c0c781c5027a28920c7c0ff1f1603ec539813d9e3e00c40248575009a205c071c63701c5046e05e8480806b15ec4a9865d006902c608d80b101fe063c0de8ca5027a26841548197034a024c39c892b16ad06f607f82af01f5069639c8be4831f073c08dcc73031e2b5c05880fb01fe2684652811b1792024c1578bdd167d063e05880fb01fe2684639836d194a2cfc08d83b1037902c607f80fb016226840e9818f034a0abc09e41a58bd2069439c8afb120e0abc5ab41d38162073e07f80fb06da04f44d082a90e722d5c0dec7bd125506ce1cb85b883630ef410c40b1934231840588b3f18e6044605e8597176e19cc5b440b18162268463080fb01fe0ef410c8ad70ada02542ba85e9185207dc3c888010ee2192c32b8fd3072e2f22058cbfd1342044463080fb18e619d42ca8cb5017e08241c18bc9101e0d3c3bc80b1180a177456b40fb934203ec05b41ad814e007a0d2c37906ee2b3a0cdc65103ce08e20cbc73915f5063e39c8c88831319dc83141698e6e32220a3c6630cbe00aa07dc74301f504de33b862c82370a9c08d40ff81fe0a5c09b8851028d052e0e581c51549051e07f89a105522e2209dc2a316e1046e1548bc882230a8c1548bfc82030e2415540ff9756046c07f813b0222052c080814702d105e62e3892c82d315cc1da83850ade04dc2d7834b0b5a133c760854b0a9a053c35f8169011605dc08381970f2a217c38f865516cd05a635f83850ade04dc4d08169031213f424881070c961c7c42e87590d7a065c0df8178831313e40bb41699cc612440afd0ef02ed053e382883f0e15051e07f813b076a31f409b4101823603fc09d8111031204dc4d0834b102a02cc0a7866d028e39340df81008237)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc123815d8e6e2b42030c06102b908ce5df8733178105be39b8c2e801b092c18c824b0e86003439b89e7039a0a8c02986db05ba31bc325816f179e063e29480f6801b0c6409d83490526412c053800d031e08cc12a865b18f109561498233209632d40c7424d80a615fc0f5424b85d2079a120c29b02dd02b61c780ac83d726e4029416f842a07aa056c3490db202b4434870b0e0a0b0458e40a7823e2d3c05380a3007a05ba106cbc1048e2b420fac3ad0f95004e009800f02d507ce21c843d049502d605a866e827f04fc81141cf80021cb477b41a5868e0e3456486d303e5055e0628288824713742fd4119897612c201ac3430cc200d2084c0c50cee1b2c58b906282070d7c1b382c1015d03567f886ca81730464091801e810b1384369834901aa073a00ac0150b620424081808502ae2a2a042c085020606944a581d909861cc428e80b9008a284c33984530b2a025425788090e9a0ba43c68a8f082e29820ecc73112c50696022894b12ca1d3424a82e9142a2a5c548855d14c60254329820c810b07d408181d90b361cc404281a483b307640facf77020504ce05f80bd1431040e099810315121cc4545810383ea04cc07f810304821cc422c81a4848304cc07f81f502061cc402282408207040c22c81d882070c341c581030116259454b856b0ca61d6c53680bd06c2320436541f5826607d4126873105d2011407f85910e1e258c5478a1314c213640bd8095051a105a126c13303ea0934128c7310349093609981f50e6209061c5875b01fe258c5138a6b045b19cc05e8b4683eb04cc0fa804505d22a5c2b5865312ca2a4450a822d14c507d607f81f503b108b604a820d8d8232ac7dc841683eb0c34081808b12ca2a5c54884c90e1a042e2b58653021506964b18a27037e284a099c2af034a256c51081bf141e3d4c24b8fb5055e2884543895b00ee0e3436981330eb6329c824861b098e299c2418a53028202ec1518e68834b3d4c15781a503cb253450281bf142d07664b28a15037e28a20d2c44b0c960abc1c6830d0182022c099875b0c36131c1eb85af09663f540d28a2314aa096c53441a589b215943878091142d055e4a587311511042e26c8090821316c400a810b02ae07ec3c9808b034a29bc50e895714f2166405e87310ce6042431689511e522024538864b0fc615941b041a58482071439c8964821716c4085815782ae0abc53b8739152d042e08581578e360922085c015021204cc0fd410994ee289c0e289628207011451440cd8ae213fa037c22d0e2500863d081f4803715b432b8254802b16c40378199002a008426385e91ea6006c5298a8b141e256c52f8a8503261e2c3cb8b73055e288200dcf530bd2005401084c70896192c1c685750eb6125415780cd0206006c50a4103802a17a47a9838d0eb615d424a82af019a008426380d303b219d405f86811cf903360b28131034a255474e401b945215b404a8102802b112c010830d04a60f5c1758fd90766011424b84c71ea6033400d8d3d0d0200540ec81568043112c03b85fd0cd619042f48f53004204cc098810914a62a2c5078a5f150a19d40858ea2821317a47a98131016608340848a43149e281c5228a470cea042c720410983ca0a7421282150fce0942010ca37004202cc2f48f53049a0424520424d841a04c45038a45190e291a084c021041a112c325824d021209461578a02849b192c12681098ada0422126c1111291079632b8a0903ca1e442b680990499092e2198f628483287439c8a288333290439c8a3280df01bc2d8410984a216a2037c24900de066412481090cda01bc3298731048215dc1c58045145212543ad8a9502ca092c536424181663934106c20d012e0254503420d929202644a74109821201bc0ccc73115150426037856b0ca61cc4084830d008a022c2638103145104260cc84c71452296c4b28a150a3a0a8c2648095017204220ccc6530ad6131c0818965012a2852081ca5b12ca0a8c0cc406f952e2a244b1806f0cda29341068097020604445134103808a0bca037c963152e2a242638a5900de289c022851d05d2284c05c8a61012a09047c281f680df0a8c2648599017601bc0818a1301160c3212ac5a9013209463c8824d90020d82125c1411d6509261218a790e7e2a5a121c7310e7229da11fc4cd137d08e61c3875a83e707cc16e422d8f3e219c366421d843a08b2035c6d300d500861da8020846708cc5e7874117d508ce39d8733179904ce1cc85831f7e3ed47ac85b9026508c639b8743179d036e39b80da8433168439b8218845f1cdc4da40219ea62b24010422d877240a2114c967013225fa08ec7430239089e39b8b00844b1cdc52d421b8e6e1cf460b42198c8e2faa109c73d191d084604b887c83fb07f41358e8904d23a1a106c6530cae29320f9c35f03e5082e2128b20840718ac4bd8099136908064bd8425136907fe3398b2c83fb3d447a382671d2d035e01980d681630b2c0584115839604520fac70d079901d61d9807481ef001c07b401d865200720f8c1c7073507b62b884ee83d70e0410141e987420e941d18b2c83af1bd40eb41e78e86282a0f2ca430b5228220eec737180506e639b8c6e826726e4588813282b31cdc633402f9716300a010c02f1f7d001e01084c7000d035e4e280c51321016e0ac89c4800f) (ReplayFast.packedGroup 6 0x31bc633802381ae1a040be867709b21594229813719f209b2010c005016e27fa00bc1511e6100364c780bf1655001e05e824c800b00140038053001a1b0c058400d8e8600140108007023a00341de80530e2a05bc0f586d305ba079c2a085450692008c1948017042e032c0f782c100e600dc057803d04a60222011c00702760014113815900460734029816f047e0b72011c007024d00863a180050042001c0b785a100a6133436d81b90046089c0ac86c3027602540e3806306920b74369839309a611c4725823105f2094c194825702060bd2011c52901d9008600380a8803705f4010400780ae006c00382e920a5001e00380570292001c0d28056803712fc003805705ba1bcc0118063004a06341a380b9070e0ed41e882970d86192c39b801b158a009c578401b80b202540e3801b10b62f1a02ccbdf04160f8a012c05700c6001c002808502920d1c03a402380ae008c0038063031a0692011c057000e1b0c07d81c300c61bcc1198005015605243618200800f015c00382e901a1001e02b80230102071c0318007015a016c07b402380ae02040e38063043201641da802317aa077410683f70f161e5c02f80ff004a036a02fc05700c6008c02dc52903b9016602b808100c6001407680ab02e205cc106904b0425015e02b805900b60b2c002824a80b7001439b8b3680b301640e3805b01ee14a402b8f53000a1cdc61b405b800a092c02b838d00b60ed402c800506962f541e8829702ba1cdc266848b1781016e0028ab504950166002824680af08ac002c7370e862e3c0dd805701e2016c02b8005038e07341658142800b015c618805b00ae00147a982cb00be016439b8acd15522bc40b9852901ee2b1202cc0050e6e015c7a9805f0696016429481db02fd017e39b8af8800b016c02b83c11ea60b2c00280cf00be1cdc07c818f164103e60c9878b0f2e078c0c78bb880bf017c0a580f903ee1e2c3cb81850e6e2d5207cc7371909033e06780f90a521cdc0c1842516a503e67b4878b0f2e078c39b81470ac600cc1ad40cf9ed21e2c3cb805f02960614120865716a1001602b82cb1ea60d2c1c68ca5000a0f64330865d02b6062429480f9019e1c24158862307a2148c1ce813904361cdc59041898e6e2f8a0adc057071a0f643258f530696016c120814b0a5214bc39b8c0703b630420a5c737181d016e02b838d06960b2c0a5805b038621441e9815b01f5016e02b80f100b5056e1da861b0561016e02b8f53035a0b2c5ff834b01f6016c40a822f02b608cc05980990b4212fc2698cc50311056e02b838d0596052c07d8f53035a07843c58797069600141ec85291342076c37887091252188c11a85230272086c52583a913b5016e02b80fb1ea606b402d818f045d016e02b82cb02963d4c0d681e10f161e5c5ff815b00b60964119415b80ae0b2c069868104463d4c1a585a10562098c4d081db02b6135425f81fd03bd098e294899e81b7207406d42598e1e06220cac3310329095612d89d4849b03144e14027854e071c2b080970ee221ec013419586ee0e7a0c4c3810ac202640ca879110021e540bd8188847f192c22a823083130624188413f877e04fa115c73d0e6e30f2113c24d02dd08960c98c848313139c235418383122cb206ac0d5023105c60e181708233163c08c402f96fe00ba08ac2a90229005e0c1801681db0b1c076421d8cee2b3200fcf93003d076e1c680050cc20f6432e863703b5086e2c681c3193e0782108c34b02e9082e05e89f683ff11ec27e41f18cee07fa0e8c20313ed0626601823d182101d64dc85490de60b7436987150e0a1c2c1f4825f0cd6175432180750ded05c60b8876881730d241c98715017201aa012c6f50049061e10881d1163102e615e8b0b0172061c10e41698fe60a3a099cb4f20962c4454f816a811f221c01d4021804207d2031c1e700c60b743698347070e2b241eb835f16be2b0404740ef826608aa076c085001a03b407781c7134103be07b80ab001a02140768169031203bc149873717ca1cdc2128afa831329240b989a082d3021407786f302d1021600680850312071c0e181bb01f60a4c0e38080831306240a58737039a2aa20c4c21b037502160c480ab010a001c0f8808102e608620f8c1bb05261cdc262820104060a8c0f842018e6e0802042c1890156003406881bb0436021439b820b1551086e14980d0831306240dd821b038e070c119904b0de6083210dc1bb031202ac003821b046608fc1138224847f0a4c109c737042508ce39b89f6844f16340c287990f1a3da439b8bde844b1cdc578421b800e163482586f30102061410c87990f1a3da4106c73d044d077639e8737192906f614d9062831300340de86f301a102ae0c4800d0156086c361820c8157089400681dd04661cdc0558149182d02ae05582338e36086a0a3c4c5047d02ae1198147099a02ac2b1873706b62ee2119c2330e6e2b32119c6c30e6e305a0eec74303b9083610681c3038e25b2106ca9d039a2602006c743001a083412a8bef059608ca12ac31903b908ce39e8bf4841b00343a1818905d229420c4c73717ed040614e818881631d0c0b7400d816208340068743020205ba106c00d049502c63a1800d02de08cc05882470e6e0832125c73714c5091e39b89d084670034119800d0e8629d40b742338102)) (q (ReplayFast.packedGroup 6 0x22c5fb870f164616bc794809f0966192c02c8bf0803700743988017003e214414b846f0b0a0e2c50d83b3061a022c1718045003a3dc40038b37186e308406b84d902821b2c00d8799186a1eec7c588251781007e00b8577082a007c00e80171ee2001c012803d005e1cd412d8c18804b009400f801d002e001c39a8f711776196c0298c24807b0d0c01b8016805f1cd45974025803e007400b8f71000e1cd44e3401f802e15dc7b88007185e105400b80071ee227440398b36803b005c7b88007003a01141c58a1b076603c461e8b3504b6307a00ec0170aee105400f80170aee3dc40038025072a1e4c02f8f83005e2cd400e8c2c805f0e542bb81810e2a328c7948083005d009601286d505661ce401e405f868600de7c98030804b007c00b8f71000e2cdc0398c2e803f005c7b88007139e274478f82af1f7e1c3c4e589831e52027c2d7808b09b2192c02f89c8803b005c3c9808b053e0e842c980bb038a01ec2404017800a007c0038017003a0d2c28880370d8628fc0028b5918a627f40128c98806f00144e68c1d166630ec012c0bb18f50076030801d0692412c5a780a71f3e1504035806d004a00dc35f89ab0cc900de14f8735006d0096002904b004a31da035c00520960a4c4fe8c8b17ce32d464c401d800e0072030c00d000a001c00b801d00c2141c4c689e313ae050403589b1053200144d8871b0566195482581330cda3aea035c005131a05042c983911f1627cc0d089f909b2006a030c29300c1005e4c48005000e01ac75580170a821b7c7cf8c2b074201f2035c005000e007408f806b00c201b40c88071038a1cd45ad4071800a001c00e811f00d601840368f9f0aba412c5a08c770256318a036c00513c61cd44ff4061800a2d64038806100d901f600289cd1876164405f86790e5e21943e28757037a082416f8bbc80db001463a8293185501860e289fc803b001405b89cc800f001c1b6801c806f0014646822117d1005e7558541068606d40a883bb002e0c9c0308357208e068a00ec005157a001c1b6800d003900966318cb51795007600e8577082a001a00ec005000e27f44ff82cb0e72278a003c0070e7e001c012801d0e622cb200ec025003a01b401b40758f321e6c309875509421452036c30d01160b8c00385af09661cc4607806d043e14ac603406d8e1a303c0858c0a806f009400387311805009601280070e622c52012c037003a001c05d802507160b8c18684970116041c428834b052e0bb403e83ad0e6201b45f1810918a101b6360856700ea164c0be8bc70cee1b2c06a806d0f3101f6186808b05c60eb405d85931f1605d409c81af0f321f8c42b808080db0aec42b806d0f9a0dfc26c86c10ace184c08984f105b2117c03e40818e620204642856b025102061bf86c105722e9203ac2150475009601b801d000e01d415986d50176009203ac1250e6231bc2b384d90f26022c7c5870d18ce13240b34037800e00dc3988990806f001c01b8731138900de00383ad00ea0e2c428834b052e0bb40408731006d02061c582ed05c6164c7c5808109b205d409c808500360952042c01b13ed020639889fa80eb001c031c73113cd007600280b7000a1b9c003c007003a018c39c8c1680c7001c39c801d16ba018c0038073838a02ec34080d31051018e003801d00af1ce4500401d800e0074011873900ad017e259805880b712cc32580598aca024202bc1e907320c2404589c5165a0aa40e2892a8047001400fc0b7138100760038739000e007c00e839906120f044c8829f1e5232e434080d301ae07c4746401d80461ce400e402387320c241e080bb053e07147948cb9057d00767ac839906121c541e08181003a3e2409f8f28803b0e64184808b06ee0a84794864b003a26d47a487b90f82032200ecf290b0600c432f801c803f0014003801f016e263200fc005001a007c4eb814105760cc47ac8f89020e1afc0fa87cf05ad007e15083c11f7e3ca465c80d30fa2031433b8e891d1a39bc3528343200e0f247a5400d800a02da003c01f0716008c02c8057013e001c02f89c2800f008c00f805900ae027c7c5838b05da034c3408679000e2c7c0068b3b19ea081a003c6790d020ebc0038b4713b22f148288101099e1f1c62488030231016600f838b004603c402c805b00bf2cac176822d17f5016e00f80f116260164011801f01e20b8c1c580bb05da016c33c8b4705c2313202dcc7b189d016600f80f11349015e00f8023000a0e2c05b800513822634176825b13ad007e011801f00a73e2c36a82b3007b034c34086731d1a07544c38681137619cc5a4401f8046009c00f8b4313ca300463280bb054600f4092819f0cda0acc4658bcd0cae3a2a01ecc6505c231b200fcfbf1e5232e400f8987164a19d4151868101a60754746401f9f7e3c7c7ac81171e52020c65c864b1f12022c7da83990e2a0b1c0c0803d0d921a0401780d303aa0d0c00f80a30daa19cc746403d8e1e27844ef84d90aca16bc2598090805f06a43bd4023804600bc1c58f8b007a28045f58b5d182e0eb414d82ed0212315201ec09f004100de4da8991138a04244ed402f80463e2c4f3802f168a300c05d82b3004b034c3408ad88047009401180f10049009e00280b713c5008e17180d30b1e2d7460b8c8f00463252012cc791e3e034c2c78b451806) (ReplayFast.packedGroup 6 0x7cc228802280ab15d4017405387d217dc382404d880e008a024c44f015e008a018c35d004500be006803c804701240118c5d0092008c3988c5b0092008c02c80370062008c024802f167a0abc02c40318092008c7bf402f8046012402e803113ba06fc0d380590e62316c2f481b70f161e5c02d4023805e014c011802f002a15cc2234023804600bc52e8a83005e0174018804d032629ec01787311ea62a02011c0550bd2008a02ac0550e6200bc5414055805e2a02026c78b0f2e01540d3804c80ab008c0178015011a287a026c02f143e2a0c5db8958805f00bc01185af0616111a017c34b00ba00bc1da881513d6015402680b30cda025c7264055804600bc1da834b102a27ac42882970ae610545cd805d00621cc45a68bd7010a27ba017c02310a201542b98415092a0ac43948b9b194a0e2407f875b005e01bc29e405d80ba008a02fc08102f21bda02ec0550b02125406080071469016e0248275176e2cf202ac8170045013e0c3822913150136031878080931ce45cd4031809a00c45738575009210545504049809a00c45738575092a2b8c0d38a0d04ea2ba439c867315aa01bc4de802e806f1b442bd81ed0af20cdc2d740318e622ba2017c05d005e09d40468f3d187e00bc13a8a65076e31f479e8c3f00ba00bc13a89d3008a2b4c1578c49188a194c26480950cda02cc2688e5c805f00c45698f3d187e01740178c490896192c4e98037194a131c62282af17f215b404a84c901622ce201bc9d300622b4c5e1809300ba00bc6248c4b054e0abc59c8315125500c679e8c3f00ba312c4e98045061a2ce418a808b00622f0c153892a8063017479e8c3f061a022c0228b39005e312462589d3194a131c622823717f100be3988c4a80470034017400b8e1a114c3ef8526800b00340028073076e01ec1c680a307a5001600280310392008c0054031800a017c02d80e5016d008e1328022800b012402d803700c2072403d803107621c3c0bd86f310a227ac3b08ca50046015414b83b500d6013c002837d057608540ab40618062016c4f48b6b0de6015405c80690e7201843b08ca500d609cc02740b984ca02de011807380e60182058c2a301e5025e04b8cc91745025e32a865316c901f6111807d03a1018e111809707de024c56f405780c61cfc02b4097812e0fba031c06313c9025e04a8097011d02be21c843d08523db2056c677182d02ae1aa826081531ce439f8b5c814f166c28f8543092902963398677181502262bb80070111023e052808f157502965038ac50e6212e4561408f8e722b12011c00d004601ec618803680db0ed41c382bd011e0bd201cc03900d9028e006834b006d02460038f7701fd022624a89a0810b024c5ee408381c2393406c8e7a8103170c427407d8406024c57840758c52112c02f8657009d01ce00687390061011603a804500e6030c03dc9e916d501d6022800c80e703040038045001a00da002c00512d50056002801480e30014182406d800a14b2035c00513ad01a600289c080c300144f1405f800a27ca02ec005188d016e002898c80b3001462c4055800a2732029c00514fd013e00289b0809b00145724049800a25da01ec005134500de0028960806300144ff402f800a27b2016c9911552072c5a2402b93ca06fc53b801b15b5009e3988b42804b1c5c38c802a80430084555809715650086049809516c900762ba804c8037001c0608f770019005e00380c11eee001400b818b000e03047c5823d016e002e069800a802f001c0608f77000a001c0608017033a399a00bc005000e0304733814d1eb23efc2918117002e054a005c68109a6002a00bc58308220132005c005138227cc18f898c800f001c1a48e82800f001c5ec800b002e006c04f80210059006e005801d0036008639f87391879007600b813d003a00f200dc00b000e005c612802d185e1c3c0d88f1f1f7e2cbc6138f290b5e022c26c805a8017001c5ec80170aee006c20a846f0b5e152c0058f8b1d32009c0108024804f15dc09081ff033d00960128731188227941168b42804b310c4f38bcf168a31bc63c8655017a0094089400b802e006c005803d005e15dc20a80218e721cfc010400b805e005c2bb8817082a006c0188125004e1ce439f800b140100be00b801b005e00f42bb841508de16142d784b3102e107401b8731171900f60038fbf1e520eac02e8a9f04be0adc0b4403798ce310c4f38bcf168a0a9c04b865708a602f436587990f3a1eec3f1875703360d8423684ad0aca015407a402f802e205c01881250bae009e2bb804d0092038a012c8550f2e1b2a005c2a9001500865008beb054a002a00fc59d01d1002e62a8b5d0042002a00dc343003604840bb401b802e11bc2a685af068615dc003801f1f163a6410f82b7003605dc0ba804f029e43bc7318490804328040e28b5c803f005c1a180370bae007600383b907560adc034401b8686006c00f801d06b20c2200fc34307720a2c14885cf1f76091436e8707064205d200ec0a5022e05da00dc3b9040a14945854017802e2f64003401780421ce40134007800e005c7b8801b136e007c022838b05c62c8c5f98bf702fa164c26c801d17ea286c1d98bed02821b8c05e815500ea2d1a00fc0171ee2001c00d8bef0e722fda00ec017055e001c00b8f7100363c7c5f984d91f7e))) (q (q (ReplayFast.packedGroup 6 0x1bfc04240278016009c39887390055007e01d8019009e134200cc34b0c42020c047802d0c3e173400f8019102a0ed44f58068803300ec268802f00ba006c15880d3194a010c00c80fe803f007c34480230089006600c8b150dc62c1a00cc019155a06fc4ca40198032016c06280568033006433b8056811f0d2c032c15f029d004610b8b630c4a187c032898521ba004400780ab052900fe01f8b08805b00b430f8621004600cc7b98f61011e11e406e408f89a200b601b862100663dba005c00b005a07140df8adc811b01cc045c06d00dd02260e58fec80c7018c39f873118cd002e0058990805f02340174001800200ba042c0cd005d020e053802e81033f94017407f882a00ba03ec21f005d01de03b802e80f7205c01740759e5600ba039c59b005d01c62ce802e80df16b4017406d8ae600ba035d069005d01a63818668804f02a40134031889a00c2033c0291e9d018e6328739191d017e0e9899880bb008c0198efa80af008c74a4027804e2d12028cfe70dd223bc183832c808b00cc7af401f804600cc7ae4005800a012c07f4005805e007c2c7801500a20114046800480a300dc017806300a2290402580570e6209445098a4d144e0a9c04983b10235015e520804b03b1014600a8ca51f16290402884c70d02034c07782510ce639f2028ca41002a3294121404d809a0274784404b833200540178ca51456012c14b82af00c625340f28a1714820214502404f994a0ada025c02f00960cbc0108a2f03323d4c03b8cbf055e018c51c86bf1462281415d81e50f1d012e0cc8015194a28ac0108a2f071a32fc157806307a228c450b8a4103ca0ed41398a2c807b00f412e81630071011e65285d6800f001c0604039855200e201ec2a705522d82006c1ed005d0026267800d0011007602b803d003a278402385410a961b442bd84fb08f216ba023c9df096e015c00e89e1008e00f42a0854b0da225442dc8e290af613ec066896f06ea26a432583e7020e026423240478ad615b44f2895112dd007601e859b1342255c003896f0ad213642ce898713ce0ec4387817d0b0a19cc023801d13be114c25b87dd10c62024397850b0955011e01e859b1342255c003896f008e1e340c989c70042015a023c03d0b3626844f386730b3a261c1d8858510c61e64397850f0355010e1c482ec80832a644b481c5155d00fe0df81c1133100ee2d7802e803700bc00d8088807326641518b6c804710cc01140378872008a019c429004500a621e8022804b080c02e40218bd200ba00ec03d003a087c011401d807a001c20e800b00ae1ce401b852b13c1002e4bd81c113cd0026267803c8007269c39c8998800300040018009089a012426780de801303f423b80670e120d2c1a08347003a058422c813080071c2c1a58341068e00740054001883a18e410f80010df201dc00f85af0052111422180910df215e442885af00ee1bf401d800905d22adc28e804b047a011c40a828100be009404b80211cc2396c72b80031cb10096314804f007e0744035896880131be437e84b3052e00ec09c8025070e3b045d784cb076a093c2ef868101a6002402d803f00663dec72f80391ec900fe02889f68067194c4c7845d1385002634080830012039c0f880a5037e194c0568679159500260198e7f1c7239cc00481048067036457040258dfa1be431980fd0272011c09a801300821aec0128389102a075c34080ab0c9600cc00c803f1ce239fc73a80031cd500ee07e82ed0766054411c838921a204bc35d802580ea269439889a6803f087c00a401d808a3ddc4c48164800300041a58341068e1bfc00580451eee0072005c131016a15c40914001843e18e43828001076a205424e80b30016167417482af0a3a16bc1eb86270cda441413f82c3014e03fc0398097013600840388e5a8017087c00083b5093a205405987050d7e18dc07e80250b5e214450d89eb08860d5c33680a7003e03fc00786bb0026010c1928d69007618a402781d1001601442b5856d0aca2bda027c0691cbd002e0e8804f0b3205f4028806b12ea023c005897880d7026439889b280a31cc44fa403b902a0ed424e8074804b087c00083b5093a00740288ed5043e000440a83b5093a007402881310bd219b417387050b36445400786bb20e2009401d806d1ad215542a48559104d014683484430a05009631b8639004a0b0c8098325032e04c427a836900a219147e1401d821a01aa00cc0bd017e2c12000c637021e1c1488a863301fa04e420e85af07ae12cc22182970d020ac41c4801d0eb60f4c1db80d3014e03fc0b5801901560004325803380b61ab441c8797132a07d44be4019808201bc0038018800316bc2598309007e00040198ba51766051455c400180021cb40e78f0d0dca3b7a01fc0e703e206fc339821c803f007c42883b5102a2f544f58a1b016619b409780ff06ae0d64239803f0a9a1924206827d064a01cc03ac66d012e00840708e4c80e701d404d89a70dc6265a00fc01f156d01be035859d00fe0052035c0fd02ca2624075812c80d319cc4d34063861a00542d7847f0896290403180450aee19cc0348731144e125405e8b47018101a6520830d002a16bc23f844b03b1018e031898914d9018e4c48731002a027c5354061897a008a005c4d90015017603e8bde80b719cc33b89c480b3) (ReplayFast.packedGroup 4 0x5c011801b069a00842eb4023856a008c01c805e8037154c0284017802600ca007c0130066004c00b841309a23fd42e18479001e006a00cc013002e154c0068001000e0c1c20984d11fea170c0078075003211e400dc01b0801006600f8018803715ec2eb4017801a004c01f83070dd200dc015850f00523afa009c073001a022c2688016801b1bfc0228001001a188c79280810bad003637e80450dfe020c020800d0036000401d80a109a201b403f801e801b1bf402280010036020c1a186ff02da00ec00684d100da01fc00f8013130a0172022c04b0fd5010e0458014805b01e4018807b08f200b40fd804c805b3ca4016404180f201dc07f400580020234002403f80f200ce0008004803b018c000801480231ce400e4001869600440008041006500461a5803e8003010c1a5885100a605dc0ba8001002218ea021c043088600ea021c6230082106410840418696023401d84d1007f05dc0008174802f016400b804880671c2438586e902be00c2017ce99049100b60028248805700dc0148f74804f00cc033401980520062011c02900463d3200fc041011200fa00cc0231dfd005e00b806b010d005e10783fb07fa170c0638048802300ec268806d003e006431082b5056e005c041806f00fe01e42a5802701420174008806502da)) (q (ReplayFast.packedGroup 3 0x1c55c4009874601c40398003000e001400582a912561cfc0128ab903f21e5c3f487990f1a0aa41d1800917d600845e0819503262f1c01a8be280130a9c5f040058022001405e83b10f5a1e743ab800902221ce403e8b86801301cc03c867300c100160398003000e01c400f400380e2005400181fb005e00ea001c01500760024001805d007601cc03880150012000c0168479000a1be40408248800b005401d847900e601c40048003005a17e403c80a1021a10042bd82488007000c039851918fe1c22001c03b09a20014268800f001a00c423d84790006013c2eb40038062009c01e8002801f0064009800d001e) (ReplayFast.packedGroup 2 0xc02a80010bad000e001806e8003000c0008042800701cc01980710006001439c8b14800b000c0388b08800700144d38003000a2e3a001c0bd000a07e43cc878d001201c40398003000e002c0068115008e007401081b3044a30d2006c0730006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28779 : (runProg 6 (evenMask 217) (s28779,get4 s28779 0) p28779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h39 h44 h56 h64 h68 h72 h80 h84 h103 h108 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z960 u20 20),(R (R Z4903 u72 72) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,Z5540,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4006 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,(R Z5019 u12 12),Z1184,Z1184⟩,⟨Z1967,(R Z5788 u127 127),Z1967,Z1967⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7080 u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1365,(R Z5192 u127 127),Z1365,Z1365⟩,⟨(R Z2186 u108 108),(R Z6176 u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7448 u80 80),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4770 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6420,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1091,(R Z4928 u12 12),Z1091,Z1091⟩,⟨(R u4 Z1822 4),(R Z5597 u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2603 113),Z6674,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z273,(R Z4094 u12 12),Z273,Z273⟩,⟨(R u56 Z1210 56),Z5063,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1989 39),Z5935,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7194 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z498,Z4530,Z498,Z498⟩,⟨Z1406,(R Z5221 u127 127),Z1406,Z1406⟩,⟨(R Z2238 u108 108),Z6220,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,(R Z7484 u80 80),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4793 u20 20) u72 72) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6472,Z2435,Z2435⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,(R (R (R (R Z4951 u12 12) u20 20) u84 84) u127 127),Z1124,Z1124⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6913,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,Z4200,Z314,Z314⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),Z6068,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2965,Z7390,Z2965,Z2965⟩⟩,⟨⟨Z531,(R Z4692 u127 127),Z531,Z531⟩,⟨(R u124 Z1446 124),Z5263,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),(R Z6302 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3280 64),Z7592,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z780,(R Z4821 u72 72),Z780,Z780⟩,⟨Z1606,(R Z5442 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6514,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R Z4989 u12 12),Z1146,Z1146⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨Z2777,Z7028,Z2777,Z2777⟩⟩,⟨⟨(R u4 Z358 4),(R (R Z4274 u20 20) u84 84),(R u4 Z358 4),(R u4 Z358 4)⟩,⟨Z1342,Z5150,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3012,(R Z7421 u80 80),Z3012,Z3012⟩⟩,⟨⟨Z559,(R (R Z4746 u12 12) u72 72),Z559,Z559⟩,⟨(R u93 Z1490 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6358,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,Z7739,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4852 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3682,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z982,(R Z4907 u12 12),Z982,Z982⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨Z2575,Z6616,Z2575,Z2575⟩⟩,⟨⟨Z244,(R Z4022 u72 72),Z244,Z244⟩,⟨Z1194,(R Z5027 u12 12),Z1194,Z1194⟩,⟨Z1971,(R Z5806 u127 127),Z1971,Z1971⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7110,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z466,(R Z4418 u127 127),Z466,Z466⟩,⟨Z1374,(R (R Z5197 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u44 Z2191 44),Z6186,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7455 u80 80),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z671,(R Z4774 u72 72),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6432,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z4936 u12 12) u127 127),Z1102,Z1102⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5602,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R u113 Z2613 113),Z6681,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z291,Z4124,Z291,Z291⟩,⟨(R u56 Z1221 56),(R Z5072 u127 127),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u39 Z1996 39),Z6036,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2859 56),Z7285,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z504,Z4553,Z504,Z504⟩,⟨Z1410,Z5229,Z1410,Z1410⟩,⟨(R u44 Z2243 44),Z6242,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3208 u128 128),Z7514,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z729,(R Z4802 u72 72),Z729,Z729⟩,⟨(R u29 Z1565 29),(R (R (R Z5402 u20 20) u84 84) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6480,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R Z4960 u12 12),Z1131,Z1131⟩,⟨(R (R Z1866 u68 68) u108 108),Z5670,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2731,(R Z6937 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z340,Z4216,Z340,Z340⟩,⟨Z1309,Z5110,Z1309,Z1309⟩,⟨(R u56 Z2046 56),Z6078,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2973 124),(R Z7402 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z539,(R (R Z4733 u12 12) u72 72),Z539,Z539⟩,⟨(R u124 Z1455 124),Z5271,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),(R Z6312 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩,⟨⟨Z787,(R Z4829 u72 72),Z787,Z787⟩,⟨(R u64 Z1625 64),Z5458,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2509 113),Z6524,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z4995 u12 12),Z1155,Z1155⟩,⟨Z1943,Z5732,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z7056,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u4 Z365 4),(R (R Z4280 u20 20) u84 84),(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1348,(R Z5156 u127 127),Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z6127,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3023 u60 60),(R Z7426 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z563,(R (R (R Z4752 u20 20) u72 72) u84 84),Z563,Z563⟩,⟨(R u93 Z1494 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6370,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3366,Z7761,Z3366,Z3366⟩⟩,⟨⟨(R Z904 u20 20),(R Z4859 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1723,(R Z5502 u127 127),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6570,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z4916 u12 12),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R Z5576 u127 127),Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z259,(R (R Z4048 u72 72) u127 127),Z259,Z259⟩,⟨Z1198,(R (R Z5041 u12 12) u127 127),Z1198,Z1198⟩,⟨Z1975,(R Z5842 u127 127),Z1975,Z1975⟩,⟨(R u56 Z2846 56),Z7119,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z482 u12 12),Z4430,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1383,(R (R Z5203 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2205,Z6200,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7462 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z692,(R (R Z4783 u72 72) u127 127),Z692,Z692⟩,⟨(R u93 Z1532 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6450,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3797,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1111,(R (R (R Z4940 u12 12) u20 20) u84 84),Z1111,Z1111⟩,⟨(R u44 Z1832 44),Z5611,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2617 113),Z6692,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4146,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z5078 u20 20) u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z2002 39),Z6046,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u49 Z2895 49),(R Z7298 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,(R Z4588 u127 127),Z508,Z508⟩,⟨Z1414,Z5237,Z1414,Z1414⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6270,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7531,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z767,(R Z4808 u72 72),Z767,Z767⟩,⟨(R u29 Z1569 29),(R (R (R Z5411 u20 20) u84 84) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6488,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R Z4968 u12 12),Z1135,Z1135⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5692 u127 127),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2747 56),(R Z6943 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4254 u20 20) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,(R Z5126 u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6086,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2984 124),(R Z7409 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z544,(R (R Z4737 u12 12) u72 72),Z544,Z544⟩,⟨(R u29 Z1474 29),Z5278,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z6332 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7663,Z3326,Z3326⟩⟩,⟨⟨Z797,(R (R Z4837 u72 72) u127 127),Z797,Z797⟩,⟨(R Z1654 u128 128),Z5464,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),(R Z3984 u72 72),(R (R u4 Z163 4) u12 12),(R (R u4 Z163 4) u12 12)⟩,⟨Z1167,(R Z5005 u12 12),Z1167,Z1167⟩,⟨Z1950,Z5738,Z1950,Z1950⟩,⟨Z2787,(R Z7071 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u4 Z372 4),(R (R Z4306 u20 20) u84 84),(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1353,(R Z5164 u127 127),Z1353,Z1353⟩,⟨Z2161,Z6146,Z2161,Z2161⟩,⟨(R u124 Z3033 124),(R Z7431 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R Z4758 u72 72),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1498 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,Z7789,Z3382,Z3382⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4867 u72 72) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5512,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6582,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R Z4923 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5587,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6662,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z267,(R (R (R Z4060 u12 12) u20 20) u84 84),Z267,Z267⟩,⟨Z1203,(R (R Z5057 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u39 Z1983 39),(R Z5868 u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2850 56),Z7163,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z488,(R Z4466 u127 127),Z488,Z488⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2232,Z6212,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7466 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,(R (R (R Z4788 u20 20) u72 72) u84 84),Z714,Z714⟩,⟨(R u93 Z1536 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z6460,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R (R (R Z4945 u12 12) u20 20) u84 84),Z1118,Z1118⟩,⟨(R u44 (R u4 Z1836 4) 44),(R Z5642 u127 127),(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u124 Z2668 124),(R Z6886 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z300,Z4182,Z300,Z300⟩,⟨Z1254,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1254,Z1254⟩,⟨(R u39 Z2034 39),Z6058,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2933 113),Z7333,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨Z1440,Z5248,Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R Z6294 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z7543,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4814 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5430 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6500,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R Z4977 u12 12),Z1142,Z1142⟩,⟨(R Z1920 u103 103),Z5712,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2752,Z6987,Z2752,Z2752⟩⟩,⟨⟨(R u4 Z354 4),(R (R Z4265 u20 20) u84 84),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1332,Z5143,Z1332,Z1332⟩,⟨(R u45 Z2084 45),Z6094,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2988 124),(R Z7415 u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z548,(R (R Z4741 u12 12) u72 72),Z548,Z548⟩,⟨(R u93 Z1486 93),Z5305,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R Z6343 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,Z7725,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5472 u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),Z6550,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3586⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u20 20),(R Z3991 u72 72),(R (R (R u4 Z167 4) u12 12) u20 20),(R (R (R u4 Z167 4) u12 12) u20 20)⟩,⟨Z1179,(R (R Z5011 u12 12) u127 127),Z1179,Z1179⟩,⟨Z1962,(R Z5752 u127 127),Z1962,Z1962⟩,⟨(R u39 Z2807 39),(R Z7076 u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,(R Z5177 u127 127),Z1357,Z1357⟩,⟨Z2182,Z6155,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R Z7442 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z618,(R Z4766 u72 72),Z618,Z618⟩,⟨(R u29 Z1503 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6412,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3399,Z7835,Z3399,Z3399⟩⟩,⟨⟨Z936,(R Z4884 u72 72),Z936,Z936⟩,⟨Z1756,Z5522,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,(R Z4904 u12 12),Z962,Z962⟩,⟨Z1763,(R Z5541 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,(R (R Z5020 u12 12) u127 127),Z1187,Z1187⟩,⟨Z1968,Z5797,Z1968,Z1968⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7087,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4381,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R Z5193 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7449 u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4771 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5357 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6426,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,(R Z4930 u12 12),Z1095,Z1095⟩,⟨(R u44 Z1823 44),Z5598,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2604 113),Z6676,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,(R Z4114 u12 12),Z281,Z281⟩,⟨(R u56 Z1211 56),Z5064,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u39 Z1990 39),Z5939,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2856 56),(R Z7198 u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z499,Z4532,Z499,Z499⟩,⟨Z1407,Z5222,Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z6228,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3205 u128 128),(R Z7486 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z5388 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6474,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z4952 u12 12),Z1125,Z1125⟩,⟨Z1850,(R Z5662 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z6932 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4202,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1293 93),Z5100,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6070,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z2967 u60 60),(R Z7398 u80 80),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4704,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u124 Z1449 124),Z5266,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2314 109),(R Z6304 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7593,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z781,(R Z4824 u72 72),Z781,Z781⟩,⟨Z1618,Z5444,Z1618,Z1618⟩,⟨(R u113 Z2506 113),Z6516,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,(R (R Z4990 u12 12) u127 127),Z1147,Z1147⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨Z2778,Z7029,Z2778,Z2778⟩⟩,⟨⟨(R u4 Z359 4),(R (R Z4276 u20 20) u84 84),(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1343,Z5151,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3018,(R Z7423 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z560,(R (R Z4749 u12 12) u72 72),Z560,Z560⟩,⟨(R u93 Z1491 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6362,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3355,Z7742,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4854 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5493 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z983 u84 84),(R Z4910 u12 12),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R Z5558 u127 127),Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,(R Z4030 u72 72),Z247,Z247⟩,⟨Z1195,(R (R Z5028 u12 12) u127 127),Z1195,Z1195⟩,⟨Z1972,Z5809,Z1972,Z1972⟩,⟨(R u56 Z2843 56),Z7113,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z478,(R Z4420 u127 127),Z478,Z478⟩,⟨Z1376,(R (R Z5198 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u44 Z2197 44),Z6192,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7456 u80 80),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z682,(R Z4775 u72 72),Z682,Z682⟩,⟨(R u93 Z1529 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z6434,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1106,(R (R (R Z4937 u12 12) u20 20) u84 84),Z1106,Z1106⟩,⟨(R u4 Z1828 4),Z5603,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z293,(R (R Z4126 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1222 u20 20),(R (R Z5073 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u39 Z1998 39),Z6038,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7294 u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z505,Z4556,Z505,Z505⟩,⟨Z1411,Z5233,Z1411,Z1411⟩,⟨(R u44 Z2244 44),Z6246,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3209,Z7523,Z3209,Z3209⟩⟩,⟨⟨Z747,(R Z4803 u72 72),Z747,Z747⟩,⟨(R u29 Z1566 29),(R (R Z5406 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6482,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1132,(R Z4961 u12 12),Z1132,Z1132⟩,⟨(R Z1867 u68 68),(R Z5671 u127 127),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2734,(R Z6938 u80 80),Z2734,Z2734⟩⟩,⟨⟨Z343,Z4234,Z343,Z343⟩,⟨Z1315,Z5113,Z1315,Z1315⟩,⟨(R u56 Z2047 56),Z6080,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2975 124),(R Z7403 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z541,(R (R Z4734 u12 12) u72 72),Z541,Z541⟩,⟨(R u124 Z1458 124),Z5272,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),(R Z6326 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,Z7637,Z3320,Z3320⟩⟩,⟨⟨Z791,(R Z4831 u72 72),Z791,Z791⟩,⟨Z1627,Z5459,Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z6528,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z3974 u12 12) u72 72),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1158,(R Z5000 u12 12),Z1158,Z1158⟩,⟨Z1946,Z5733,Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z7068 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u4 Z366 4),(R (R Z4288 u20 20) u84 84),(R u4 Z366 4),(R u4 Z366 4)⟩,⟨Z1349,Z5158,Z1349,Z1349⟩,⟨(R u44 Z2151 44),Z6130,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3024 u60 60),(R Z7428 u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z564,(R Z4753 u72 72),Z564,Z564⟩,⟨(R u93 Z1495 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z6372,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,Z7763,Z3373,Z3373⟩⟩,⟨⟨(R Z906 u20 20),(R Z4862 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1729,(R Z5508 u127 127),Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,(R Z4919 u12 12),Z988,Z988⟩,⟨(R Z1812 u103 103),Z5579,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,(R Z4050 u12 12),Z261,Z261⟩,⟨Z1199,(R Z5045 u12 12),Z1199,Z1199⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R u56 Z2847 56),Z7124,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z483 u12 12),Z4434,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,(R (R Z5206 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2209,Z6202,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7463 u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z694,(R (R (R Z4784 u20 20) u72 72) u84 84),Z694,Z694⟩,⟨(R u93 Z1533 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6454,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3799,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1112,(R (R (R Z4941 u12 12) u20 20) u84 84),Z1112,Z1112⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5620,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z4148,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5079 u20 20) u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2030,Z6050,Z2030,Z2030⟩,⟨Z2916,(R Z7302 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z509,Z4616,Z509,Z509⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5242,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6274,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u64 Z3267 64),Z7540,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z768,(R Z4811 u72 72),Z768,Z768⟩,⟨(R u93 Z1580 93),(R (R (R Z5417 u20 20) u84 84) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6494,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,(R Z4970 u12 12),Z1137,Z1137⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5700,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2748 56),(R Z6944 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4258 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z5128,Z1323,Z1323⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6088,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2985 124),(R Z7411 u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z545,(R (R Z4738 u12 12) u72 72),Z545,Z545⟩,⟨(R u29 Z1483 29),(R Z5284 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R Z6336 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7680,Z3328,Z3328⟩⟩,⟨⟨(R Z799 u12 12),(R Z4839 u72 72),(R Z799 u12 12),(R Z799 u12 12)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5466,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3581⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u20 20),(R (R (R Z3986 u20 20) u72 72) u84 84),(R (R u4 Z164 4) u20 20),(R (R u4 Z164 4) u20 20)⟩,⟨Z1170,(R Z5006 u12 12),Z1170,Z1170⟩,⟨Z1956,(R Z5742 u127 127),Z1956,Z1956⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7072 u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z377,(R (R Z4308 u20 20) u84 84),Z377,Z377⟩,⟨Z1354,Z5172,Z1354,Z1354⟩,⟨Z2171,Z6150,Z2171,Z2171⟩,⟨(R u124 Z3034 124),(R Z7432 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4759 u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3392,Z7792,Z3392,Z3392⟩⟩,⟨⟨(R Z932 u84 84),(R Z4871 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5514,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z4925 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z5588,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6664,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z268,(R Z4062 u12 12),Z268,Z268⟩,⟨Z1204,Z5058,Z1204,Z1204⟩,⟨(R u39 Z1984 39),Z5879,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7165,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z489,Z4516,Z489,Z489⟩,⟨Z1400,Z5216,Z1400,Z1400⟩,⟨Z2233,Z6214,Z2233,Z2233⟩,⟨Z3158,(R Z7477 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z715,(R (R (R Z4789 u20 20) u72 72) u84 84),Z715,Z715⟩,⟨Z1552,(R (R (R Z5381 u20 20) u84 84) u127 127),Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z6462,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,(R (R (R Z4946 u12 12) u20 20) u84 84),Z1119,Z1119⟩,⟨(R u4 Z1837 4),(R Z5646 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6896,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z308,(R Z4186 u127 127),Z308,Z308⟩,⟨(R u29 Z1255 29),Z5091,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6062,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u113 Z2934 113),Z7338,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4668,Z524,Z524⟩,⟨Z1442,Z5256,Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R Z6296 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3274 64),Z7544,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4815 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z5432,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z6502,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1143,(R (R Z4978 u12 12) u127 127),Z1143,Z1143⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2754,Z7004,Z2754,Z2754⟩⟩,⟨⟨Z355,(R (R Z4266 u20 20) u84 84),Z355,Z355⟩,⟨Z1335,Z5146,Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z6102,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2991,(R Z7417 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z551,(R (R Z4742 u12 12) u72 72),Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z5306 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z6344 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7735,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4848 u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3589⟩⟩,⟨⟨⟨Z194,(R Z3992 u72 72),Z194,Z194⟩,⟨Z1180,(R Z5014 u12 12),Z1180,Z1180⟩,⟨Z1963,Z5754,Z1963,Z1963⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7077 u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z429,Z4334,Z429,Z429⟩,⟨Z1359,(R Z5182 u127 127),Z1359,Z1359⟩,⟨(R Z2183 u108 108),Z6156,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7444 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4767 u72 72) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6414,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3405,Z7843,Z3405,Z3405⟩⟩,⟨⟨Z954,(R (R Z4888 u72 72) u127 127),Z954,Z954⟩,⟨Z1759,Z5530,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3677,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z979,(R (R (R Z4905 u12 12) u20 20) u84 84),Z979,Z979⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6612,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,(R Z5022 u12 12),Z1192,Z1192⟩,⟨Z1969,(R Z5801 u127 127),Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z7095,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5194 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z6182,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7451 u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4772 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1096,(R Z4931 u12 12),Z1096,Z1096⟩,⟨(R u4 Z1825 4),Z5599,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u113 Z2605 113),Z6678,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,(R (R Z4120 u12 12) u127 127),Z282,Z282⟩,⟨Z1215,Z5067,Z1215,Z1215⟩,⟨(R u39 Z1994 39),Z6030,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7200 u80 80),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z500,(R Z4550 u127 127),Z500,Z500⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨(R Z2240 u108 108),(R Z6234 u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3206 u128 128),Z7493,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z722,(R (R (R Z4797 u20 20) u72 72) u84 84),Z722,Z722⟩,⟨(R u29 Z1557 29),(R (R (R Z5389 u20 20) u84 84) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2453 44),Z6476,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z4953 u12 12),Z1127,Z1127⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z6934 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4210,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1304,(R Z5101 u127 127),Z1304,Z1304⟩,⟨(R u56 Z2044 56),Z6071,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2968 u60 60),(R Z7399 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4708 u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1451,(R Z5267 u127 127),Z1451,Z1451⟩,⟨(R u109 Z2315 109),(R Z6308 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩,⟨⟨Z785,(R (R Z4825 u72 72) u127 127),Z785,Z785⟩,⟨Z1623,Z5452,Z1623,Z1623⟩,⟨(R u113 Z2507 113),Z6518,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R Z4992 u12 12),Z1148,Z1148⟩,⟨Z1939,Z5723,Z1939,Z1939⟩,⟨Z2780,(R Z7038 u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u4 Z360 4),(R (R Z4277 u20 20) u84 84),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1344,Z5152,Z1344,Z1344⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨(R Z3020 u60 60),(R Z7424 u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z561,(R (R (R Z4750 u12 12) u72 72) u127 127),Z561,Z561⟩,⟨(R u93 Z1492 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6366,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3357,Z7759,Z3357,Z3357⟩⟩,⟨⟨Z883,(R Z4857 u72 72),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5498 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6562,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u84 84),(R Z4911 u12 12),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z5567,Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6622,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z255,(R Z4032 u72 72),Z255,Z255⟩,⟨Z1196,(R Z5037 u12 12),Z1196,Z1196⟩,⟨Z1973,(R Z5810 u127 127),Z1973,Z1973⟩,⟨(R u56 Z2844 56),Z7114,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z480 u12 12),Z4422,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1377,(R (R Z5199 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u44 Z2198 44),Z6194,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7457 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z686,(R Z4779 u72 72),Z686,Z686⟩,⟨(R u93 Z1530 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6436,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1107,(R (R (R Z4938 u12 12) u20 20) u84 84),Z1107,Z1107⟩,⟨Z1830,Z5606,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z6683,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1229,(R (R Z5074 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u39 Z1999 39),(R Z6042 u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 Z2863 56),(R Z7295 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z506,Z4568,Z506,Z506⟩,⟨Z1412,(R Z5234 u127 127),Z1412,Z1412⟩,⟨(R u44 Z2247 44),Z6258,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u64 Z3216 64),Z7526,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z748,(R Z4804 u72 72),Z748,Z748⟩,⟨(R u29 Z1567 29),(R (R (R Z5407 u20 20) u84 84) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6484,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3857,Z88,Z88⟩,⟨Z1133,(R Z4964 u12 12),Z1133,Z1133⟩,⟨(R (R Z1868 u68 68) u108 108),Z5678,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2736 56),(R Z6941 u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4250 u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1318,(R Z5114 u127 127),Z1318,Z1318⟩,⟨(R u56 Z2050 56),Z6082,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2976 124),(R Z7406 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z542,(R (R (R (R Z4735 u12 12) u20 20) u72 72) u84 84),Z542,Z542⟩,⟨(R Z1460 u84 84),Z5275,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2319 109),(R Z6328 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,Z7646,Z3321,Z3321⟩⟩,⟨⟨Z792,(R Z4833 u72 72),Z792,Z792⟩,⟨Z1637,Z5462,Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z6534,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3978 u72 72),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1160,(R (R Z5001 u12 12) u127 127),Z1160,Z1160⟩,⟨Z1947,Z5736,Z1947,Z1947⟩,⟨(R Z2784 u120 120),(R Z7069 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u4 Z370 4),(R (R Z4292 u20 20) u84 84),(R u4 Z370 4),(R u4 Z370 4)⟩,⟨Z1350,Z5159,Z1350,Z1350⟩,⟨(R u44 Z2152 44),Z6134,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3028 124),(R Z7429 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z594,(R Z4754 u72 72),Z594,Z594⟩,⟨(R u93 Z1496 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6378,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨(R Z907 u20 20),(R Z4863 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1730,Z5509,Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6578,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z4920 u12 12) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),(R Z5580 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z6658,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,(R Z4054 u12 12),Z262,Z262⟩,⟨Z1200,(R (R Z5046 u12 12) u127 127),Z1200,Z1200⟩,⟨(R u39 Z1978 39),(R Z5852 u127 127),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7133,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z485 u12 12),Z4442,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,(R (R (R Z5207 u20 20) u84 84) u127 127),Z1394,Z1394⟩,⟨Z2215,Z6204,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7464 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z695,(R (R (R Z4785 u20 20) u72 72) u84 84),Z695,Z695⟩,⟨(R u93 Z1534 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6456,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3800,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R (R Z4942 u12 12) u20 20) u84 84),Z1114,Z1114⟩,⟨(R u4 Z1834 4),(R Z5624 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6704,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z4156,Z298,Z298⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5083 u20 20) u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u39 Z2032 39),Z6054,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2921 113),(R Z7305 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,(R Z4618 u127 127),Z510,Z510⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5245,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6278,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u64 Z3268 64),Z7541,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4812 u72 72) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6496,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3873,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1139,(R Z4972 u12 12),Z1139,Z1139⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5707 u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2749 56),Z6951,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4260 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z5138,Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6090,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2986 124),(R Z7413 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z546,(R (R Z4739 u12 12) u72 72),Z546,Z546⟩,⟨(R u93 Z1484 93),(R Z5297 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6341 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩,⟨⟨(R Z802 u12 12),(R Z4840 u72 72),(R Z802 u12 12),(R Z802 u12 12)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5467,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),Z6546,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3582⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u20 20),(R (R (R Z3988 u20 20) u72 72) u84 84),(R (R (R u4 Z165 4) u12 12) u20 20),(R (R (R u4 Z165 4) u12 12) u20 20)⟩,⟨Z1172,(R Z5007 u12 12),Z1172,Z1172⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u56 Z2796 56),(R Z7073 u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z406,(R (R (R Z4310 u20 20) u84 84) u127 127),Z406,Z406⟩,⟨Z1355,Z5173,Z1355,Z1355⟩,⟨Z2172,Z6153,Z2172,Z2172⟩,⟨(R u124 Z3035 124),(R Z7435 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z4761 u72 72),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1500,(R (R (R Z5339 u20 20) u84 84) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2358 109),Z6404,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3393,Z7806,Z3393,Z3393⟩⟩,⟨⟨(R Z933 u84 84),(R Z4874 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,Z5519,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6586,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R Z4926 u12 12),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5593,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z269,(R Z4070 u12 12),Z269,Z269⟩,⟨(R u56 Z1205 56),Z5059,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1986 39),Z5899,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2852 56),(R Z7173 u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z496,Z4518,Z496,Z496⟩,⟨Z1403,Z5217,Z1403,Z1403⟩,⟨Z2235,Z6216,Z2235,Z2235⟩,⟨(R u64 Z3169 64),(R Z7480 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R (R Z4790 u20 20) u72 72) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,(R (R Z5383 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6464,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R (R (R Z4947 u12 12) u20 20) u84 84),Z1121,Z1121⟩,⟨(R u44 (R u4 Z1838 4) 44),(R Z5652 u127 127),(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨Z2681,Z6897,Z2681,Z2681⟩⟩,⟨⟨(R u39 Z309 39),(R Z4188 u127 127),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1281 93),Z5092,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2037 39),Z6064,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2942,Z7357,Z2942,Z2942⟩⟩,⟨⟨Z525,(R Z4672 u127 127),Z525,Z525⟩,⟨(R u124 Z1443 124),Z5258,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2310 45),(R Z6298 u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7559,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z776,(R Z4816 u72 72),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5438,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6504,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1144,(R Z4981 u12 12),Z1144,Z1144⟩,⟨Z1928,(R Z5716 u127 127),Z1928,Z1928⟩,⟨Z2768,Z7011,Z2768,Z2768⟩⟩,⟨⟨Z356,(R (R Z4270 u20 20) u84 84),Z356,Z356⟩,⟨Z1336,(R Z5147 u127 127),Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z6106,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,(R Z7418 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z555,(R (R Z4744 u12 12) u72 72),Z555,Z555⟩,⟨(R u93 Z1488 93),(R Z5312 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3351,Z7736,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4849 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3994 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,(R Z5015 u12 12),Z1181,Z1181⟩,⟨Z1965,Z5781,Z1965,Z1965⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7078 u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R Z2184 u108 108),Z6162,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7445 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R (R Z5351 u20 20) u84 84) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6416,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3408,Z7844,Z3408,Z3408⟩⟩,⟨⟨(R Z957 u20 20),(R Z4896 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z5536,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z4906 u12 12),Z980,Z980⟩,⟨(R u39 Z1770 39),(R Z5550 u127 127),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2558 113),Z6614,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4016 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,(R Z5023 u12 12),Z1193,Z1193⟩,⟨Z1970,Z5802,Z1970,Z1970⟩,⟨(R u56 Z2841 56),Z7099,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z459,Z4383,Z459,Z459⟩,⟨Z1370,(R (R Z5196 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2189,Z6184,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7453 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4773 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R Z4935 u12 12),Z1101,Z1101⟩,⟨(R u44 Z1826 44),Z5601,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2612 113),Z6680,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z4122,Z290,Z290⟩,⟨(R u56 Z1217 56),Z5068,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u39 Z1995 39),Z6034,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7207,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z501,(R Z4552 u127 127),Z501,Z501⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨Z2241,Z6238,Z2241,Z2241⟩,⟨(R Z3207 u128 128),Z7504,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z724,(R (R (R (R Z4798 u20 20) u72 72) u84 84) u127 127),Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z5401 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z6478,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,(R Z4959 u12 12),Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z5667,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6935 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z321,Z4212,Z321,Z321⟩,⟨Z1307,Z5109,Z1307,Z1307⟩,⟨Z2045,Z6072,Z2045,Z2045⟩,⟨(R Z2970 u60 60),(R Z7401 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4732 u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u124 Z1452 124),Z5268,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),(R Z6310 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,Z7608,Z3318,Z3318⟩⟩,⟨⟨Z786,(R Z4827 u72 72),Z786,Z786⟩,⟨(R u64 Z1624 64),(R Z5453 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2508 113),Z6520,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R Z4993 u12 12),Z1154,Z1154⟩,⟨Z1940,(R Z5724 u127 127),Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z7053 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u4 Z364 4),(R (R Z4278 u20 20) u84 84),(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1347,Z5155,Z1347,Z1347⟩,⟨(R u44 Z2138 44),Z6126,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3022 u60 60),(R Z7425 u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z562,(R Z4751 u72 72),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7760,Z3359,Z3359⟩⟩,⟨⟨Z901,(R (R Z4858 u72 72) u127 127),Z901,Z901⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6564,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R Z4912 u12 12),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1801,(R Z5571 u127 127),Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z6624,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z256,(R (R Z4046 u72 72) u127 127),Z256,Z256⟩,⟨Z1197,(R Z5040 u12 12),Z1197,Z1197⟩,⟨Z1974,(R Z5816 u127 127),Z1974,Z1974⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7116,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z481 u12 12),Z4426,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1380,(R (R Z5202 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u44 Z2199 44),Z6196,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7459 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z688,(R Z4782 u72 72),Z688,Z688⟩,⟨(R u93 Z1531 93),(R (R (R Z5372 u20 20) u84 84) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6440,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3794,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,(R (R (R Z4939 u12 12) u20 20) u84 84),Z1108,Z1108⟩,⟨(R u4 Z1831 4),(R Z5607 u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4134,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5077 u20 20) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 Z2001 39),(R Z6044 u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2893,(R Z7296 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z507,Z4584,Z507,Z507⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u44 Z2253 44),Z6262,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3237,Z7527,Z3237,Z3237⟩⟩,⟨⟨Z750,(R Z4806 u72 72),Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R Z5410 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6486,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R Z4965 u12 12) u127 127),Z1134,Z1134⟩,⟨(R (R Z1869 u68 68) u108 108),Z5691,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2744,(R Z6942 u80 80),Z2744,Z2744⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4252 u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z5121,Z1321,Z1321⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨(R u124 Z2983 124),(R Z7408 u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z543,(R (R Z4736 u12 12) u72 72),Z543,Z543⟩,⟨(R u29 Z1470 29),(R Z5276 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z6330 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3324,Z7654,Z3324,Z3324⟩⟩,⟨⟨Z793,(R Z4836 u72 72),Z793,Z793⟩,⟨(R Z1653 u80 80),(R Z5463 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u12 12) u20 20),(R Z3980 u72 72),(R (R (R u4 Z162 4) u12 12) u20 20),(R (R (R u4 Z162 4) u12 12) u20 20)⟩,⟨Z1165,(R Z5003 u12 12),Z1165,Z1165⟩,⟨Z1948,(R Z5737 u127 127),Z1948,Z1948⟩,⟨(R Z2786 u120 120),(R Z7070 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u4 Z371 4),(R (R Z4294 u20 20) u84 84),(R u4 Z371 4),(R u4 Z371 4)⟩,⟨Z1351,Z5160,Z1351,Z1351⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨(R u124 Z3029 124),(R Z7430 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4757 u72 72),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6382,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3376,Z7774,Z3376,Z3376⟩⟩,⟨⟨Z926,(R Z4866 u72 72),Z926,Z926⟩,⟨Z1734,Z5510,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6580,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4921 u12 12) u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z5586 u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6660,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,(R (R (R Z4058 u12 12) u20 20) u84 84),Z263,Z263⟩,⟨Z1201,(R (R Z5056 u12 12) u127 127),Z1201,Z1201⟩,⟨(R u39 Z1982 39),(R Z5862 u127 127),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7148,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z486,Z4446,Z486,Z486⟩,⟨Z1395,Z5212,Z1395,Z1395⟩,⟨Z2230,Z6210,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7465 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R (R (R Z4787 u20 20) u72 72) u84 84),Z696,Z696⟩,⟨(R u93 Z1535 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6458,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1116,(R (R (R Z4943 u12 12) u20 20) u84 84),Z1116,Z1116⟩,⟨(R u44 Z1835 44),(R Z5637 u127 127),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2662 124),Z6884,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4170,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5086 u20 20) u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6056,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2928 113),Z7312,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,(R Z4620 u127 127),Z511,Z511⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5246 u127 127),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6286,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7542,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4813 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z5426,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6498,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z4973 u12 12),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z5710,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2750 56),Z6954,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4262 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨(R (R Z2082 u72 72) u120 120),Z6092,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2987 124),(R Z7414 u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z547,(R (R Z4740 u12 12) u72 72),Z547,Z547⟩,⟨(R u93 Z1485 93),(R Z5302 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z6342 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3335,Z7693,Z3335,Z3335⟩⟩,⟨⟨(R Z803 u12 12),(R Z4844 u72 72),(R Z803 u12 12),(R Z803 u12 12)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5471,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u20 20),(R Z3990 u72 72),(R (R (R u4 Z166 4) u12 12) u20 20),(R (R (R u4 Z166 4) u12 12) u20 20)⟩,⟨Z1177,(R Z5010 u12 12),Z1177,Z1177⟩,⟨Z1961,(R Z5746 u127 127),Z1961,Z1961⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7074 u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4312 u20 20) u84 84) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z5176,Z1356,Z1356⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R Z3051 u127 127),(R Z7440 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z4763 u72 72),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1501 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6410,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,Z7810,Z3395,Z3395⟩⟩,⟨⟨Z934,(R (R Z4875 u72 72) u127 127),Z934,Z934⟩,⟨Z1751,(R Z5520 u127 127),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R Z4927 u12 12),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1820 44),Z5596,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z6668,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z270,(R Z4086 u12 12),Z270,Z270⟩,⟨Z1209,Z5062,Z1209,Z1209⟩,⟨(R u39 Z1987 39),Z5907,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2853 56),(R Z7190 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z497,Z4526,Z497,Z497⟩,⟨Z1405,Z5220,Z1405,Z1405⟩,⟨(R Z2236 u108 108),Z6218,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3183,(R Z7481 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4792 u20 20) u72 72) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5384 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6470,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3843,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1122,(R (R (R Z4950 u12 12) u20 20) u84 84),Z1122,Z1122⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨(R u49 Z2682 49),(R Z6902 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4190 u20 20) u84 84),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6066,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2946,Z7371,Z2946,Z2946⟩⟩,⟨⟨Z528,(R Z4690 u127 127),Z528,Z528⟩,⟨Z1445,Z5262,Z1445,Z1445⟩,⟨(R u45 Z2312 45),(R Z6300 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7570,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z779,(R Z4817 u72 72),Z779,Z779⟩,⟨(R Z1604 u127 127),Z5441,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2498 49),Z6512,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,(R Z4982 u12 12),Z1145,Z1145⟩,⟨Z1930,Z5718,Z1930,Z1930⟩,⟨Z2769,Z7027,Z2769,Z2769⟩⟩,⟨⟨Z357,(R (R Z4272 u20 20) u84 84),Z357,Z357⟩,⟨Z1341,Z5148,Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R Z6110 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R Z7419 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z557,(R (R Z4745 u12 12) u72 72),Z557,Z557⟩,⟨(R u93 Z1489 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6354,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z7737,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4850 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5480 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6556,Z2522,Z2522⟩,Z3593⟩⟩,⟨⟨⟨Z218,(R Z3998 u72 72),Z218,Z218⟩,⟨Z1182,(R Z5016 u12 12),Z1182,Z1182⟩,⟨Z1966,(R Z5782 u127 127),Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7079 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4366 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5186 u127 127),Z1362,Z1362⟩,⟨(R Z2185 u108 108),Z6172,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),(R Z7447 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4769 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6418,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3410,Z7846,Z3410,Z3410⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4897 u72 72) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1761,Z5537,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28779 ok28779)
