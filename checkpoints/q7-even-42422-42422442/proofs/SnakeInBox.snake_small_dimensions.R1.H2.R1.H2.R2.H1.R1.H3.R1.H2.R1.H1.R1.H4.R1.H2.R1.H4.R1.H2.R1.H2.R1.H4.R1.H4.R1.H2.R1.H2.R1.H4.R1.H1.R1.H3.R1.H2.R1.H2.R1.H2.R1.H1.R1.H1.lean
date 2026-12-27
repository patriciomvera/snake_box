import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s37983 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 140748494864420) (lf 57349)) (node (lf 1044936279962468516) (lf 11543412780) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736542807803314182) (lf 9371909869724328706120) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015))) (node (node (lf 598025) (lf 3187075) (lf 118760544010310) (lf 598025)) (node (lf 7583834157) (lf 138552827412566) (lf 7583834157) (lf 7583834157)) (node (lf 1062962225558880396) (lf 137998105182220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 1107960283043332104) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12080816274) (lf 1135014319085289502) (lf 12080816274) (lf 12080816274)) (node (lf 135801968418967) (lf 7527172394363048755240) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687688) (lf 1130534358420930582) (lf 123159866687688) (lf 123159866687688)) (node (lf 134706416615604) (lf 1153056753933271052) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 88255274414894044026257412) (lf 1144019866924638272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 138003206406212) (lf 15101321433) (lf 15101321433)) (node (lf 141304358904033) (lf 1062968269248233492) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1597587) (lf 3539273) (lf 118758396526630) (lf 1597587)) (node (lf 7315234853) (lf 139649654702126) (lf 7315234853) (lf 7315234853)) (node (lf 44535120453641) (lf 698136016694919176) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1152999579059339272) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 107213658325027) (lf 129756868477008) (lf 13624270987)) (node (lf 1482805) (lf 6420241643651337650206) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 738675560569667598) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718439) (lf 639588118269378572) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655849) (lf 9372080988917983051816) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 8781388847497343172622) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952419553314) (lf 139646433132611) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8523341879) (lf 9372080992216517935150) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1062958374113345606) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 828744800177422358) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 1044936275599687736) (lf 13221568645)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 119310502109321) (lf 137997836746760) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 9002749773083725561864) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 12885450816) (lf 1108015265201700972) (lf 96217938911371)) (node (lf 134702859493557) (lf 1134993975838146590) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 1130537656418992142) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 7305649320498383061004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253979) (lf 819750800632234030) (lf 253979) (lf 253979)) (node (lf 105565532897448) (lf 7527091331768779194412) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389402717) (lf 137999850012710) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1044913185855504398) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 9372080995515052818484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 135250333057104) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 9076861016248450646038) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 891820483728162884) (lf 4764917767)) (node (lf 1071961176664260774) (lf 131954818023496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 698136016963354636) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823949) (lf 882780299124572168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663565) (lf 16912449603) (lf 663565) (lf 663565)) (node (lf 65424767508503) (lf 8855220874082240544808) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 1130537656821645332) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 972885281047347212) (lf 16577880243) (lf 16577880243))) (node (node (lf 15101075615) (lf 1135006073083625524) (lf 15101075615) (lf 15101075615)) (node (lf 1564851) (lf 9372026947921477763116) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 138001057972280) (lf 1843423) (lf 1843423)) (node (lf 9445872513899808129212) (lf 828743700665794580) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727112224777) (lf 100066832859176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 9298167919530025418806) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167)) (node (lf 3211569) (lf 1153022670682914852) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1108004266595762212) (lf 1138821)) (node (lf 1044936279962452104) (lf 138550008840236) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15503794375) (lf 1144026463994544204) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 630578719991365640) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3416479) (lf 1098987168514834502) (lf 110512261111941)) (node (lf 925737) (lf 139653010145376) (lf 925737) (lf 925737)) (node (lf 16040681671) (lf 1130531059214909452) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735787) (lf 1071975467697684488) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9298059825442386935848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163400) (lf 140754333909014) (lf 15034163400) (lf 15034163400)) (node (lf 8523800691) (lf 972858892902105102) (lf 8523800691) (lf 8523800691))) (node (node (lf 99517145063557) (lf 1080973874818842696) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980123837) (lf 9371810776238875213870) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1130533261996294212) (lf 17248821469) (lf 17248821469)) (node (lf 141304224686273) (lf 8707908119275567382548) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 140751985229862) (lf 1409359877)) (node (lf 130303739125925) (lf 112162266251316) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 1130485978969063432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110232232) (lf 1153002877594271752) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5167489035) (lf 11275624488) (lf 17181638736) (lf 5167489035)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 882790748645785614) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 6789068428839538032652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963870386419851410) (lf 900814488306475052) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 1130534359360454692) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 6789149494732342476814) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 100617059377319) (lf 1135024766928781398) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 864790090139303988) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1130538759688732742) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 882787995705966614) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 1044953873154637880) (lf 11074183301)) (node (lf 25841409253391) (lf 109964048269376) (lf 25841409253391) (lf 25841409253391)) (node (lf 972888033719779464) (lf 1130531058946473992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 747672310303211528) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 13691805772) (lf 140753998905462) (lf 10671480967)) (node (lf 103915996881045) (lf 7084324435803647606824) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308434414017740820) (lf 1130493676355878932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153054011731837160) (lf 8781388846397831544844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269899) (lf 918841538044854318) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 7896071249239915102252) (lf 499739) (lf 499739)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 1071975468100337678) (lf 2056435) (lf 2056435))) (node (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 7527172402059630149686) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 127557845606504) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 6789149506826970382372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3211631) (lf 118760409792580) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 117661435084876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 1130485979237498892) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 9002893888271801679880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 7379508369780556333096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 738675561106538518) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566579) (lf 118756651696140) (lf 8389566579) (lf 8389566579))) (node (node (lf 15033958558) (lf 918834384642424867) (lf 15033958558) (lf 15033958558)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130533261190987832) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 1153022669609173012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57728185999369) (lf 11274977320) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 9371846814931498893376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 8560172045895129923620) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7231952430489609371686) (lf 1138823)) (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 9372081008709192351820) (lf 15503909063) (lf 15503909063)) (node (lf 7047028777) (lf 9002641686692668473352) (lf 7047028777) (lf 7047028777))) (node (node (lf 900812293645844612) (lf 3539325) (lf 1098997069622706246) (lf 900812293645844612)) (node (lf 3691421747) (lf 6420223629252828135454) (lf 3691421747) (lf 3691421747)) (node (lf 16040648847) (lf 1130534357749841932) (lf 16040648847) (lf 16040648847)) (node (lf 16175194343) (lf 8707908112678497615880) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 918826688060915747) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9298077839840896450600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130504672546062372) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 6125057700878335901710) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641602578041397330052) (lf 112163272949836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1135012671898681516) (lf 9298077843139431333934) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 876645) (lf 1130538759554515012) (lf 876645) (lf 876645)) (node (lf 1157564759124345024) (lf 1153051256911921172) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 972885284000137272) (lf 2483134469)) (node (lf 130304812884109) (lf 131953475846196) (lf 130304812884109) (lf 130304812884109)) (node (lf 12101532530700077006856) (lf 1130494775062216712) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040960235) (lf 972859992011096072) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 11678277678) (lf 140753326932048) (lf 94567463469188)) (node (lf 101716973740197) (lf 810734799982854174) (lf 101716973740197) (lf 101716973740197)) (node (lf 7584096337) (lf 85221681266702) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 1153002877862707212) (lf 7584211053) (lf 7584211053))) (node (node (lf 1543675913) (lf 1008900885470511148) (lf 1543675913) (lf 1543675913)) (node (lf 466985) (lf 9297942734051098345516) (lf 466985) (lf 466985)) (node (lf 2056403) (lf 140754334023716) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 828740402130911246) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127005875314855) (lf 1144037461594194016) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 8265042163909842763828) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 16846094416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277079) (lf 118757322784790) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3473761) (lf 9076843020541638803512) (lf 1105927)) (node (lf 96218744414351) (lf 123158187999296) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 110016824868412175078228012) (lf 1153012773199069192) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1006739465) (lf 14362001475) (lf 1153055660595642472) (lf 1006739465)) (node (lf 9002857885867424759972) (lf 8855211866882985787432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 882790749048438804) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663541480) (lf 7231952416195958210572) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10551960982613777399830) (lf 1080959579020197934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1007679) (lf 7527172396562072010796) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 9076861011850404134926) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 31338833174537) (lf 10603888670) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 7896125297933001785398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 138005085618292) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8560036937906308562980) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 140750642348100) (lf 13355835527)) (node (lf 7583686701) (lf 139651667968076) (lf 7583686701) (lf 7583686701)) (node (lf 130305886871749) (lf 1130494775330652172) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 8560181037701221892104) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 7084369471799921393704) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 1044953870201847820) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 819750795330633774) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 1130538758749208632) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 972886381095862292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101716168335497) (lf 138549740404776) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907571875973) (lf 9371909865326282195008) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631)) (node (lf 3359035) (lf 8560181053094384680996) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 882796791798988838) (lf 1204363)) (node (lf 8633859947400709554314) (lf 117659421818926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 9372026976508780085344) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 6789041405042750504968) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 3441023) (lf 1153051260267364422) (lf 9597722763)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 130855441318030) (lf 1130538755796418572) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 1153056753664835592) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171532435) (lf 1135014319756378152) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 8855401018067335692328) (lf 3825655861) (lf 3825655861)) (node (lf 614427) (lf 1130512369127571492) (lf 614427) (lf 614427)) (node (lf 140204310421719) (lf 738668409583337486) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 1144026468625399884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 8855401021365870575662) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 138001997496390) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 738672807629848598) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 972886383511781432) (lf 4630814725)) (node (lf 1062952877763674252) (lf 109963377180726) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 1130511267736879112) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 7305649318299359805448) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 12080144436) (lf 1062977069904658536) (lf 918828891447050372)) (node (lf 134702322573477) (lf 918821191039942686) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130531059349127182) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 1153003977374351372) (lf 7584194665) (lf 7584194665))) (node (node (lf 153933104447496) (lf 1135014320024813612) (lf 153933104447496) (lf 153933104447496)) (node (lf 106115288703145) (lf 810742496564248620) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7852597305) (lf 972885281181564942) (lf 7852597305) (lf 7852597305))) (node (node (lf 8486322024707362447522) (lf 1144046257687216240) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 9298077846437966217268) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 138004547862608) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 1108004265656238102) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 9076870042139403075640) (lf 4764803079)) (node (lf 131404458746023) (lf 112163608428616) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980235) (lf 1130538755527983112) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 972878683709046792) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435940873) (lf 16107462768) (lf 9076897092324469669996) (lf 5435940873)) (node (lf 9002857885867424645268) (lf 7379481348182792060968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 138003206012948) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896691) (lf 8560117989505461846028) (lf 16577896691) (lf 16577896691))) (node (node (lf 12819095703) (lf 819754099167117364) (lf 12819095703) (lf 12819095703)) (node (lf 1548467) (lf 8855355984270085161004) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 882806692436803640) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 1153003977911222292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2751766537) (lf 138549069316126) (lf 2751766537) (lf 2751766537)) (node (lf 680003) (lf 1135007169977679926) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 1062977065811017832) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 828752496758816804) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3408249) (lf 140751985475652) (lf 1122313)) (node (lf 925743) (lf 16912449620) (lf 925743) (lf 925743)) (node (lf 130305886822541) (lf 1130511268005314572) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 1044909887320621064) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5704687637) (lf 1008895937332641822) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669479) (lf 7379562412976084877352) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 138003206029334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 140751985016844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351717) (lf 105558753960000) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 9371765740242601426990) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818524) (lf 1130512371275055172) (lf 193520556818524) (lf 193520556818524)) (node (lf 9408965512754617893054) (lf 1062930883168305172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521160357) (lf 100067101294636) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026930679425286276) (lf 9371864833728054919240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 140753864188020) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 1062939679261327396) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3522881) (lf 1044953871812460580) (lf 286727)) (node (lf 1044928033423917192) (lf 117659287601196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 98531217821732469624815622) (lf 9371954905720602493000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959))) (node (node (lf 4899282953) (lf 3219847) (lf 1044943972181082182) (lf 4899282953)) (node (lf 925741) (lf 139652339056726) (lf 925741) (lf 925741)) (node (lf 1062970472097464460) (lf 118757658820620) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291503) (lf 140746615816200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 98966046916740) (lf 774711505823563816) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015642742935) (lf 900812290088566824) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163414) (lf 1130537656955863062) (lf 15034163414) (lf 15034163414)) (node (lf 1135041812513980596) (lf 6051198666989325418510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99517413531813) (lf 918844286085726280) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 8265006131814288850990) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 1044942876092203076) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 1098997066267262996) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 1044926379995037734) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 100067638165556) (lf 7315234829) (lf 7315234829)) (node (lf 57729259986953) (lf 698139315229851656) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 6789068426640514777096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 10940039198) (lf 130856380121168) (lf 13624500363)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448841) (lf 747682759824424974) (lf 5436448841) (lf 5436448841)) (node (lf 140203773452463) (lf 972855594232954892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 810742495423397932) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 6641611587432091074604) (lf 3825655849) (lf 3825655849)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 9002749776382260445198) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88859811084653856798556166) (lf 1080981565829988419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228243487) (lf 7084369478396991160372) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1130533262130511942) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 972878684648570902) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 1098979471933440056) (lf 10000375941)) (node (lf 3154436111) (lf 131953610063926) (lf 3154436111) (lf 3154436111)) (node (lf 128106595131529) (lf 118757658787848) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 1153011673687425032) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671480971) (lf 13422362691) (lf 140753327816812) (lf 10671480971)) (node (lf 101716973625493) (lf 8855446048566051340318) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879364) (lf 1130538755930636302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363565) (lf 738667310071709708) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 221195) (lf 864786796906020910) (lf 221195) (lf 221195)) (node (lf 105565532881064) (lf 8264961094718503436332) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820749) (lf 118758397141030) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 1107963581578215438) (lf 1040507) (lf 1040507))) (node (node (lf 2751782949) (lf 92369580261406) (lf 2751782949) (lf 2751782949)) (node (lf 12953575609) (lf 7379562420672666271798) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 138005219033168) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1153051257046138902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 972886384317087812) (lf 4765048839)) (node (lf 1071952929991475342) (lf 138551887888456) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928820162629) (lf 698139315498287116) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 972885280778911752) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663561) (lf 16913031292) (lf 663561) (lf 663561)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 1130538756333289492) (lf 135804653084887) (lf 135804653084887)) (node (lf 16309182643) (lf 1153029266142167052) (lf 16309182643) (lf 16309182643))) (node (node (lf 1573022) (lf 1144013272338382900) (lf 1573022) (lf 1573022)) (node (lf 1564843) (lf 9372080991117006307372) (lf 1564843) (lf 1564843)) (node (lf 17114603743) (lf 138003206307896) (lf 17114603743) (lf 17114603743)) (node (lf 9335178535360133824700) (lf 972878684514353172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825541129) (lf 105564391079976) (lf 3825541129) (lf 3825541129)) (node (lf 1613893) (lf 9372026953419035902006) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079)) (node (lf 3244337) (lf 7305793448880598712356) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 140751985213476) (lf 1204357)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 9298167931624653324364) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 972854494452875272) (lf 7584161865) (lf 7584161865))) (node (node (lf 92368171745412) (lf 3441021) (lf 140750776565830) (lf 92368171745412)) (node (lf 925761) (lf 138554572243056) (lf 925761) (lf 925761)) (node (lf 13624729743) (lf 1062934733606715404) (lf 13624729743) (lf 13624729743)) (node (lf 16175194347) (lf 1098997065461956616) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691175955) (lf 900812289282998307) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 9371846801737359360040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 8523800679) (lf 6051207674188580175886) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229469349) (lf 1144024267454660680) (lf 125906229469349) (lf 125906229469349)) (node (lf 12685058221) (lf 7527172397661583638574) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 1071964473856475204) (lf 17248821465) (lf 17248821465)) (node (lf 141304224555201) (lf 9003056024455457079316) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 1153049059096592422) (lf 2483101701)) (node (lf 130303739125901) (lf 12080283700) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 738675560167014408) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 6124994647185017716744) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5167751181) (lf 11544059948) (lf 140753058463824) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 6715398556030482104350) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192777) (lf 1130511268139532302) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 918828892922937388) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825639465) (lf 783720898799976492) (lf 3825639465) (lf 3825639465)) (node (lf 2056415) (lf 1130537657895387172) (lf 2056415) (lf 2056415)) (node (lf 1144050111280234678) (lf 972868788506902542) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 96218610196615) (lf 1080987066810892384) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 9298023803242437673012) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 140750776918086) (lf 1925283) (lf 1925283)) (node (lf 3490059) (lf 1153029266813255702) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 1098997068683182136) (lf 13221666949)) (node (lf 61026049810471) (lf 112163071557696) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 1062934733338279944) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 972868788104249352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 1335380) (lf 9076861061328427384936) (lf 11745222791)) (node (lf 134702859460757) (lf 7379472340983537303592) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974726246480931749908) (lf 747682760227078164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153054011731837160) (lf 9076536751577721241612) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 963865983540813870) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 1108004265119367182) (lf 2056427) (lf 2056427))) (node (node (lf 3825541159) (lf 105563719991326) (lf 3825541159) (lf 3825541159)) (node (lf 141300197728441) (lf 7896107283534492270646) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 138004280311912) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 7305658340891777351716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 1044942872669454404) (lf 13355786375)) (node (lf 3154485289) (lf 123158993305676) (lf 3154485289) (lf 3154485289)) (node (lf 100344827939109294114947140) (lf 738675560435449868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 1153029265873731592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 7527082322370501181480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 747682760361295894) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679253) (lf 1098955282677628940) (lf 7852679253) (lf 7852679253))) (node (node (lf 1835200) (lf 963877534855512118) (lf 1835200) (lf 1835200)) (node (lf 1466523) (lf 7084369475098456277038) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130534360702631992) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 882786896194338836) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 1080969471202066496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 1108015261108060268) (lf 7449927751) (lf 7449927751)) (node (lf 3408183) (lf 1153029267752779812) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 828753596270444582) (lf 1204359)) (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 1135039055815114836) (lf 14430036103) (lf 14430036103)) (node (lf 108807456308923179341512744) (lf 9076428662987640897544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109962438189190) (lf 3359103) (lf 140751985492038) (lf 109962438189190)) (node (lf 12282405043) (lf 6641584558137745408030) (lf 12282405043) (lf 12282405043)) (node (lf 16040845455) (lf 1098963530625744908) (lf 16040845455) (lf 16040845455)) (node (lf 132507192058031) (lf 1153049057083326472) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 918841537642201128) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 9371864816135868874792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 882795697320525860) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 6789140487533087719438) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412526040113757855906) (lf 963882476215304259) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564735) (lf 9371864819434403758126) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 140754334285892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 1153052356423565332) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 846771849111306380) (lf 138550545711156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125765) (lf 828747552714588168) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 1153003977105915912) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159649513604) (lf 11677491246) (lf 140753461166160) (lf 112159649513604)) (node (lf 101716973740181) (lf 9297969747952281223198) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078755400) (lf 137998239399950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913489) (lf 675616915288408076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825393685) (lf 1080958479508570156) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719541) (lf 9371729710346070769708) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 828753601303609382) (lf 1728667) (lf 1728667)) (node (lf 7986913385) (lf 972878684111699982) (lf 7986913385) (lf 7986913385))) (node (node (lf 100617059360903) (lf 1144037463741677664) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 8855337974269622157364) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 127553751547984) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 1044917583902015510) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1153049060304551992) (lf 1006706695)) (node (lf 131403384971431) (lf 131954281152576) (lf 131403384971431) (lf 131403384971431)) (node (lf 7181279307) (lf 1098963530357309448) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 7231952413996934955016) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122893) (lf 15033720928) (lf 1153056760107286632) (lf 122893)) (node (lf 9002857885867424759956) (lf 6641611585233067819048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1130511268542185492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140753663525096) (lf 7305739392490930634764) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10551960982613777399822) (lf 1080959575597277230) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 417835) (lf 8855337969871575646252) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 1130537658029604902) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 1153056754067488782) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57728185999399) (lf 117658348077086) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 8855355989767643299894) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 138005219836022) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 1044953873959944260) (lf 11208417415)) (node (lf 385065) (lf 14362001492) (lf 385065) (lf 385065)) (node (lf 112713566560397) (lf 828747552983023628) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 9002902895471056437256) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161436819) (lf 878301993499017246) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091751) (lf 7527091329569755938856) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852433461) (lf 1062968268711362572) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368227) (lf 1080963973643788342) (lf 1368227) (lf 1368227)) (node (lf 2056347) (lf 7896026214343152943150) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 140749837393976) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 1153030366190682132) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128105521160359) (lf 139649252048936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878649893058) (lf 9372081002112122585152) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 1153030367264423972) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 891803991053746214) (lf 1335435)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 630578716434595848) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 639585919246123016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3473791) (lf 1153055658313941062) (lf 11476770955)) (node (lf 16308953267) (lf 8855193846986918133790) (lf 16308953267) (lf 16308953267)) (node (lf 130856783528078) (lf 140747891376140) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718443) (lf 5460875833932270125068) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145171) (lf 1144006675268616232) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 8855446054063609479208) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608356753915930) (lf 90170356006948) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 972867688995258382) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 131948912214083) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 8855446057362144362542) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 138003206422598) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 9076536757075279380502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 891797947497889800) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 738665111048454152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112161729912964) (lf 12215148598) (lf 1099005866923688040) (lf 112161729912964)) (node (lf 134702322573461) (lf 8855355976573503766558) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1062934733740933134) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 6125057699778824273932) (lf 7584194641) (lf 7584194641))) (node (node (lf 153935386165268) (lf 1144008874291871788) (lf 153935386165268) (lf 153935386165268)) (node (lf 864792845495992488) (lf 8855247897879028072492) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 891803996086911014) (lf 1810525) (lf 1810525)) (node (lf 206716105818168) (lf 972886380693209102) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 8486285992611741450374) (lf 1144046255204073539) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 130852286480464) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 140751985098774) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 1153052358839484472) (lf 2617368583)) (node (lf 131403384938639) (lf 13422461000) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 140747891343368) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 8560117987306438590472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 663567) (lf 16107044931) (lf 1153056760375722092) (lf 663567)) (node (lf 1499191) (lf 7527055300772736909352) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1044920335634071572) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 8707691942095406694412) (lf 16443662547) (lf 16443662547))) (node (node (lf 14966579351) (lf 98966985932852) (lf 14966579351) (lf 14966579351)) (node (lf 1548459) (lf 9371864818334892130348) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 738671708118220820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7046766629) (lf 94569274638376) (lf 7046766629) (lf 7046766629)) (node (lf 1614019) (lf 8855401025763917086774) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1130533264412213352) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4899020807) (lf 3424633) (lf 1153049061109858372) (lf 4899020807)) (node (lf 4362444841) (lf 17046683732) (lf 4362444841) (lf 4362444841)) (node (lf 130306960629901) (lf 891797947766325260) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298226494919463764140) (lf 1062924286098538504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645083369476) (lf 1008913529518686238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 7896071247040891846696) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1044920335768289302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554908754148) (lf 1153049057351761932) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 88255274414894044227608610) (lf 963875879145463872) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362575917) (lf 7379562416274619760686) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 107762542051396) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002353) (lf 1098959680724140052) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128104447385737) (lf 105564659515436) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026932878448541828) (lf 1080973869248577608) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 140754334679156) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 1071946878650286116) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1062968270321975332) (lf 77978150488493595035746308)) (node (lf 8560118005452542083208) (lf 123156845821996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736550504384708614) (lf 1080976068271833164) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 6789032397843495747592) (lf 16577781927) (lf 16577781927))) (node (node (lf 4899282953) (lf 3375485) (lf 1062958370958999622) (lf 4899282953)) (node (lf 532521) (lf 131956428636256) (lf 532521) (lf 532521)) (node (lf 8707854107422429315212) (lf 138003205947404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567834670) (lf 1044953869933412360) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 98966046916740) (lf 783718705078321192) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802505322663) (lf 7896107275837910876200) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564376776) (lf 1130538756467507222) (lf 14564376776) (lf 14564376776)) (node (lf 138554908639412) (lf 6789068429939049660430) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 8855301942174068244526) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1130531062973005892) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 1108004265522020372) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3440973) (lf 140748629082150) (lf 1089541)) (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 666607517010395144) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7453250302387237781643) (lf 10603749406) (lf 134154915053648) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 7527046288075924013086) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 1130494775464869902) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 9076437672385918910476) (lf 16040911023) (lf 16040911023))) (node (node (lf 819742003734659206) (lf 819749701120606252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 466999) (lf 6715398563727063498796) (lf 466999) (lf 466999)) (node (lf 1810587) (lf 1062939682415673380) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 9076536752677232869390) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120682653817520134) (lf 1080981571400237142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523341871) (lf 7379517383576880857140) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 8560117995003019984918) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 1107986671322398776) (lf 11074117765)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (node (lf 128107668906121) (lf 138003205914632) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 6789149491433807593480) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 13423370312) (lf 1108019663248212084) (lf 11745222795)) (node (lf 134702591025317) (lf 9298239963929923944478) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200348022960848916) (lf 140754333843470) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419363561) (lf 972867688861040652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302683) (lf 864786790463569966) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 138003206160422) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 140747018469390) (lf 2072827) (lf 2072827))) (node (node (lf 31338833174565) (lf 94568603549726) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744825) (lf 7896071254737473241142) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564517) (lf 17181139024) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 1153052356557783062) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 8560181070686570725444) (lf 9597689991)) (node (lf 1071961176664260750) (lf 139651399532616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535388872717) (lf 1130484879725854732) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 8560172030501967134728) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080049508360) (lf 17046986878) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93694038668630720082395158) (lf 9371729708147047514152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 140747891441684) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 891789697402585100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1835166) (lf 864791188510081078) (lf 1835166) (lf 1835166)) (node (lf 1564827) (lf 7084360467899201519662) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1044936279022436408) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 8560117993903508357140) (lf 2089087) (lf 2089087))) (node (node (lf 7046897705) (lf 109962437656616) (lf 7046897705) (lf 7046897705)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274567) (lf 1071986464089030764) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 882795692287361060) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1153049058962374692) (lf 1335429)) (node (lf 3154485291) (lf 98967723868206) (lf 3154485291) (lf 3154485291)) (node (lf 127008023060679) (lf 9298239989218691383372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161833) (lf 8559919828922833928200) (lf 7584161833) (lf 7584161833))) (node (node (lf 109960357789828) (lf 3473789) (lf 1044953874094161990) (lf 109960357789828)) (node (lf 11216124835161132335144) (lf 139654083887216) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16040681615) (lf 1130533258238197772) (lf 16040681615) (lf 16040681615)) (node (lf 132507192090799) (lf 1108004264716713992) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3691241495) (lf 900812295390167080) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 918826688598081576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 1130494776941264932) (lf 761939) (lf 761939)) (node (lf 8523800663) (lf 972859992413749262) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413499013) (lf 1144024269602144328) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091061) (lf 8855337970971087274030) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1130534361507938372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303419248833) (lf 1153049057888632852) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 9076861025044543668262) (lf 4630585349)) (node (lf 130304812884133) (lf 117659824472116) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101424440460528091144) (lf 1130493675550572552) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1925227) (lf 7305586267904576503816) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 11543273516) (lf 1099008059235991632) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 7084333437505344225310) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 891797947900542990) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946281) (lf 666609716033650700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 918841537910636588) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 466997) (lf 7895990184446622285868) (lf 466997) (lf 466997)) (node (lf 1826971) (lf 1130538757407031332) (lf 1826971) (lf 1826971)) (node (lf 1112522164304265398) (lf 7231952417295469838350) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005338443943) (lf 1080987068958376032) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 7527172400960118521908) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 140754334302278) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 891795194960723990) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 1108004267937939512) (lf 13221798021)) (node (lf 61026049777679) (lf 12885590080) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874296258696) (lf 1130533257969762312) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792233005) (lf 8560036922513145774088) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 688195) (lf 1153051262549065832) (lf 11745353871)) (node (lf 134702322458773) (lf 7527046293573482151976) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509764628) (lf 1130494775867523092) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507124990184) (lf 1153011673955860492) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551816850382935736334) (lf 1008901984982138926) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516147) (lf 8855301941074556616748) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1130533259983028262) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 140751985033230) (lf 2072701) (lf 2072701))) (node (node (lf 2751782921) (lf 109961766567966) (lf 2751782921) (lf 2751782921)) (node (lf 17248559293) (lf 8265042165009354391606) (lf 17248559293) (lf 17248559293)) (node (lf 15638241477) (lf 138004548747372) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 747687703466000420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 1062957271447371844) (lf 10134610055)) (node (lf 4362461229) (lf 131955086458956) (lf 4362461229) (lf 4362461229)) (node (lf 100344237589254090412032012) (lf 1130493675819008012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 891787498379329544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 810740297540993064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1130494776001740822) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329415253) (lf 1107962482066587660) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 7379517380278345973806) (lf 2056371) (lf 2056371)) (node (lf 2089183) (lf 1130537659237564472) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1153029266679037972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840344261) (lf 1135012667535818816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927719) (lf 1130538762238869612) (lf 7449927719) (lf 7449927719)) (node (lf 3424567) (lf 891802891542118436) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 8560118003799113007142) (lf 1335431)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1144046255204073556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 1152998479547695112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 109962438189188) (lf 3383707) (lf 1153049061244076102) (lf 109962438189188)) (node (lf 12148170899) (lf 7084306415907579953182) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528134) (lf 1130537656284774412) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114734831) (lf 9076861008551869251592) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279781031942) (lf 107213658685480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 1080956277062533160) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1130511269615927332) (lf 778267) (lf 778267)) (node (lf 65428660084791) (lf 7231862345302922264590) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8412490009117514285188) (lf 1080976073842098252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592311) (lf 1144009971320127534) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 108857020432411) (lf 1892581) (lf 1892581)) (node (lf 1157564758318907584) (lf 1153055654958497812) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 8781532985775163473976) (lf 2483200005)) (node (lf 1062952877763674276) (lf 139650057355316) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 1130504670667014152) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 13087653934) (lf 140753863868496) (lf 918828891447050372)) (node (lf 134702591025331) (lf 7527091324072197799966) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 138003205963790) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 972859992279531532) (lf 7584211049) (lf 7584211049))) (node (node (lf 3825393673) (lf 1080971124496269356) (lf 3825393673) (lf 3825393673)) (node (lf 101717107974313) (lf 7379508371979579588652) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 7986913337) (lf 8560117990604973473806) (lf 7986913337) (lf 7986913337))) (node (node (lf 127005875364007) (lf 1135039055815114819) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 9298059832039456702516) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 138004279394384) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 1062931982679932950) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 9076861034940148318264) (lf 1543577607)) (node (lf 131403384971407) (lf 138551351017536) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679563) (lf 1130537656016338952) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 7305739390291907379208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940877) (lf 15033172035) (lf 9076870070726705397868) (lf 5435940877)) (node (lf 9002839869819446395028) (lf 6715398561528040243240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 85222083919892) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1990771) (lf 828739302619283468) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 1080971124630487086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 9298059827641410191404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 1130538757541249062) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 675621313334919188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 9298077847537477845046) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 17181638779) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 1062968272469459012) (lf 13355901063)) (node (lf 532527) (lf 15033172052) (lf 532527) (lf 532527)) (node (lf 130306960629957) (lf 1130504670935449612) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 1153030365385375752) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 918841536971112478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8264961092519480180776) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329169461) (lf 1071975467966119948) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 1144021519950659638) (lf 1400995) (lf 1400995)) (node (lf 9224227824150015983770) (lf 8264961095818015064110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 140754334187576) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099733975230) (lf 118757188567060) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402121) (lf 95669054717996) (lf 128104447402121) (lf 128104447402121)) (node (lf 918844288368394372) (lf 8855355999663247949896) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 140754334629998) (lf 16040927463) (lf 16040927463)) (node (lf 3440955) (lf 118758262308900) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 8560181054193896308774) (lf 1597579)) (node (lf 3020251173) (lf 131953073193006) (lf 3020251173) (lf 3020251173)) (node (lf 40136939708425) (lf 698134917183275016) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 972855593964519432) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3506559) (lf 1153056757825585222) (lf 13624254603)) (node (lf 16308920467) (lf 9297915704756752678942) (lf 16308920467) (lf 16308920467)) (node (lf 130856783495310) (lf 140754333827084) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203773485231) (lf 6051171644292049518604) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 9371954888128416448552) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 137999715794980) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 8560027918612425900046) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724216359) (lf 138549404860500) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 9371954891426951331886) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 7305658333195195957270) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 1153030368606601272) (lf 10000343173)) (node (lf 1062952877763625100) (lf 12214501430) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 1130512367248523272) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 972867688592605192) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 12214362166) (lf 1108013066178445416) (lf 1171471)) (node (lf 103916265447589) (lf 9298077834343338311710) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1071941932995690510) (lf 16309182611) (lf 16309182611)) (node (lf 7584161873) (lf 6789140486433576091660) (lf 7584161873) (lf 7584161873))) (node (node (lf 153935386165256) (lf 1144021519279570988) (lf 153935386165256) (lf 153935386165256)) (node (lf 105565532897460) (lf 9297969755648862617644) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 1130512369261789222) (lf 6510321749) (lf 6510321749)) (node (lf 206716105719864) (lf 1153030365788028942) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 8486322021408760414342) (lf 1144046259834699888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 1135006070466052148) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852630117) (lf 138004682096720) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 8707908120375079010326) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 1153055657374416952) (lf 4764852231)) (node (lf 131404458745999) (lf 117661166649416) (lf 131404458745999) (lf 131404458745999)) (node (lf 1663115) (lf 140754333794312) (lf 1663115) (lf 1663115)) (node (lf 130307900154029) (lf 1153022668803866632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 106505) (lf 16107724912) (lf 1153056760912593012) (lf 106505)) (node (lf 31339772698647) (lf 783718699776720936) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1130531059751780372) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662515) (lf 9076626823570268815372) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819095695) (lf 1008905283517022260) (lf 12819095695) (lf 12819095695)) (node (lf 1548443) (lf 8855401020266358947884) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 1130512370469748792) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131196) (lf 7231952420594004721684) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31338833158153) (lf 95668786282536) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 9371909859828724056118) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 1130534363923857512) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359023) (lf 8707691955289546227748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 73733) (lf 3449251) (lf 9076861041537218084932) (lf 73733)) (node (lf 368681) (lf 123159664394326) (lf 368681) (lf 368681)) (node (lf 1062970472097464516) (lf 1130512367516958732) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007367613317292) (lf 1071931485487497224) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 98966046916740) (lf 1080950779504255006) (lf 98966046916740) (lf 98966046916740)) (node (lf 100617327796375) (lf 8265006128515753967656) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 9076861010750892507148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88255274378863047984037892) (lf 1080969474624847936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 7527136368864564609070) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818512) (lf 138001863278660) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304359002337) (lf 140747421122580) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 128105521160329) (lf 109962706092076) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 1135017065582329928) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 140754334695542) (lf 16577847527) (lf 16577847527)) (node (lf 3408193) (lf 1098968476817162276) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 1071975469576732708) (lf 1106053)) (node (lf 1044936279962468488) (lf 131952938975276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430052551) (lf 1135019264605585484) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 7305541231908302716936) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3391869) (lf 1071965570347958342) (lf 110512261111943)) (node (lf 7583834153) (lf 138553498501216) (lf 7583834153) (lf 7583834153)) (node (lf 1062970472097415308) (lf 1044920335097200652) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503521126143666995246) (lf 1062968268442927112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12080816260) (lf 819747502097350696) (lf 12080816260) (lf 12080816260)) (node (lf 135801968320663) (lf 8855337967672552390696) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 140747891458070) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023543) (lf 666610815545278478) (lf 2023543) (lf 2023543))) (node (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 9298023799943902789678) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 1062957274601717828) (lf 15101305049) (lf 15101305049)) (node (lf 141304224686305) (lf 140751985082388) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 872488965) (lf 3457357) (lf 1071975469710950438) (lf 872488965)) (node (lf 95119232770189) (lf 109963242962996) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 698140414741495816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 972858892499451912) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 13087522846) (lf 135254426697808) (lf 1155085)) (node (lf 64325255864341) (lf 8855211861385427648542) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223437) (lf 1130504671069667342) (lf 6510223437) (lf 6510223437)) (node (lf 17114718383) (lf 1152999579327774732) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 864785697394393132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 1130533259848810532) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 1153011674090078222) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120685952352403462) (lf 1135024762163740739) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341855) (lf 7379562419573154644020) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130537660177088582) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 1153022669743390742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 140749837041720) (lf 13221601413)) (node (lf 7449468943) (lf 139650191573046) (lf 7449468943) (lf 7449468943)) (node (lf 1044953874296258756) (lf 1044920334828765192) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 7305658325498614562824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 13690830915) (lf 140753864687732) (lf 96217938911367)) (node (lf 134702591025301) (lf 6420241649148895789096) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 1130485979774369812) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347177) (lf 8560027917512914272268) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 900827139535339566) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 864785692092792876) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1044926383417786406) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 1044953870336065550) (lf 2089211) (lf 2089211))) (node (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 9371810780636921724982) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 17181925456) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1153056754604359702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 1153030369411907652) (lf 10134560903)) (node (lf 1071961176664227982) (lf 13690896460) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928820162573) (lf 698140415009931276) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 8707745983091911983112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 6715425583125804515368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 140754333892628) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 972886380558991372) (lf 2007157) (lf 2007157))) (node (node (lf 15033958558) (lf 900827140072210486) (lf 15033958558) (lf 15033958558)) (node (lf 2056383) (lf 7379508373079091216430) (lf 2056383) (lf 2056383)) (node (lf 1827031) (lf 1130531062167699512) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529118) (lf 9002839851673342902292) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766601) (lf 112161460944936) (lf 7046766601) (lf 7046766601)) (node (lf 97926681079912863791333380) (lf 8855337980866691924032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 972885282657959972) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 9076861023945032040484) (lf 1597573)) (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 9372026965513663807564) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 8707493781512778776584) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900812293645844612) (lf 3506557) (lf 1062968272603676742) (lf 900812293645844612)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 14966907023) (lf 1071941932861472780) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735783) (lf 140751984984072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838725143) (lf 900827139132686376) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 8855355982071061905448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 828752501791981604) (lf 761883) (lf 761883)) (node (lf 8523800631) (lf 1153003977508569102) (lf 8523800631) (lf 8523800631))) (node (node (lf 125906229502117) (lf 112155823800387) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 8855355985369596788782) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 1157564759124345056) (lf 9076861015148939018260) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 882806687403638840) (lf 1409392645)) (node (lf 130303739076749) (lf 123157382692916) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532530700077023240) (lf 747682759421771784) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449976939) (lf 675614716265152520) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 13087637548) (lf 1108015258624950352) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 7527055295275178770462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965257) (lf 1130512367651176462) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 972858892767887372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 94568939421740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532537) (lf 8855220876281263800364) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 140748495478820) (lf 1728715) (lf 1728715)) (node (lf 1144050110474928310) (lf 7305739393590442262542) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100616656707719) (lf 1135030264486920288) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114341567) (lf 900818887158333492) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 14496784464) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 1153030366324899862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 140751985377336) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 117660629778496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1044953874296242312) (lf 1071941932593037320) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 9002758780282980319240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 14362632278) (lf 1153052362060709992) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 8264916056523206393896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 140753663541484) (lf 972868788372684812) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10551960965571011592206) (lf 1008913530592428078) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516123) (lf 9371810775139363586092) (lf 516123) (lf 516123)) (node (lf 138553499295948) (lf 1071947981182058534) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347548) (lf 1153049057485979662) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7046766631) (lf 112160789856286) (lf 7046766631) (lf 7046766631)) (node (lf 17248559289) (lf 9371846809433940754486) (lf 17248559289) (lf 17248559289)) (node (lf 15638241445) (lf 138004682965102) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 972868789983297572) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 1098986069003206724) (lf 11208351879)) (node (lf 385069) (lf 138552156323916) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947084) (lf 747682759690207244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 972886380290555912) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 878296495940796446) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 9297969753449839362088) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1130504671606538262) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 140746884251660) (lf 8389566549) (lf 8389566549))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 7527091332868290822190) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 1107986671322202139) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 891794095449096212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (node (lf 112713432342661) (lf 8855401031261475225664) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 972886382169604132) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 9076626837863919976486) (lf 1597575)) (node (lf 15772016811) (lf 11677630510) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 8855446079352376918102) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 5460875831733246869512) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 80396297311661228071944203) (lf 3408255) (lf 9076861042636729712710) (lf 80396297311661228071944203)) (node (lf 16308936883) (lf 7379454321087469649950) (lf 16308936883) (lf 16308936883)) (node (lf 122059348295822) (lf 1107970729880502284) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735727) (lf 1153051256106614792) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488019) (lf 1080971124227833896) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 1134999473396285480) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 891802896575283236) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 7305649321597894688782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526037914533249156) (lf 1135019264605519939) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592303) (lf 8265105211006091182126) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 108862053679174) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1153056754470141972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 1153029269094957112) (lf 4630683653)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 882790748243132424) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912970) (lf 12080930868) (lf 140753998102608) (lf 112161729912970)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 8707538819708075819020) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825377289) (lf 1135001675037114412) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719529) (lf 7527082324569524437036) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (node (lf 7986815033) (lf 9076626824669780443150) (lf 7986815033) (lf 7986815033))) (node (node (lf 6715398561535624495238) (lf 1135039060579942512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 8855355988668131672116) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 129752774836304) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 140747555340310) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 1153051259327840312) (lf 2617319431)) (node (lf 105015105872015) (lf 139650862661696) (lf 105015105872015) (lf 105015105872015)) (node (lf 15772262603) (lf 1107970729612066824) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 828737103596027912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122889) (lf 15033983072) (lf 1153052362329145452) (lf 122889)) (node (lf 9002857884217955877012) (lf 7084333443002902364200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 137998642053140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913395) (lf 972878683977482252) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546511) (lf 1144009973803499566) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 140754334040102) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719069) (lf 972859992816402452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3825541157) (lf 131951999451166) (lf 3825541157) (lf 3825541157)) (node (lf 614467) (lf 1080963973643927606) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 17181925592) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 7231952429390097743908) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 1098997069488488516) (lf 13356032135)) (node (lf 7583834159) (lf 16107044948) (lf 7583834159) (lf 7583834159)) (node (lf 121509793800333) (lf 882790748511567884) (lf 121509793800333) (lf 121509793800333)) (node (lf 8855504637150434525356) (lf 118756383260680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 963877533244899358) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 9371765736944066543656) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 85222218137622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 1108004264985149452) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 9297978763947629002798) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 891820488761327684) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099197104318) (lf 1044916484390387732) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168319113) (lf 98967589650476) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 9298077857433082495048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 1044925280483409956) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1153030367398641702) (lf 1335443)) (node (lf 3020201997) (lf 138550143057966) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 9076437670186895654920) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3539327) (lf 127557845188688) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9371702681051725103134) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 1130485979371716622) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 6789041407241773760524) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 878297596391964716) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543159) (lf 9372026945722454507560) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 138003206144036) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 8707601871202370748430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88858040197222780681601030) (lf 139648916504660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9076545764274534137878) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 118759604486200) (lf 11074084997)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 85221278613512) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 8560027915313891016712) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154370575) (lf 12886237248) (lf 140753059381352) (lf 3154370575)) (node (lf 103916265447573) (lf 9371864810638310735902) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 1130534357884059662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510992464) (lf 7231862344203410636812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 153935386148872) (lf 810743601377476654) (lf 153935386148872) (lf 153935386148872)) (node (lf 101717040857256) (lf 9371756731943835041836) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321741) (lf 91269867634726) (lf 6510321741) (lf 6510321741)) (node (lf 206715971502136) (lf 118756785913870) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8486322024707295297670) (lf 1144052852273938499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581121) (lf 9298239976024551850036) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 138005084799056) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 1153049058022850582) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 1153056756886061112) (lf 2617434119)) (node (lf 855780147877691534) (lf 123158724870216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1679437) (lf 639588114712608780) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 7305793433487435923464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435924489) (lf 16912769148) (lf 5435924489) (lf 5435924489)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1130533258775068692) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 1153022669072302092) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 1080962877555081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056381) (lf 8855446056262632734764) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 101165472284728) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345000124) (lf 7305739396888977145876) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728185999397) (lf 98967321215016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 8855446061760190873654) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 9076626836764408348708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335881) (lf 3539321) (lf 1153051260133146692) (lf 335881)) (node (lf 532525) (lf 131955757547606) (lf 532525) (lf 532525)) (node (lf 990904631520952460) (lf 85221547048972) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 1098953083654373384) (lf 1957999) (lf 1957999))) (node (node (lf 10000416900) (lf 1080971123556745246) (lf 10000416900) (lf 10000416900)) (node (lf 135801968418983) (lf 8855301938875533361192) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 1130533258909286422) (lf 123709622509769) (lf 123709622509769)) (node (lf 138554908754100) (lf 1153055654421626892) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 88255274414891845003001860) (lf 1135012667535679552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 864786791604420654) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802128) (lf 118760410406980) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304359002305) (lf 1044953870738718740) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 828755251310133384) (lf 112161729380396) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504451858498) (lf 8265105225299742343240) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 5239505895649074839560) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 1107975676206120996) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p37983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c4409527f9ffa13047ad527d826a3e62081c2c7020549ee0039279802603fa93bc72b0e5a17f48cb527590921f62939c58b200149c60b781a524a6068c16d8fff047e49be2fe8771240649b62d386a8a4d7139426f8538a4d31004933d1b710bd499612281a2a4c719d4930c5a70df5497e3fc8819080147163b8900089f70f7421b91c489f313e429384faa4bb1b642eb85b08b0b161492dc509080e140a92cc5d7238d226e1ed889aa4af00b41f3845f01ae037478c91fb1d85495602191faa4a70b8c91e52518bde1344201524f80ce0242188c60300d61052187c30f06c20c42926c03b2421492e2e58626a34f05b48d3524980d617fc2708414a48f1bec14b867ca47b05bc91e5245807e01ac048524389d21052920c00b000e049291fc007024d48f62f3805f034948ee43687b0a27f07f416cc44501250b5616c835905a944be2b3840709e51c1603b912e825b0ee489f4129825a004c09446ff88aa125a33ec7050b321bfa33cc67d0b2e19e291cc549090d48de37886f317d948d624e84950142033a919c099016148c62eb86fca45f045c077922d85ae0cf217ac2f505e20dd20dfc3b3076e06fa915c3b1061148a62d78022a437486c84f522781d6049a912c5952447165c3545221815629aa90fc5d3223920464408811080148762f285e7203505f60b68031044a05f290dd0a50e7240fa90cc6d92405485e0758102a42b18c433d52138132033a908c0990169483e04c80228e5f1d1c3a287928e571cac2d0872ea41b05cc905c605037d48261d59142a40f0f6c2a483fa8fef227c1aa88050fed481617488990fdb21f43f652038bfa1dc4394520187b6176c1fd51ff846a08f410880b2a3fb1ca4393830709e947ee04c80b2a3f3052405951f782ea084401151f58ee21aa28f9c2df034947c600a85b0a3df17cc200c3d5080143168628739209947b61ea8063080547ae1498374a0931cd482451e9809603fa8f3c1730c0216c28f2cecf01c240828f1c561092d47860f8860100d206ea8efc0e101c6384a3f1c8750fc5477630981a323b7200c42f4829a36e20a2449c893112a20ba8ecc7331b85475e215841f18794756107825ea3a735b41518ce0a3a31bbc67051cf8dde2bb28e6c4c32397222c419c87d1065472635380cf092d471e1ed8441238b01041fc51c38b621d2436f85388fa70f540b787d3102206943888402a38310fc31151bf8bea1892443c325065e2f0a0c0c16d224e06023d0c8870f4221342bc487b91161cec3d1c7a310f546f62a0874ea3770f4c1f34eab806200e475551b987aa0ffa8dbc881102146d6292853708fd46ce0b6817ca363019c04651af840208240d5808c8e9f1d043a751a98e9246a28d6c2b506e946ae1e985b9084a0f9a8d4c6db0a71469e15185bb006a05fa8d2c20f013e033a8d1c0eb01fd02ee2b883bb0eed02de05b8009017546863a385690e461dd28cfc141073e04340a8519d8e861c343b3519b870619343a9519990a6215440047618e8e0ebc2b187850eea17f41c4854b0ec218c48c751978ac61d1c3c29195875e1dda8c9c4d722521f028c8c54d0ec1463e3a2875f0ec21b642e885b0820304040058106812b05c401f85d9058a07dc0cb4093812a001c049479b80960fd23ccc0050f361e628c6c57b0eda462e873884aa313213c3dbc87d0f6d461e1dc8778a30b17341f9518382e60bdc0f981bca30316ec0be517f89ce10528bec3070fa145ee04f8251019d45e614d8374a2ef0a4c185517382ae45cc0675175a07e427c39b90a6a2e700640935171871a0e3c0cc516f81d604aa3bcc7470ef145b61ed8171009a008a8b5c5d308ea0fea8b4c20f0465459e65f8cbd0a7145963e48860a2c7176c02683f6901b2124406516182ae049400c80ce8f93220c3e447d18db21cb23cfc79f0fa102960a480a4a2bf17fc3038260a2bb15248adc45508fd45260c280228f7b45243de51598cfe09923d4c7bd0f52212c2bd51578e8e06fc30086050ef1455630281bca2a705cc0df515181de04928a7c20f229b1a9c8a5c0cd04c9452644a884aa28f0dd4370872ca28b03348a1c20f04c94506896857aa27f1d1c2b686a70eed44f60b98607037d44ee33484808f5f21b43d7486790ea219a89cc6d90df544de2a4847ea26b152c1c691338e8a1d82898c883101144be30381bc9073225441c512da1de2132895c839112a221241fc855107d44a63d1883ca24f203442487cea24b15342425123870e444a890c8091106218288fc6f107021d4288ec6310ce9446e3f3887d111544661078260a22f17dc311462b8b2a1ca2314c6290b2a18aa438c5fd0e511e963d28870a22b05d40bb8374a227083c11c511188b214e2887c745071e19c43b1510d8f521fa4174510ba1ee0f02884c183071608ca3f2c8890fc9441e1ef83e10a71441625b84c6a20712dc26b5101856243e287fc29321f143f61be8a62a1f7221c44487b4a1f3083c1c58374a1ef43bc3fe50f5896a14e244dc5d707f121663e3880391021f4a3d3c7a710051e5e3cb88590b251f7e44d88730fbd43ce03c82068fbb22543ee50f183120812877c889110d43b63fd90eb912a1ef2874c89d0f8721543e150e7912a224a872c38b0469438e2c9885f110221622bfc893112a1fea2bec57f0a1615f2870c63b06de14e286fc45b0929) (ReplayFast.packedGroup 6 0x14e407884be82cf15bc0b3464182de09340d1462d820e0f4c2dc83e70b26184c22f862d0d5619047fc85d125f90fa61e983e8857f0afc08041a582de0692977c7710e4d482e0398173060e482a941c1070e724a0a950c5d125414b7e40c810725571794200470582e61c1294cc0c5004549960b79264907b134c28d883d10fa211a939c1070e663ff480082c7079e0d0a12bcff524e6095a382c2f70e0945ee04e85389c7716e42f086b50c25095e12b8ff488e74a6441842579c763fb402c8107084617941ea917b03ce095c7e684731fb24a3c2678403102e21243ec92ef253914062f2926888e7095c7e68e3b1fda016408384230bca0f540f381351f324a3c27584cf1ffe4b7c20142579c7614047ec847304ae3e62239c1071c764a3c304813108e54a2e30292aa8a0338ec08386090a0204dc239cf5b251611cc22545019fda041c71d842322f6079c3048501089604d47cc81371eb64b0e02591a28a03041c39c87371ffa3ffc80086d90c0a1c9c3b88ffb0d6a2c1c3c08500a2f7041c304820925863e641018e3b04af0bdc0398d1d1a36035c78c815722c245448bd825706ea0f240b15287a50e3ffa961d2c324e749cc92d52c39c7604c47ad81070c12080c945844b251e11ce02583db02e6347468d80d701ba3c64761806f01324b0c011847708e603b494b52ff8ba218c497ec7550ce54bee3539186a5f31ae4309524380ea490a97bc48f0a714bd61ee807509e21052434c6870b2621a4441885aa31b15548c652f382964bc61df8162893b115429c4499893214a424e486b90ea21aa967c2230b7e11a496d4107820e3fd295fc03d012121be34387db0ff221ba957c157024d3fde020808c820f041c20b928a8fe322543f88354820f041c7fb80711e3201ac06b8e3aa4fb17e49574ff7820e3fdc7f6927d259e3fd40348fcd00ca3c6412180510be605bc0fe8445257e069c977c2db06820f3c80052eda38e3f92967c1071c764bb403692cea5db3e6471d813124f63d6a973c5610b194b8636c8726a4fb4b8493e52e58382024a970c0671f323f640038013026603fc7ad527d9c763f6493e806d1e3204dc7ad80d125223b0a96ac5c90c621b0433b52d389822bb293ac2dd2539041e7fb81071c7649d421e92e325a63e647ec843d25cd49d60838e3b1fee4b947f692e11fb24bb47cc81f51f9a49d496a808ca4eb17cc031816f0012002c01d8ec301a63c640ab80cf024a47bc11f82db24ea205a976cff5088a4b9e973808ca5d705cc38252e9807a0232973c03d02663d6a93fc06324fe47ca972d2d525c707f404943f987b60fe2970d2d501254b5e01e808aa5ab11147fa52bf8be6018c1ea92bf0fb549d693a81a6a5a317dc31252c98a5e14a427952b39012220c03192b2a56b00ec04552ad80760232949c5fb03ea110c95b41079fee4b5c08392d5020e035c9688f18a30714bc27945ef87b6011c95641079fda3fd496480dd1d86035c78c807f020e347468d92931fb24ad47ff85ef1f9a05cc2fd9183037606f47cc825704a20bbc09883751eb60f2415f8342a56b16cc95a52c99fea037476180d71e3201fc08385b325263f640f98fcd0bde3ffc95ad2c91fca170c7fe86d9256a3d6c0988f9902ae13ac17d812885670afc1598374a5bf4b148f952dd88aa126a8f9c16f23e54b6e317864ea5b31734312410780fe041c96bc0dd1d85041e96781071fda4b4496acf9925a73fd4921c5f907ba490a968c5f907ba347468d81311fea3d6c21c92c3082a115424784db0a72161c28452438872490a967c0d71e31495e2d185a50045041e08392571f994b2e1ea82e324a24a74962d275102d495e92b8fff0bdf05bc2f7805901ae3c64962881710921f6494e81a305b60b8c11f91611f31041e06b80dd1e323b0c2fd81731a3a346c9498fd9230607cc7cc81bb037a04c41d8825105de3d6c1ba8043057e041a962c5ef0801495e92b92c4a55b11e41fb5257a55a3f3492b8ff4a55b17dc0b992ad01ae3c647fa81351f320c1c27592caa59b11dc2398538a55f173495752cb82ae04a294bc5670a71495e06e92571d863f64949c135026e3e649488f5aa4ff4a4c3ed525781ba3b0c06b8f190be6015c0b785f7252e4b247f292cb24fe068c11f9256a4ff037476183d50faa1f6c44187f9101220641f383e90806117c26792c30fa249fa92bc3d500ae45847cc91ef0262204c7ad88830086202492b52cb87aa015c16d82fb253a3e643ea88831012495c09880431eb54b261ed85cd087e011c1fc52c78b02141a962cfed1fea45fe1ee85f7087245fa93ed27d1fb14b0e02180d723f63c62960c0430165497e92f87da860b1b741ba42ff85fe0c141ba52bf8ff2206420192bd899e141295dc17303794ae62fc8435256f173431352b5858e1c02959c81323dd4a562e69294a56305bc02b91f38be247ca957c4350c454ab67ec81f325570be40de52a987a600b41f452a7843619da94ac3db25294a969308672a54713ac8b752a18db21d5437d529f842e0dd294ac04b25294a760b785f303494a6e2fd9182a38b47147fd5299911221342bb46858c5e1ac43425297804a00b47f283db0b9a4a5621f83f8a5271fe440c91eea523010c8d1522d876648b2947d2730a054a367fa928ba0024a262c58508a50f13ac942d2730a0d4a0e3e88ffca503)) (q (ReplayFast.packedGroup 6 0x45867f784191fcd447e28e911ea2af158437f468790d61a1a8aac607082944f62fc8414a23f148424b510f81d648ba870d10725f9412630291fc9a37010c68d47db8bce1f6a800c5b526553ffe02692009ffb01b48b0489580da45ca444c17322ad21f63a590e090eb01cc99448738d624b3a42ec3db24b9215603192ca90a7018c93a48498e664122423c16d230121163a0919a8ec31d848cb48438ab2467241bc5cd238105360a0814c82a705040a9417b82da05ea0bfc16d02fd0fae1e983ea82ab05040aa4151828205420a7c141029d069e0b781a6833f05bc0cf440387aa100a0d1c16f034506860b781a08ed31d0c3b4476f8e861dba3b5c7430ed51d9e3a18766900b1d0488f47518e821d42202c3d508091d4e3a087528edb1d0c3b647ef900a1fba3e2c8050f891eee40287ba812f215404b482d90aa214a3fcc855106d1ee642a87b8800b1fe400248179092205a413c873104d207e439881e8f5b21cc3d6481d90fa20723f3c87d0fcd1eae44487aa8f3b22243ce48239112208a3f9c8950fe51fa644a87e88feb21d4416459390ba164a28dc8470a351fce421851a8f57211428d43558fea0d523cec7f306a9025e3d58096800b1e740024ffb8eaa17449314ff58b4e19d27f6c06725693f96031929c86230f7418841bf82e606fa0bec5c102f93f6603191ee9d5700d47554fcd8e8a46427ccc1df234d1e6e1ed879a9eb71d1c8ca4f1982e245c2761c3db22d5220e1ed918481eb051c07a46e58e921b9210cc17504311dce3a387728eeb1d1c3ba47778e8e1dda0ddc173037506e60b981b8833305c40cc419782e2065a0c9c171032506560b88194836f05cc0db43f587b60fd21fdc3db07f518ee3a5863a8ebf1d143af475d8e8a1d723adc7450eb510561ee8414853f05dc14f44bf87c212fa0c8c1710321057e0a2815e8ec71d143b143f787b60fda1f9c3db07e5218e039915490b715b497d48098c064bd23d8c073253518b61da91a081771d1c05d43ff80ee44f21f3c3db22c508f62a6910e820f01740318f1082070da41b1830a80073d6c7f6810300c63f3411e80030382041c0f290011fb20bdc98a400384ae08f403387b10116041c94684171eb63fb41ea85e51e32133c1ff88171092218c08180631f9a095c11e80670f6245547ff87331ffa204c441880910b60004001804100763f9476185b907ce11a431647b19eb63fb408180631f9a08f412b81f10f623f6278ccf5b1fda040c02e8f1904ae08f40338ff502ae3e640454ff59eb63fb408180631f9a017478c8257047a019c0ab9173035204a27ccc00b024d3d6e12b823d1fea10ec27492848fa707c438247d189e2180c17d87d085770aec1ba423d84ae3e647fd8069238a3f640998f5b25d23e647fa825708761f4c0308fec846f08dc1ad823ca45b148424d51dd8d321b328e2c2571ff607c47fa91dd238a040a8eec2571fea3fec0f88f9900c23fb48e2c43b01253fee7cc8fcd00be1f4c7fa4ff9808210dc0484d1d8d321b4268dc0fd1103006405847d384ae040c3e990008fb7073c8ee4585887601ac1ee85ff2492105426d84890b0a14e23e9c43b2511138e0f88092837b10ec1ee84e70621040e12b81071fda138c081841708363fd47f292591ffa1ccc94341039fea138c9338fd902063d6c97681071fda17941ea82570fb63ffc39990011ffa49647f28037037a3f340e791dd0fa63fec440880710be0f9c951861308be3fe435592fe90db18c433941bd89c6499c7ec8257020e1ccc7fe900100ce347468d817303e20bdc1a0833f036e06f41e283cb056a180498947dba5da499c7ec84e3020e3fb42f28257262e13ac17d8fcd0e56073c8ee91c48f63041c9418ff489c7041c7f682571a363e649388f5b02663f647fa87b1082e106c7f2804124b23ff43998fff2002162c1e7850709c602340b4806502be0d841ab922c8f633e649388f5b1fea4bb40998fd901d23fb412b87db1f9a494498b81f1102a3ffc43684d10f6240042c583cf06820b6c08a814b02d149c69388417251949c67cc92731f9a1f6c9768ff48fb73fb408381cf0bca0f5496f87f90fb64a740888403102e21244319271200149ce93392731fb1499e0838fed0bca3fd49479267264949ce12b81f1262e49cc7ff5325a5da041c39c873726563ff47ff900125423fe2947d28f1fd947860e0808a8bdf174c2f750ff876243fa12cc1f100d205cc8f0860104a60964992532981d64ca2988c0410115494612b93171ffe07c403481071fda17941ea840324a2133c7cc82f726214c5e03481f1251549c608385e5039e47743098ffb0d564c5c93852f98ff21f6a951c1cf25f1040e12b803d020e019c07581031ffa1ccc7ff82fb25454cae0f292f8a51f041c2f283d50806133c94752838e6e3ffc30284eb060e4a0a994c30702554c9e01e91b0a64b06f4991c2ef06e94bb612b81070b6616e4976532188aa120a98fc06501194bbe2fe92eea3bb05bc12286b523b94c768ed86128c5b40047fc862d0ba21d5436a86faa6370104220924ea63318c486f5317820e497e2f2925ea62b0f3c1a0531386ea094424c531184ae4c3e095800b01154c362fe86310b6145560b9830722a94c2e9338612a61314bc27e53078ade4c1622a8494a51705cc9455303909a20c64448830a603116c33952fda352) (q (ReplayFast.packedGroup 6 0x42ba2c2d0af0b0a038477e4585a182163c222803b23623f042c2907d252a4a4a2c2c58f00764da40fd900f0072171c860844524e240b46f5858526da1f543e491b326e205fc10d8f8f0542346a6f5c58f1bda37ac0eb81cb201e4d4c8165369a1820b642c752d380b62164781529382663e3a2c7d0cb0b1e42ba86cd1bb2242184a2c7d0c10e72436492c907d03ca161435e84252402217c2c7843b212e435486dd1ef2059435621286bd1d7e3bf401d920110be46dc03493690801163e0f290c10e72436492c907d0b0a109435e8ebf1dfa163c81680692559163e0f290c10e72436492c907d0b0a109435e8ebf1dfa00ec8be931f1ea116168608ded1bd6163c86585e10bca436c86a8585212d163e2ef90c1088a42bc2c781c103ae189c2e7900e8b1f43042c79293205a17cc2f6909721aa490c2488fc11ea2017c16e8243033d4a4e86084450bbe0c546f68deb00d24a4c0fa935320fa4afc925900f1f1e0b5486c82a325a5163e86084450b1e37b46f587d50f924dcc8168069252607d49a9907d257e403c9b88f8ea6e717cc2f6909721aa124406d8f50806300c410f91b2a6e300dc151817ea6df133c202536d80be0b740d2536ba18216e42db907d24b243629b4c05d1ea24bec04581ed201d4d9e03492e8a6cb17640cb53638716444a9a9c1fb007e01a49a953618b9e06529afc7c910c2184a9aec80f0f3e05fa9adc0630be649929acd1ef0f8d49ce2fa9272a6af00fc0465355807e08da9a9c5fb0b9e4d4695d81bb032e43fc0ca534f8bb6065a9a6c5db03294d2e21e8092a693159c2795347807e022a988c06526214bee01c85bb0c26218489887c9237646cc22f821b249945f62f392fa9d930bdc1ff8ec925d5121e2f381d5034512062408521090d458e2f98063048a45c27f3c6690d993c8e12d8f178c02454a789c25b22c53b260d480cd02513afe75f8eba9d8f0ecc1864591897a1b8407a41078b223b240838fe71e2d041e764810700d2000c789808b00763b1a789cec9020e0ff47894f1d8c0a45f2789c1f503e23c747898f2309314d161a2824e9e2b08ac31a8f14a6870ea41e853418af21eac426533f88f20fea99ec293059d4cee30281baa673225c3b65337842e16c299ac5270a5e126a0dfc1bf07954cce17b8128a66314b429b8496a65f167c33943cb8ade057a160c2c107960d0a996c6391e2b026c10c4f11842e083c33d4e9d870a485a083c591082e000c0838ec91e223a7478b85f31e3611142208f1d1e2a073c995c6bd251e480274ec417087a01ac21b8f1d1e2a179c0e786bd1d3a4802793c5f50b921b043124f258b921892791c7370e723c9479192ed1e4d4ca6035808aa64b118c8d5531588aa11f2989c3b506e94c2e2b98164a5ff019c04552fd8a961d6a801d11f25cd3fbe2e983fa9d3b21848988ebb256a3a72083c591082e07040838445087a3f3c78d805b22e63fba083c5910382105c0838f1d1fa246547f8843b20053f9e21d8f1a820f16440e0841700063f9c7648f111e2e179c35e81071e36110478a926924013f9e0e08417087610dc7e78f1b0bce3f9c97dc5b90d7a184c42f8803245d4bd620086b326154bb636c92eea51f217c8f7d1b71fb1466e36f84be9e17152423e4591800616447648069255a3b1e0708e9c9d7700cc8cd45919d9216448b08f171e223aec7858ec7012607040fe91ee9e43170c1f445919d923aec7888ec71e3a16440014f1f834a4b1420145919e161af42c88f17039e179c7ec80e1236e3a7442f92010c263c542da85ef1e3d164603585908d0f04442014591839e179c02f831123fa3c947909253048a1f6c3eb85910d0d47be9418f12a38b15bc1d9815e9e07090c0d14ec781263aec7648f0b00064a3c8e291611d8e4a5478181fd02663c4a8e2d1ef1e3a471418892591e4a1ccc79152df83ea024a967c041259717341fb52a38d32126294ec29305a14a6e1008092a51f3b2478d528d8bee189a943c10f08094a16020806b01194a0e16e91c0a503126c22a9275813a02ca939c6c50c4549c60fa926780d2023a931c5f725c145ae8b58fdb039e3f228edc0330bca466c94084028feb1fd440551a18ba64c828b0c06b22793fae14e80f49fd315c40af4d1988b2029268bcd171a3214e2760c36906253aee0498ebb03ea46c40e08067001604ac16d8fe9227a00ec0018ec12382036c7884ec19d823c5a7f4c0671d7644f48d88041000645848d080031fe610647f54ec79e2e106478a4ebb812646c401d8041004a000c0e08fe91d763b2478e8f171d3a3c542f2919b226221847634ec981b6000a763c6bd24013b0606a8ec09d77000c03391b1008200ec0e0800b02563fa4012841522aa47f42ef8ebb1e3a3a747908f150d66466c75fd12124013aee0e082db1fd203547638ebb1d923afc02d81a50d66476c9004fe9a38a03549314fe39fd23fc42128fe2a4c73b1c2128ebea4bb1fec1e05251a40216e401b886122620fa2924c45d093548be02d82430bce068a900c5b90c2547f62ff8414a3df3c7420f8f16a38b3c742128f14a3833f648d3d2c51fc946862c58506a33b1724311519b88ca46aa7f4c41f08323fa28cac05d22e545c68b88fd8a323174c1fb51858a4e14bc24b51818b9a0fe28b9cfd90be6090c8b8c81925f2068a8b5c1e503963f428b1c6010375) (ReplayFast.packedGroup 6 0x34fc6cb8023000617cc031859d02fa0fdc3e384171021521e0a38149028a31fc35d948918d608847c78efd07b6008ca438932a913051c0a4814502e245b40118efd132a521e34c80cea90706540b8859b004552061cc83c09f1f051c0a4892b125a008a77ecefd08ce118c63b4efd98fe11a46bd4dd99bb2070c0ec8c2e9bb3342c0e68c2a9b0f0d741b78239028e05246c38023191605c46928da1843e22aa21ac5370a4a10d424183f6886b10dc21a82029b0f0d741b7823928fa322c29b852507b612146c38da11a4a087c49684651b6d36862cd81951b4237640fd94829b4307046a583dd1b42018c2f983db1b0e106c77e80630be605240a287d9245e068c7c78cbaa8fb051c0a481730046166ca3e8c8b290234940ca948583da520e06e8c4aa903087c457547da8fa51e2a3fc1db26bf4d7c423547d8a4a14dc1ed8485044224b4a3e8c7708c631faa3ec3db08d2119c6bd547b81ba30daa3cc59b28f2088c4575479828e31ac0ca81eb03da31cc60e813701fe318aa3bcc8f191616d41ae836f0472051c1b2814918de0984122891f044231ac0b8916d004631dc1ee8c7b00c6106c3ed491f828e052448f891d004551d61108c6aa8e705240a3916d18ee00fc0248c1d18c610a492884c11926176409b8c7303d6064a0a7c10f029d4e0e30380772705064e1628192a8e3195433085b0a547101c06692a2a8df1fb43ff46378e9618dc29c546d82ea05cc12f546b87de113aa34c119023e008aa33c50909f1519610a8264a8c70f6c1ef847ca8c3197c32985b0a8bf1bdc37c85b0a8bb15549d2945ba31615e2a2cc5a10b2a1c029d2c3a12749515e2068446a8ab14bc29484f6a8a7054c3dec7bd0af1514687390eb074e509c0a9867f017a127aa27c5672612127a835d06b1cf21074841544d884e1094749544ba0e239ac215907aa89306a413154478b2a167c33d86cca88b499424b5443a48e0b3aa20c07109f950fe2ec819884cf1a9c131c26706c6098a422c53f22822112a1ec66508f90c3e0d4830ea8771e04a1cc697286550de0818260a86b1c34881543387721dda5fec6f10de62ff2a11c54b284506e630281b8a8631504402542f897603d2a16c389226550ae03781b6a8534bac24c540fa81e222aa13c3a70aba1db2a12c5691eb5029622e80a4a8471e2c899526d8b4249b2a10c5470ea51fde3a1870f05221fdc3b5541fa4ca1412a0ec0f91f294ebe39d93af0ed505563b790e902a9456605e9158a83715b47ad54198baa064a1aac7ed06a9505e0d48260a82b14f42ba53a58aaa4e92a09c54710890aae1a9821d055550460d58022855b0d34156540f9066131aa06c10909ad502e0d9922aa813198c32b85b0a7c315649f0540787361daaa02c3810dea1d42a01c83f09ad224e25b870d098e224c3b553cb871e4f2aa00c183059d4ffe2fd8622a7fb1a043b653fb830607fa9fcc29305a54fde2948482a7eb174c1fc53f3835e0c229f8c55d274d4e8e2a2873b27461d429f7c52f09054fb62a5875ea2370e0488d8750a7d71fb43e053cb8a964f2a9f4c1b907fe1a8424c53e78c0206e29f2d0e70ed94f8e3d3887ea7971e1c9e553e18e1a1daa9efc23327bb17540cb53db83064f5c9ecc75504694f5e0c182d0a7ab201451353d3882216c29e8c70f17954f3e0378022a73b16649ce53cd8dde1bc45d753cb8cce44ca9e4c82d0ae94f1e38793a70dde4ec29e2c2c70cf94f0e1d3876b278343a40a953bf8bfa1c9a9ded1a90e014eee44281092219446e88d82aca7730b5c9dbc36904694ed61b18234a76715143778750a7631cec9d7c7a311314eb641984c2a7571c5c3b553a982220ba29d3c3a1274b1c3c3b553a38f46222a41fc83f113922362ec8192904f2234413846ea74308cc9cfc2130ce54e762d386729f3b0424383830c9c5b06a412f4e2b9f3a38b403180611c5538b67ce8e4700be38b27cec05500ae01647ce539b8b8e00c29ccc5cf007e06529cbc1d70061458621e9160a71b172c9c65395808604129c9c5f30345132e3f9882f09953c8e0378f22a723179c2dd938f8d7a184a9c6c5f50d8a18929c5c5630ee93c862608f209e3f133c16d8f1e9e2701bc7895389854205fa860c04921814e1e1ba93858dba0a7a9c1c5db009a4d429c0c1bb21fe4aea9bfc07305ee4aea9bec0490bb20b340cb537b808e0fd29bcc43307f14dde21983f4a6eb175c1fd53738b7600c29b8d25b089d4dae10c8374a6d318e410c53538b4e165c38052f78b76178435a935f00614bd602b90caa52707ac382527189d210cc8aa52678bb601341fc526589c2136c29c50af849a121a74ac5e125e916162c28e9501c642ba86dc04b1135435624592f6a19717b493250c183f2173c84bc2c3032d41561529054a0fb171c8dd50558b8a05fa816c3a902c5403e22b863a9f830a4c1864f8f847e033a7a8c04723013bf640b84009bdb17e46f5c4390c4d163e30381ba8b0b43046f5858f0b0a070422290cb039e40b403492b49bd74b942c2d0c10b1e161484b806b08764ab22c2c58f007643042c290551bd617942f990cb205a11140fe92669bd743042c290551bd644fc8654deba6d637b40348065205a3d44917880310be37aa6f6c58f007602349b590c1082e1104857907d1a36435486d885e9bd742bc68dc6bd083e184a2c7cefd01c2)))) (q (q (ReplayFast.packedGroup 6 0x521610f8d1282fb14dc1fe817ca8fb248c29b81470a5a05240b8803f00460f7424b94530292051c8b68171124600fc011947d01c231dc63784190be6018c0a4803f028a033c11f840110324be48f081a2a8fb0f74a3dc0e118f5514ea298d9718fe51dca3cc0d3196151de1b7836502920514067947589220982a29cd3f18fe248c0bc8149028a018c2f980d31962033c11f94530006070c0d187d50fb21f2440b939b1fb235ec20b947380824fd2a29c5f300c6051c0a4916d007e35ec8f081a30fb2205c7ec84170836023c0fd8db2a7870ff46924d598b921b046ac53738bf6189297acd7f084e36ba953c2330cf149c62ae93c29a87490c0988cf699d70d941b5917f24860c32665cccb026233ac9218d42a4af078c6b25229804e00b463b517383e618926f2c5c90cee167c3114d8790b2068a6acc5f50c45353e61d841b186d352e6a58429085635ea6a5cc3f084a30da64bc45f254d248e4918c9699e3096c6854c1d983a04c467845a78b4e19ea692c5370a5a1252687c0630fb533a60ed9372992701642014c678c62479a60ec147028a13a40934b3f828e03fa59cc147029216b49144b23828e052492b49558b3e19ea2c9c79f0b25193e2e486c10c4512163ec88170809064e21f862682f305e464580e11b6d05f6296849682f30d741b7823902f205f4491819318ce064c242804101c235ea242c5250a6e01042428d4a8327009429b835d0a4a0dac60e8041007e00f42428c771a4a31ac0c98c870bea193c77e8c83088a492c0fe8c73059e0cb459b464f98c631ac63b835d06d625520c9c1db108e1f3c406932518fd05f60bc800d001e0d741b782390a6e14b41b285250a6621f40be82610c9e070459181d903ce078c59c836b0a6631ac6438c730b9e17ec94581929673037459141938b62064c3724b23992e0dbc0bc803f1a4a149429b8041090a0d7411c8efd13fd255664982d709820aa459c464f82f200944918955164608842e091b30f96219c3278c4f0082362a327cb230b82088431786b10c9e325c0208efc92ab0d741b782390a6e14941f1848512aa2cfc64bcc1d18cf038461f4b3f807e31ac070800292ab16fc012822123661f2c4338b3f12aa323a59fc5bf07c618bc3588efd0c9d2c8e591804d008230aa591cc37007e344a491c0e301ba31fa3f1ccf11ab21b5617b92408d07051c0a281370262343c67482f7024910d62ab945282fb10d40be8149028a034c34180cf18411a0e06e843582fa0d741b7823902f210d46a78d250a4a14b429b853310fa00946358c1d0b8207648d987c710061f8c34192f518dd1a0e31786b118d6170401281d923661f2443087c702da0034007835d06d6319c64385fb03e6454c639868318ee0f4c49187970daa16c42e5861d19260b441528b3a924717a42f58c9718f645fc641468398e631ac0b6800d001e0d741b5804b0b9a318c16785b105461b544918b230f2e17a43418c970e362cfa633c5e10c2610a42118c7718f6320c025927118c604c463347e386ba0dbc11c8149028a361c563417d86ba0dbc11c8179086a353c692817d18d61f8c0e081db0386321c48f8c6e8fc717043588025028a46cc3e587e31022318412392f1051905f6292853702f20104242835d06de08e421a8d4f1a4a05240a28de522e605f43e5886710e6034c0678ca8a2e701040a481451a2611a45948247019e32826f2c04122e6344c2348de4a2e7070402081db038637942348d83123e34da6f2c2731651353e6928c8f1a9e010406e8c4e9a9f323c29b8525090a25546c5443586ba0dbc11c8537028e14940a4916d090a10d46c58d4b191d247e2fd81ba886b149429b8149028e45b42428179007e0d741b782390c5e1ac448f8d4f183a10d463781bb0bbe17ec64381e728e510d60e684349a9f088ca3d8469165209cc566491f807e05240a3916d123e51ec6a5c22312ab11a44ff491f83821ac4317803f183a10d463781ef190e1784a394435848a17b402b886f034505e61ae836f0472051c1b28149086a247c0b8817922da520c01183dd1a9e352c1119479191e31dc63d8c6f28ee09843588245190e25540fd8621183a10744a34d4b86de0d946458de5290a09846a582451169353e1ae836f0472247c0a4814702e222bc011491f886a0d741b78239028e0d940a4891f04c205cc0118d25115d247e692891f102214dc0a3852d0292353c0b980231f1f0f7424f4d87848e033c6304d259a4a51d46454d25843e088c6924d4f9b0e091c1218d4e9b0f14dc29685250a66328c1229166902305240a280ce886b0d741b782390a6e051c1b28525029251f46c3881104be521c21a817122da520c011848507ba3e3c6378c6118ee31ec02d91730836107464381fb18393e3e1118f8f123d10d61b2835d06de08e4a3e881104be361c29b81470a4a0524a448223086a247c01183db090a3e3e7c784691a6e090c654548998de318463582430442247a21acd8704460d741b782391b0e2044a3e94871206167429b852d0a4a120c24b8f8f086a3bf2a43d47d0a6e1494a448483290d520e0a38149290552260e094889023361c1ae836f047251f429b8525090620440e09487291331bc0e181cf18d64d846435487828e05241118f8f1dfa119c8b68d3f0386000a408c491028e0524a4382231f1e3bf423383db22da) (q (ReplayFast.packedGroup 6 0x984408464f800e014c0bc85370a5a17e43f1819b19aa10e432794770935328e006800f0b920d7429286310d8216c43548d2f0ce602bc33a47e399461f8c0298007020a01140218179199633560718dae99a31b1c7fd4ccb800e17241ae836b22fe490c21c8c1d059e33ac0718cd50006370467b8d5f174b0a8c1708ba49947014c00381050086332a3f1c7e300a6001c0828043008e109c97a8d4319a930760f98dec8fc7001c0828043008e334460e8d7e80a701e40bc892300a6105c2f78d4b00a6248c0bc84170bde360c2138db28d0705c4022802280a7014c0718db284af174c023933e80a7248c03c81790292038c0298025005a00ac6db80b9045e095a029c0e300a6450449180530d060f746438ca31896011c02180451b161ad43f14ca39246014c07186831946051c0a4935f22da000c6dd8d3f0b763e629afd47701ae32a2651c1791b6e001c8fc468381c6014c341807119611a0e071805322821a0c2dc80e300a651dc06b8ca31b763e6602b87da8d07038c02983dd1246312c0218cd522820f74625804500ee16e46438dbb1f32178435a886124a21f243415141892232c606b8cb09f3338ec6dd4683a7e21a0a3f1c1451a2633442dd8d8b0bc2184c43087c91f3204c43f14053924645040298025005a00ac0718179029236dc05c822f1fde344a029c079190e05e40a4805301c602cc058947b043608bc407935f04ad51ee22f8d211b6d014e0bc800728f602dc22f8053226234840718db6a8f701140038079190e086c02987c9108e34ee071825680a7014c40980e32556365a029c149028a016402b80531a7632b412d80cea7e303e40bf535f8f3e211a8a0c92301c6365c6dd85e5190e05e435a91411b6e47e405b8025008e011410d8d130b764d7a8a0c5e500b2321c9348e3a9b6f11e46bd4d2f9a5e33ec8c74d2f8a5a0d941b585330dca1d543ba4d218b7246ea67dc6310ee21b0c3544cdba2821d4a643c179038234bc67d8c871a4237640828077038234bc67d8d211bb20414643806f19b534860f381d91a41336e67d85370a5a336c24f4cfb9a5e36dc0e08923188e37640ed8c2a99b734bc0e08c870c02495c9bf81e703b233ec69085d51bb204140038197058604c466d525783ce495a697cd2f0382248c6ecc04527e134be6db81c11bb217ec6978c9b18b534be6db8dd9038207642fd8d2f1937172464d54798eaa316a699cd33188e30bc0e98c32a8a7012c59f4d658e460c4a699d4531aca0754699545383d207446a353f18baa08bc0ca4db79b6e478601d8007020905f60a3814902f936de8f08c7b8a6e14b40328c7a8f3300f407f410b82161e620bcc1791b6d4e5e42c91b2a7230dbc1ae8149016602dc022823499174acc83e4c4b828e05240b98077004505e6625817919160dbc1ae934b846a32ee29b8525029202dc058804708f9312e0bc8c8b0a6e051c2928149008a4d2c65d85370a5a125c03280e3189532ee03580711896036465d534ba2da11f48fc417982f2037c625417981aa32ec053806502f14cae2ae8152a51f16d40ea8612a36b43b41e0458f80ee163a647c14502c5321e0e681e71a8d31fe2fe831298f701ac24b4c778aba4fc4874919e98e705140b2492398c2248a637c5f308093186082806518de31840708cb098df034c06d8c7e98d700e42e38c6b273505f62cd859d00450416491817902fa323c0828c6f1b6607d47934c6f820a31fc0be8c8f18de3c4ca3c4c6f924605f40b991b5020a35ec2dc8c7f02f2323c31885370a4a11fc1b7814706ba05240e081f103da357c119932b00064e5c3e4886118de008c1ee859b1b2e19dc20d85e50d564802637c0031abe0d741b5803d19aa0b3c15189f6820b03840824c6ba24e46ea082c17d191e04147898c6e820b248c0be8173236a31dc647817906ba0d941b58145038207d40f881ed190e31cc63586bd084a041401e808918c60b3c1518bb302c61b0c1e84105807216e40a3814900460f7463d85e51a3621843e4817f1f320a840828c62991f248c0be8173236a051c9a5928f038207c40f6939128a631ac6438c8f18ee31cc01c85bb084a38ec43087c902fe3e641508c63007a0412a29c92302fa05cc8da934b251e07040f881ed01c24e4663f8d7b1b7636cc6af800325ee106c6d78d97037a1cdc6e0528fa696248c0be817306de051c1ae8149251e4e446d98d2507ba008c01f82330006076c4ed5391924605f40b98537028e14b40a49391007e514a9c8c92302fa4d2c0b991b51a4a03846438c77084a4e42a29c02325ab0f7424a528f84364b54947932aa5ab00fca41528f82e646d496a928f084a321c10f8d20a51f4f0c94780e1272331ac64381db190610ec4f2534b8a6e248c0be852d03ea4d2c24a532b98fe087c00152d5a90a31da64dc6c70c4905f664d817d28a651dca3d528f8a6e14b4292853318f6087c68b4c9ba8a6038464d51b5828e05241ed80410045326ea298c6f81b631820bec17d06ba0dbca3e823328a6248c0bc80e107fa14dc2968c6f18d6070c64d91b5251e321c2218d5909294a3e0e1841f251e4e4264dc14702924b5463b85d300820fdc01184170b56458c33b8c8f0d86326a96ac5f30832458c64792d52656321a0bec17d0b520d741b7947d046605e42cd85370a4a0f6c23f867706ca2044a43c69904c1) (ReplayFast.packedGroup 6 0x34962b78d24984717546114c218bae3082625c3dd18953566026934c9a9f0e24a114d4b83f64e626a3c443259d350e03b91549a7f0ebc7ad930d0ee934ee1d3876a9a6f06a49154d2f8ab24eaa692c3b7019a057a68bc60309da1052689c5550af1342e8d0847e99e333c42d88749052e43e267bc29518ad33c60d68693223133ae3c18f5a99ab04848e24cd18a92163265ed19302a132de24d85210b1932a62ad810f02a1328e22a854d0ce2120a650c579192f462c3b54c8b876238b263dc57107761dd2631c695017531861b48359030608d262bc26104ca02649e74c5387164edc1684c4f86fa4eca61dc06f241930be617849a986f19c47e64c2fa42601c424a4c2b830608225bdcb7b04ea09e45f34b7b971a0a2c5bd4c2787763fa2611c045045e066223ac47108ea14e2176c5d118cd0bae176834d05d5121e02b84869843012c1fd4683828e05243414c1d89ce1caa5d2c5d12549203e154817e8fc7018c74a479fa2623482327c4c105522bb2029d31d0345009e0138053188647846438179028e052432784170f3e04148fc80b11a76117c23c821b101e05cc01183dd19461f8a407d1e102921e7c08280b1043605e48fc847908be34ec3278417190e0514407921328ee08fc645812f192d203e3cf810523c205e469d864f082e47e423c81490162086c22f8c870fc734940978ca08f3f193c20b91e100a605e4296853300d601a4032806709ea248c8fc8d3b08f2041c0a480b1043647e422f8c87025e32a2327d1e118f60232097c5c718c5014e029864f00d610ec3f140538c9e0f740138c8702f2248c0298417087210cc61f8c47186e1af42dc812f189600940218045184630ac4078c530ba21e7c4308e3b0c26313c2f1863123ce1b6462b479fa2621f248d58cb108be086c05b412f886630dc21c8c470b7230fc35e8417185e179c8be92011842217c401849100e230bc2f38417028e051462787db048a017c0d08407184e0b6c09740538f3e009c49181790bde193c0298d4b188d014e49185c90bf22e940298622974b172449180071ab2010c6119243184e14dc296849b28ee30740998c328f3f009c491864f07ba05e41ae836b0f3e311c2e49243184e30ec038917f28ee315c6258c1d19aa010c6198ceb1856308c1678ba4987714dc2968d5909351e7e0138179124630fc2f78c370c9e321c30486bd0f3e16e40038cbd10c238ec3098c4f0bc647f42738c568f3f248c1ee8c8702f2312c65b464f98c2009c327879f02f2248c2f78d4f186e16e461d85e5190e14dc2968c3f1a36217c8db8495092e3f646978c2e997b1f2489885b9004a010c02283e918464fc46154cb780a634ec1018b068f3f1e7c0138c4718c3193c29b852d195a1f8e95681048c9f1e7c64385370a5a105c3f1844123c231846ce864f1a8e125c651c5370a5a34bc24a464f994605240a28063232a32dc32780ce994701a40328d47232a32da630cca302f2052467b8c609947318420b8c870a6e14b46518cad80ca125a654cd771a6e46546544ca3829202cc22f80b1043614dc29685250a66051465185b918c6345c00185e51a36217c650921323de33c424a4ca38a6e14b40a28d771af6344c2f286bd0b76184c42f8d2523de484c69b825b0929325e6bb8c831a6d322e29b852d0a4a14cc68b8d0b1907018c6564c638072328a407cf2105524d723f1c79f124605e412b844a8f3f05e429b852d0f3e1b0424a479f804e318c222843f186e30ec20b81790b92321c3cf8c2f0fc618c42fa880f0c4a07e4615803923de1f1c4038cb1192e41f2407c5f502f218c40138445087e30dc4918417190e05244078c83045e0114058480f9246172431281ff045e51e433a479f804e318c222843f186e248c20b81790b92321c66a880f0f3e320c9508c5a990730cc6158039028e0d741b582d118a641543e7880d1e424e54611479f82f217243cf880f8bf645ca3cfc445004e10fc61b81791246335461584170b92321c6418c5b0eaa322c407879f1962086c6684c8b807241f422f92a4990730cc62b873518a5318e0bc85c918c64ffc0bc8d590a6e14b46458c83197934966bd80db1951328600180db194132f60138c8702f2248c2f787e2996300e42e391b29917321c0138179020a17bc645803b0fc5322e0bc8c630b922c8c3114c8380ca127a631c1790d8234923f1cc3b187e313c61b8c2f0832458a029c149016200a633480b2804f05e40298027082e35640148d2486cb01c4a3b4027804e32f4014c36507ba312c0149477196100a60388cb0804f014c645802700521f8c9148c63252a320a3f1c17906ca322c015802d1a7e1f8c6894d3f82f20d9469dc14919ef08bc0584c8b99164f0a66ac1ef1bb1322e49183fd02f2014c2e4852d0c621b0466a86730cea117c1178cf70dfe34bc0718d3f191636da697c149028a096c03780ce9963038c6584cf780f234ea66ac365124605e40a480b30ce202c2665c01723e1328e8dd912723651f8e23c91f88c9f08fc65643658c9e34940bc805306ca17ec2968537000e0414651825b0c9e125a1b2c36501c634fa1b2c0570c9e001c082817900a6321c3f183650bea328c11f8cad197b038c6cb4cad8be645c21b2c19b000e0d9406b8cad22c632f23f1c007020a011c3f1841d084e365a3f1cd77084235ea1b2c36f06ca))) (q (ReplayFast.packedGroup 6 0x52cc16786e701ee06bc10495270b621b64186929114ea048411b854514fa18f43efd10523961d3a0d7c38b07a205cc0a288d703060a4c79081b1035e066c0fa94eb0fbe09e454287832a1a47dc08b830d02be1b642b587268fbf0e2c0a282932966235c1e880bd02ae0c3438386d90b62174411a91ff041609e454287831fce2a2433f83a5049e1f7c3b45523868a4eca907c183241e08242fd952322a5483e1ff817300d23c5c8a985a10b2a1264a7588d7241e1bec790520f86d20a54907910882b7056c0b2554b986a07946245549aa4e1892a9ac6c50931549e1c59534aa4b0a245cd552380de548a0adc47b2a4a0a4ca93847b0716549414981450b1e01cc0ab815b022e06ec2d085a30b2a1804aa4837523ee0634a5155498a6a127aaa3c27904e62c6a23dc16508f6286a980c067024911eea9f818303fe53ac100838b07a24c0423d82cf24f20234310954584f22a1223dc14502ee0da41b6829518c24424363878f0ae2309c032809923f6008c23d9106a603060c0ff94eb04020e2c033815702b6023421e861f0c424c048d182cea603318424b86ff2601550e2fb8778aa8346949098238aa7f286c13989ecaa7b101ca9dc567092954e61b48232a9d7060c1c5803d007653aaa66c567299954de2b5872aaa6b063c2e582d0aa67181403781baaa630194a96808aaa5f17dc394552d8012033a089c55b074e34bc08994baaa570e8ca7d5529874a4f8215bc2b706e9549e1868605037601bc1e55525836e50aca91c07307955486033812aaa3f1fb4175551d807608caa8dc0cd04bd546603691a4a1d3083c12f9119017a19fc874932aaa2f063c629530f80ce4c3aa8ac0692575544e107914b0f1d54463a49476aa1f0044059550d846a0dd43a49408aa17455432b8cf0aa131d242d85507a3463492a82c67f0fda22643b4550384120804a80c06924193c5e0348f16a9ff033490454fd807a0b52a7dc68126ba43a68749426a7e704749f954f98e0e19fc3b454f78fd21ecaa7ac3bf02d553ce0418c5ca9e3490497f54ef841e452a8aac66322a9452e1db914aa9db043417454eba2120da416754e9810204faa73c065079553962ae919ea89f01cca2754e3a30a13d2a70c3b1041e0e2c0c18335035208d488c86c10401537e1ca831d078122262b883bb1111537614a80eb059d536e14a82d0a9b30da416b54d786fa1d42a6ac7230ef1452e34c914a8497092c3b454d38a9a4c82a68c5671a851dbe383867f0edd461e0c182368d471a8c8c354cf8ec6517c10b947aa99b501427a54cb880e1122a06c707281953263ab910728bd531e883918ea98b216c9fe860504c1530e0c482cea91f0ee435182610c0a48aa444c889291e48aaa60c75505a952fe95c848086a71a541a94fcd8cca3f326c3c05f1b0d227e8f0889ea97b101c24c440f881e13e267bc36106d233daa5dd0e902a13e7669d8f9d02a152e62b78699019a4b72a5bc17728f152d634b80baa2b3509c8ac932aa7ef14749fb547d8d4e51f2a59c74b04260dd2a58c56725b94d762ae935ca95f01940475491852e0b3a1a9c56d0eed0b9e064949084970d4c12582e6a95b0e8c0a954aba1de1d4a94cc0cb253152a60a3829521f152160639484a94f1c8c18653a38dde4e8a9f4d42b27d152960c691faa9471bec16854a180e606eaa4fc6fb05a552762a29104a9370e6419791b5195152662609250a92f18c411a549587160da415b8232a92712fc29c54918186008a444d20b111201bc613548f9e462224039815ea91b044409d548b86d20d6c1b79336a9130da41ad82d0a90b03040114f8f87be3e3aa41c2970dc926b616882d3009206524d5c9ab135a16c2a3ec3b9228951ee22d863aa8f30a540115477871643e488a82970b612bf613e8afca8471edc09e51f18e4247c2a10c215004506ae0d580c704c550162978494a7fb09849e7826484d308541344cbb8a4a14dc65d8482a7e3011c2275337a22a4cdc1ba53eb808a48ca9ebc10903360baa9e7c06f25754f0e142827f159d4eae1398afca7334fac17553938306080a9afc29706e94d7605f8152a69b16642ca872ca67f0a5c16b423b84760b5a98ec375222a084c2d852d587be4b52947c38b251d4c360398888a5ef006409552f5850a09d456f52cf8dbe16c2957c56d0ee54406107838b004e440411952a5813e0862950c18d046d4a3e11a922f85620dd2915c57107761de2914c6a30b6147c638d85b0a3c31e9c1e051db87660dd28d0c18318c20b3a8cac2130c75464e1c5818318c20b5a8c6c52f08f945fe3239420a2fb062c104517387da177211dc369047545c634586910b613b1e1498ec6a2db159c24d51558716063c8a0c20f0469449e20384f88d1b1a3434985b0a18b106428050af8e86463265bc561196d1f8e20f87e2a0fb179c947504b8a7a131a155c37f0555346e2f28d1a9d7f109475f4fe9884a45f27ccc41f23b5342e1d293fc901f115468545c58b8a203a0a7c55b029d064e2e681929e430e2c9eb4f0383b64bda74ac06d255d38b602b90ae8287016c78140978286025a69dc55d1a7534be1d08d2e9b83158496e4dbb8ac233426dbc549264136ce01c907c99f717f467d4d9d80c64e4a6cbc5452809362e01b8f209b07019c9134d7f89d63c726bdc04b26f135de0e7922e9abf431439987372095) (q (ReplayFast.packedGroup 6 0x16642e8818b0e5216141108eca935f53fc4d78be10b620c9436c8edca9ff0e0cab58a40a9872a2493889d4a35f056c502500f870a056c80794ff140a45ce1418a84a01f056c05b83852ade0eac1e8900f292248cc058959f28da00740a4821528ca4d7c3c786c50d861a340c59173235d4d7e3a4935ea923010c02282d4a01f0e14ab7815b16be28141418a852922568c807549186d2085405880432985403e05b838507560f44ac5820903fe1b1c30b861d0d8a05cc132900f2466003c02194910b61562e1d5838502e20ae42ec8189246602c4132801d0292562c34655a3875600ec91980b10d325192ad0ca410e1e2a225afc15b13da2c6e13e8a04959f2d7c567828316352d7e13e828916bd5676ace8264ab3f48cc0588011042a5194acec25f26d3180495d5221a442281204fc09f26d1566e1dd85710ef2309c2788498ab33188436855978db218ac37d54a787760484a5353a98e224ea241fc83f09a5565625d8538ab270b4cac49591a3521beaac7c6e701ee44129e9c49b0932116c9e9558d8ab21c5c69784b70222500a7cec55d074e3e72ac5c74906e93e7687590e71f39562616785d905a5561e38384fcab0b15bc24c849502ba4daaac1c45b0cf5523e22a849b0d16523a9f9c3b327e5560614991daaaff0ebc1e8557d85a217544d6451787ca130c28b846aaaf70804104806922a555e6024957781da03faabac54d0cca1d8aab9c01901fd55c69f0889d0f8632a2ab7c15b2a8555b6090954caad70c949d18a74aad301b40925567866201fc09f424b873a439c3f4824b0fe155962fd9152aac70194045555ba64211f4aacc047246555562b5815eaaa7484c0039232aa872814a9fc26f143554962318db2a0a31dfc828941aaa370ebc1a9550f8c0a1ca2a7fc3af0f060f429dac3af27694dae29a80a108b64daaa7dce451c6a077c726548f89361a442d8947127b7175c23e53b58f060d4a97ac5f52a85483e02191fea0b31c4465ec4b70ab632f2828c69b2ab13066909800723f52e7695a803b2a1d2e6e97f92b500d20c4a5bac06500d2097a0adc15b02d52a662b7910693570da415c8234929f1d1463d80bb0ae217f4a6348fb8e1e1cea23dd2f508f5056e0ad838b15320ce40c188fb0756083c1e893db221208d414b866d0ce21d5416a92552582099412f801d18cd23ee1c5815b15320ce40c1920f0e8a523c1e8877f16ea0a4c79082cf27b61bdc37c87570eaa0dbc0ba8213046e4a44aa6830d036216c44d58727129e26cc88383a50ad653ec47d4b7582b60e2c54c8339291e0f443bf8183241e1d14639911520a219b432d86710eaa3c84a4482d5052e442402192552582004400e85b1276a557490685fb16ea2e745cd8c19064a1c3c82c82471e6d41460ad874507162a64a47833918e644541e8877f0306483c6308c53046e0b3ca5986f70df2010c07f8021002616c49da955d241a17ec8288b7596ea09e45ef5051950a2e76828827917394146192870f20a21ad482c53b5840207fc30c808ca41f1e24333914fa76a0f4254cca99229e483aa73c74507164a3c11a8525058a1d8a8a7c16507560ccca7f951b0c02453a907c9ed241e54929fed2ff29ce022a907ca990666056c1c587890cce3f343ae82c5046e47fc01d8007036e1e2456fc07f241d2b0e1fd8fff008e08ca54cc15b0e8a0e2c56f83ab07a21dfc63990f9222a43fc1478ac3163a2bd4387832507422a649fe867f0ed222643f682e9164704246924ac382b60e2c56f83ab07a21dfc3c4820f0e8a2c8c0bb8297158605949fe825b0c024aec00b80732aaa057c633851d2aa608d29fec38b07560f443a294a9041e48249fe85a32a7d554e14b838b031e0ae463387629587083c12f80cd158554fea42818d046608d4057925529812b0e56190e92aa534ce1c5818d2a392c8ea54820f07160dd401389230c7a4e4411a80af02e2063c5918d332a7e30ca699d119237e34ca591d55b00d22c8c95d555b804e18f42928149041e097c03294630045551e007802101fd2b7e0ad955b2ac61e24aa38adeaac70e2cab0d48f07a1557e96b9279807a49e2aadc15b071605941d6955aaabb1804354555b87a21e24a9255598d42517aaa4c38b0df219b43ae553f8bf65522a92c2732a49544e2a2874eaa23078c0f381cd2029542e33f9426a847508c3e054bb881212620adc16b02b6523e1d68164a8f719a43675381a81251ec2d8415b82b605aa92bc3a70aba52eca134c4780fe3a4c0ed8e4282b705940ad953f188e0ce4199914f0c0253fa8a7c145041e4dfc9e792bb27fa057c00b9555270214ac318928e988f453c0b24c33a4ae311c0f28c3295870a245615381aa22479a8a7c38b02b60f44a9f8173041e05149c08183046a235ca85914f0f1d4e061c5815b07a254fca898145041e1d1ca4790ff27024f3c0398c26aa7f54fc0b25557883639b2aaac00700220e2c0c78235046619bc059555385123062874c3a721d1554624884f8aa9f39440e78e92aa9b0a4c184553f82b6546e107951a95332a6463b8af4aa1b020409e415b82b605aa9d5cd090262339a0add3ab02b553ae8d28374a7570ce4a9f520f9ca2070c7214b8384e6286a014c0290465056e0ad816a88f74eac5c141af85ce0f2a0adc165150e0e2c0ad818308f605cc0a288d71436483c14981b11e42) (ReplayFast.packedGroup 6 0x1d1c0a2911506ea5794ad086630ae231ec3708d3eabcb44541ba82352b421b840c385b0a96b056ca5a8a2eabc702bc119559f8dc612ec14f424b9512092c4f64317862e567aaf0c38f0ce2453411e55df8cce45343ae54c3874e530aaeec1a9076243a2916c51d2459576e0d483b122314a7e1cd929eabb312f437255d7aba603840718e14abab3d1406b8e82aba73bbc06e8e828497092c0b555d18e920a741ba55a18b5a008414f55058032002c059424b849605928acd0eb21ce4562125c2550496056c517832d2b8e2904ad082910742349406681092412541417455cf94ea573637a854501f2446aae5c6dd0e01572633f8766ab8f083c0668c8aab8b0de4aa155c1880e1132adfc17102e60802125c16b049627b228ac3ad067e0f42125c51504aa092c0ad95c1143656fc3c49544ab7f56841c395bf0cce1d7453a810128b203e460d8f859f0a317c28455c3830a02bc11b55c1849609541c395b10f1256feaa28a1a8497092c28ac15b145d092e0ad8a8714362a241c083a5065a1bc4a5a8a412b420a449d8876b0a1614541258804a96b0cdc54386f1065a19f453a8101296956f601d80b2ab771654354424b84962212902c111240956e614c830cab6f1874366424b8e861c3c1255543873650fe19483c0a7af19943ad52218ff645ce87393e084ab09545024c5f8c421b4a1aac201287e081a12ac16b04aa0d543c4917286ab550c1d582550712056c4f68a2f2b6205941bf83d114820a448b98acf1f9a2a24ad09221016e1d0c1d0835498371b643944355862a03345a5835518be07c406b8c1a86ab452c9eb820b06a94f5e69293d7169553561da94d4ab630ea419b83d0aab717e42d8553f8a9a199499054378a9a199422a955a97071b64a2c872896370ec40d4833716361f0c44e8d3b284e1c1c33f943696370cdc1d3855d2656054405e810919160da469b425582ca2c6c0b5409f84aa027a58dca8716362e0c502917304de286c0d48b4aa87f00fca1f41038352040c187815719152e0e502953f17062812a5ac0f91ecd48161d08717240a34ba5c1c15b145e2e0c096878322e52e0e1968b82a7771e0ca5a4b8382b628bcad08a8914820a441d086f127624e9c2858d252776201258dc9ed16362e0c0b282892b6156d60d9825eab670bf412f55b1a9de2a12ad7c0452b5b173c0cb55aba1d6439c7ce836922b156a607c8a74a7fb02bc9fe55a58b9e08daacfc395078145661d39158aadf083c10bc3b7042d4d3e026934eaad7004c07e5507a70a03bc69254cf8b961bf29b2c3ab07a148a600580130115453611c8235008a4d92807c1db03b2396a5f0c04500860b3a567c77b29691d5e1db914c84d31a7491441ab8c66127a0adc16b02b655ac0d58339159d06aeab781ab2b4a55bc0d5815b04d21d5a5a1cf3f1dd2034473b49afa3463262134c29302ca502c1c683ab18e62bd43a2911516862f844d78d370352055c090811704d20c2a5f0c38d001e517c5efc2d300920b425a1c293036a553418581570bfa098a4d7c38d0526541c64c4757a01e56a40d58c732ad655bc1d5815b02ca1d5c4d78369052e0a545a18759071a1d1488a80cd0ade097c132910718ce19ac0c585c9016e0b54104803d17c12d0e0b2838d0ec6153405b92211686033474f80db1da92d0e5ef8283168526be3ab81ab2ade0e344d74757835655bc1d587550eae567c1b4838d0e8a44542b79107299d567e0d587570df21bdc1c687452b3e55ba5a1c32516852f7e1928bdeab3f4454066856f220e567c99b500faad6403aad4d56f075606ac1c683d0ab4f004400380b4ab4b1dfc09655a3803a003c05854cf871a1d8c37c86f70d3e09840d694ceab3f1a7c58e558b8aba0e9c0a8532b874e4caaab5d56f075606ac3c4838d07a20ce419981652ade2d7e066869916bd54de30a8409089553fe64c803f059d538e920808ca9870f0487694e4a8431a6496e426984d216bc2d2872684d309a439385ad28424d7a134c5a30bfa09a4011546d8a1a135aa32c571019a1154353849aa853101ca08c56729c52d2e0669410835706ac0b54afd95fa2d2aa08c69904c52d7ea148262835706ac19c8b5ea8170474a0553c18ba219d23f7c7ef10fd4a7e44f876ca35f05d40b98260a01f056c5674ecba84e0e9c2ae93c099330b3cac4819497c34a6412f80a528212c760d6826295eb1d2c94f469f8d3e1a942d849b38b3e19d24d7c2d305a20124a83496f823a045c0114217819a3494ace807304bd06ae0b581ab235e09f41c2956f07560f441498165042e0e1414982d105a60124ab789ed234634da10bc9ed035234dc10b830b02424bb210bcd3702ae51220d5c1ab22e646ba0d5c3852ade0eac1e88783042e1a640d54217aade056c06992212b4252e4a6141aba35e09f410b83852ade0eac1e88783201e248c0ad8165019a0eac1c2946d04ca098ca32836906e252241698049135e06ac0d6818b15ea16b44d9896f0e520c943878edc95eb008c99b80eb01da057ca9b86e4935f2c7457a89ad0e1e0c942cc85950e523b7210bc3852ade0eac1e88783201e248c8d795a1042e1b0c90c85850442088c7658c991dda0ae406d837504aa3a9210bd56f02b6059410b94b92441085eab78165201e03341c2956f07560f443c191af04fa27b4ad0946d04ca098c10b81ad135e))))) (q (q (q (ReplayFast.packedGroup 6 0xce4b1e879300960e343ac87551c7a0b5a113c04d0475059e113936b248e059c22586cd1fce3fba0b3c1670f12491c9b582272c621b1c30a861b0ae60f3c1e3958502c9597e3878a3eab0b0e2ca5196470ade033406180c902ae4b5424a90df296e06ec011852f08aa16c4aa680f523f647fc16694830e0e55f6abe8ca18aaa32841d283a1141d55f64f9807f066252d670280e11cad2a663d1873c82cf491c1c5936b044e2a54b1885730f26199c3b186f91532112c1fd845502ce125254cc5732c621e4c1c58667152a1d8c37b86f90e5e18544d5957d1532026498a80b295330e2c11c936306c60dbc109931d153252d2abec38b07b60fec22a84950a5a4c741b1823502e24e024d5c38b1355510e29f853d1321491e9b582270ae6510c2259649248d510e9b582270ae6186c923c16b070a1e241e79247167e059407f80cd052a5612484c90304fe24229b5c2272c624dac1c5818d2afa112c023804b04660da416785730d9a199ca21557da6d606341c585732c62089c54a86c70c2a08dc11a804306d2084c167957d28870f3c3c9536b8ae6089c9b5844b07e2012c026816b070a1e24a21536b844e15ccb1886c70c2a186c9b580cd02c95646538945d14754dae006800f152a59340a2856f092a437c2d882972afa1e4c1c283ad26d555f6006800f071a517c3b14a958a3a2a52a88c9f30aaa15e442590e713ba54a44f555098aaa3282923c195248d477ea8891df039e079472251dfaa2239340e58e5a9c1b477c0708e0d0e6e3812a35c54d08f9326607f8c989c7b0a54b2f45a78b32169a43ec65f0cca0fea113c407081201c4247848b07ba15cc0b5816518e60e143c483cf078e030c0ab925b2946089c366844f0ba60d9476194b707f63f9ca3891a92af90d96005946b009601342a7965f059d089e066858f2946496c0618407081201c4247848b07ba105c363861b25725644a5b81af06ca148c2a7947908be1204919821b044e596c43e80e3000604bc834487d9cc604bc71e4365a946123c24583dd2b2603b41b2887d2a1156460059491297e153cb2f959300925642b2fc36d052e524ab2ec169019a5872b2dd65b1c96070c71e565b83b207347e752479932491c16a5659a2965872a21c3cf28860b52b2bd20b09e5590e0b89642acab09fc13a891caca72f8405c49558b2a2552b28c237046a47fc1b48be0ac9f2f84059477980de1de2b26c009000e033ab25c9e70156276ab24c5d30d992be656c827515f14c761c5931ca97f52fc3665591ab220b42b23c5410a7a29e2b22c1830cf5590e0b981feac8354dc8a953e9a102427c2118e768ef315b49f4933b076a1de277ecefd02f14ee61c593b8a307460c24a563f8ba60fcaa7dc38b28854c4e1b0835705ad48be01e82d68f7b155c3de8150939f02ac4e74fd1807e52ba0f4c2bd245d074e3a38293262507462a98578838b07140e981d103920784a7d41d3838a07a40e994fa83a338dc0ea8fc8838b07447e881c503ba53ea7e8d015038e396a0e8cfdb1fa2074471f56278bae1bea11dc38b008e012c11d4aa3ac4e2a8ab1ec1f10a06113ab1dc36906b60b5ab1cc4150b4212fab1bcf0300050d961b290d4ac6b13b486a563380da01bcaa656318f0658be2b9816aac5b150429f8abcac5709bc5c0561dac3a58aa5fbc4ad17ed51e688a947906e92ab606b80db1ced2a8e551826f155958aeb15827304de2b22b15cb2704fa2b5a813c2470486409aa48cbe12922491c2e885cb0d9958a62d085950df5528e0b8817729452a56290849495232a5413a828515212a5655682731529528e2d7859d2945442e627837d2215589e13f8275154110d61d1843491df23d447794131201589625684a71715588e2538b00980f150429f853d180d588679980d71cb1587e416857cac3b09fc13a8285158d586e04084ad085958661be93a2a93f5624a4f5617964e0e0c5c352f780224bdab07c5ad0b461cb20a6c3a302820532a36d46d1009488e0a2960f02bd09268df85f52445053687587e90fe2053412482e485df0dd4177825eac2b043ca11511d8b924472b09d0471dbe037c72e5605866e0ce414f54b5a96a58142d8552d80ca54b404656118bb21c0a0ccc5d50331583eb018374ac1b581cab4560b85f60cf2b01c3012c05582601d91faac0f006400980cea59f441c9678538ac0b332c00e80cea8331244223488d911a50643ad560381de5806370829eabff094418955fd80e64542125ca850512092aafdc1c91cf14d761d2935cab570ec4ad5556baad64b5a7e1c1331f8557e60668168abef048469255f5897214e2af9c4b909e5569ead392aca387180c8e150c98e1a4322af8c0f9220957be3f694ecabdb53943e087ed0e1e53b6148831929d957ae2ca85d52af555c61d39570abd300f422555e7a23a18c4add4c37871e30daaf1c1852bc557961c78374ab9f061c10055a1846618c4aa2c5d50ce552d600d8015019d33ae388873a929f0eec3a38145222a253c899425588ae14e2125c16b02ca0954675947d049533ae0b294b50496095467589ec85d30c641744ceb8efe31ec1c38c3702b656c44448a1b2a8a199c675875d04221b6438081870c3a08dcade8202929f196c4a754b593da52d40ad8a2f14822a1c18d82912b9d34fe31e823699d715c467586890f0631ec3478387075e) (ReplayFast.packedGroup 6 0x1fca67bc2970d3e33dab43c3890f123f32b42c6170d995a0e8c5857ca87f0de4a1f56818efe18b2a07cd970dea503a48fc06f123d59fe95c93148927124c24c4863aa66218ab3ec3a52a1159ee29e8541162d59e619b8102a28b0edc8a24fe9839e3fa22e2c0350b89576614e95d8acef0dbc013863d06ba08e28d7c02b0005315e8d78c56a88b159ca2254518aba5142449c55911251fde1d087f699b7150466d4b6b87422daaae8c1472ba1545e2e59516a94b1554a528578aceb13a49f551838ace460ab39c39b072e0e545bc563d87ba05ccb1e50279cc610947424f4985a2436c1674f2ba04e3cac1228f48ace30e0c3a8566f8aaa155c54f566986ae0c32b2cc52b092d059e0b3930a886b02fc21a5651873232a2b10c073244d52b605f94acab27590c313559181ae034c06d8e08aafb14ac29a849aaaf30a4ca4f54dd8ace13d2610cc21291137fe07180e11bfd4fae03a8414a703004400380b0a047181c2d84b25808e0fda3c9d3eb1c3a03747514493a2da10520dfc1e1038e408a0b3c167270215cc2844167964a1b140df85732c62059c9c084930d8615bc92d86ff08963ffca6e449387161b0ca88868b0d2215bc0a283cf0e5e1e4c249925b223d4e060b38aad955a4a840718e1c844f089c1fa4f8f8b62084c9c04b258ae62c942848f8ea9bb0e2cb284f8f82ce12640b3856f25ba58bc3c483ad079e06fc59283cb24120d947c78c2b23be588c950caad1e7d3e3e03a838b294615bc96e8f8f0d8e44f424d811908ba008cb3792a0964b059c2b9849924b615ccb188167037e15bc96e94bb0936148429a845b08ba53741e7878907162c92a6ec38b0ade05143c986672a22124aa64c59508294fae06980d71c1506fe0b38573037e53240b381bf0d8615bc96e93eaa9931b0c92d8498a7934f2444e4c97992e15eaa52d3e510952d3e1378b4ea92309d413f8b3290c7218c8e281b8a76f117424b532d86c20d5c168517da7ce06ec1d9811d07950d961ff8cd51a8506fea93814502ce58c42b983652c864edc36286990d221a2c103820922fa06240df83850f120eb41e580732346454c1498cd5293e140c9af932d248d06fe2b781450f261cbca6484930a3e447c1ee807723ce06fc9059482a76f549c1b296430ade05140b396310ae64b7424d84990d9a148429a845b08ba17e42498793070a496c592d66f248d124e1c6849286cb549c2b7814502ce15cc59286c50d321a2c9db83850f120eb4a5183cb06ca142492d8503092e112c08f811907be117410c802326be0fc48b843658ade15cc1b293eb0dfe2024b108aad1e8e1cdc7a553eb816e491a1b2c56f028a113c2268d590912101c20594dd06ca04ac14989aea76f4fac5925283803602c2592c56f02ce126c24c86cd0a4214d422d8b25075a15bc96e80b70d9a12641e59243248d2c962fc856f028a58c42b98793071a1d8ca6481752cb1124ea64876282cf059cb1886c30d8a1a64348868b164a58bc3c483cf18563c4c2498491091a15cc1e3816523be30ac1c595110ae605140618157276e5294284949127d24084840903f25063ec2a52d54d028a591c2b9844d0896551c2818749097213f429c870708ee55f29dbc38b294a153c9db836906e214e4ac99579046d56060e181d91c9154460b89668a94b0e2c11a94a504714fae34c961c964b15cc0b2962f0f12549c1c294a3078e059c04f868b0d22124434c86c50d8658c40a2815726be2c94aa393eb041215ccb238f1323be553443894672a21551e22583db07da16c2592c167013e4d7ca9394a30926123434c86c52c6215cc2a78b25040e08240c58f2322e20a4caa39592964b3c4caa688711649552e7ff844aaa4f0f3cb1754bf8a5614d424a5491895a038c72c8e311c964a0c7374e0d87fe081a592c0b71c1a15f4425884d21ce43bc5924e0d81c638329dbc0b3031a4edc5f04f0388563c0a592cc07164a276c6039590964b09f41398b2528ba2cca9b5c42920d119560a295808477552c0f181e71acd059e11d81670ae658bc32a8789078e0f3c0b28fe708aa0e2c2b780cd018603240ab92d5092a52440c1861d03fe4dac1ff54919fce17e4334838b297e189ca4894b72a4d1956985823b2c5e1e241e7816701860e2cb3785730a12195443e566fa92202cab36c04707f159ae73b8fb102623dd2b34c1750469599e2ea867aa7d7499c9f58480accb39dc7d88135207d598e31e8026acc348048908d20acbb59744fd827513e9597613f826f14215646ac89413148a4e94547563d8c0e51c2a02d40509f9588e2569622ab0b0f9c1f9879b0bae0b529b5c2932a9a0c340f7913905a108ee11d857302d60e143c4936b292248ca32ac5730a1219529b8c61722a54dae0b38509248d49862e892610cf5491e32a887d9cee037477447f98b96173c168465581c60384705423b8ae608ec19c816a84770f3c2b9965c82cf58c42b981670c4208ec0c186cd0412199c19c8792891f44b43a842518ff2200211dc1670c4215cc11d844b089a58bc19c82091ffe1154a9e85028477059c31086cd0c7a009c2b983dd081208ec1c283392c86081c247865528e221f49af8251254921f61d483ab07fd123e19c82091ffe4dc211dc5732c62059c31086cd0916123c203823b0f2621f49b84e3d8a7e14f4533423b8c7a009c0c482090406)) (q (ReplayFast.packedGroup 6 0xdb41848aab0d020dc41b382610e8e34f46d282df16f11a061b8836704c21d1c6778ced1aa20b842688b7317ba1a045ed4cef8e8e47cc16f87d9102e5a546808b79848a2dce5b9870d16f12aae1b8836704c20db41848d3519de35746b582e309a22aaa64fcd93083a31724c3c17106da0d9c184805f040e173c0d0874b0e925abc2d88207193e14ac29883dd09fa0db41b3830919fa261c6828cf518b236a420e8d9099eb1d1c67a82df05c633ba682cc311a7a107469c4cfd87ba0db41b383090382105c3108cc3199a355c295853107ba13f43a38dfd05be33d64ba870d12d533363a287470b161e3a661cd3519de357442a8d70993f0db41b383091ac635141ee852b0a6213f467c874705ba25d44b5870d1ba5261e295853107ba13f41b6836706121d1c4b38987131a1c5c6b88d5505ba34125b6cc451b3610746c041a18e921d1ca97418b9b0210946d8405f8342017c20b818b24ce1cc2555c24516e5214e6ba87371bf91cc6398841f084a35e2398cd99083635f20d0c05f0342105c01f91b0834307ec0f68d4903ee359c67e82dd06ce0dc40e0803f00be105c0c58d9f06da0c24429931f04be32e4121852b02be2aac3ec88170be6018c943418b80d6017c20b935680bf07dc0f681fb03820d9c1b6927f1006062c6b38d4900be33f43988d9f034206f421d8de106162db4b3a4731831607ec93f81ed23de35220d0c1fb0316372a02fc05f10a60b748658d9f033e5aa46ee418ba4fe46dc40181f70382062c39885e7034233e49b68d62834335dc2f38cc319de327c6668d0505be3f940d08cf5048a12446804ccd837a3f6467a4cc38bce4db49298d71037a3f646ae473183da062c93f91b719da1cc4b558d3d00c21002398c1ed007e35140358ccc831707040f681f72d3e218489887310bbe179c0c596aa8e63070493f88030e921d1c75d92171aee068c0d2823f05b6330c8b3860309e21cc28b3d1b70382200c86581a505b6068c11f8d770a6a1d2429585230e8e14c4a3a87310bfa3ff48b35475899e100c7fe8cae99870b6c0fb8cc31ffa329a661c1c124fe200c8f98ffd1985485e75d81ed24fe46dc90b84011a79485e0f681f71a6a51d4b514ccd887602320c5c1ed07ba00fc3a5874902e25abc2d88d390bb2062c6a98d8b242e3332a3ac1bd1a893aee0e081ed24fe200c3a4874728ea3aec30181bd09e21cc416d8d451aee068411f889519693aeea3a8001038207b40fb927f2d3e218489888032d62018cb5996b72d7209146d285fd2d5e35e469096a508be4c9475d8da318fa08bc92656b98382068416d8ffcad6f0dc43a483670e8e08fc13081a10bfa0b6c39884eb1b355ac60f6947503f649fc8db837106ce5ac41308067007e02342fe96af1a7a017465287490e8e5064b5ac4eb0e4d5ac669e805d194a5ad444a547583da07dc93f91b7100651d4b5896b31a7a017465256b39aee018c65756b1ad660704b58823f2d6e018c0d082df1b515ade1b68367061634f40ab81292d6b133c8dc56b186da0d9cb5856b39aba018c69a56a59a82018c6cc547583da07dc93f880328ea5a946bb8cc30e6e329aa3ac36d06ce07b40fb830b06e251d47fe56b186163ff2b56c7371ac549fe42f81f703da07ec0e0969f1ace3524b568d9f24fe07ec0f681c103ee217cb4f8d492d5a367c64181fb1bc25ab46cf81ed1a9207043a48747048a37748e082db10e15abe3a5874902e20f6c2ed85b0ad5b07ecb568de1037a372ab56c1fb03da07dc1ee8d670e961d241b3836d02e21c1c1858b6d0b62176439a8ddead53090c2488cb896db352416f837106ce17fc1308ddd048a2db4b50c43b1b955a7e3a5853506e614ac29181712d3e0f74b5485db23865a82b54d6a91a6a356c2f392010d7a3582b54c3dd0e9614d43a483730a56148c0b896a9238616c42ff96ad0e6e3642b56ce3b0e6e37cab54c5d50bb25a9c2f387391aa55a9e80087391bd15a7eb4f96a72d565aa411f96ad1a7a34e42dc8d1b1a815ab66418d7924021af46cc56a9ad565aa46ae8d5b0b72346c6b056ab8bca179c69e56a98e961d1c80096a90bfa1aa435592011b1233ec6c956a98e6e36446d485b91a36370ab53c74b0e9205c41ed85db0b6217f4b5056a59a6a5a8e39b8d54ad435a846b18d7124b21ccc6b656a18e725a8439b8dd2ad43496439b8df6ad3f5a7c6ae8da51c761ce46bc8da724b2366ab4fd69f1ad61ce46f896a11b1a49646e756a18b72346c6de569f8bca1ad471d86130b6e5a7c8b18d38ad3f458c6a992591a895a762dc85b71b1d5a6e2f981c30286216465854d78712535a047c06903e2023ab4cc1f701253b1611091b280a7016c0e7824300a5336e1108ec4894b12943238cdaad2f17d43008202ad2b01842688404ad27106423185bf080200048dd40538bce014aad9c3692b65215e1cd854110ad5a4634090aead1f0e0c3248cda8303171c0c051ed8be647b2a03c069257d227e44f94068a4f149c2c6568d895a129c5fa532d870a4cb41e84c978aaa325a0c0c18107d55a2e00190b5054a411a8a7c387229d5a261c4875c88e714f42a9847322091ef6086839f0f79535e3c5875e9a270a44902485786fa344ca84884d10ae43bc3d394d70e6a0f02a0ac87b29ad118637785470e8212dc2a994151096213441890ef09861d443a7834908c2) (q (ReplayFast.packedGroup 6 0x64602c837106be06440cb85d5047107be0f78097082e1bac9338d848dd707bc20b92670e921d1c6c086810dd63642340c7370e66356c6118d8e80bf3144618837106ce09840e7805e83df07bc2128429082e01649228c4083df016404b8b731892105c922409782e2173c682405f848a2b5202cc70300b2025c0f78d9f03d6357402f868118561d243a287392c22369a340c70300b21a0406e8c7d008a035c9198cae8e0705c404b87db0bb21c0c0f581ef1b6a3584555c7391b7d25d66b38d5b1ada333c35b94988fb71d2c3a483dd20451c0e071868180b2025c0f581ef00be1d2c3a48171189230d461e83dd0c0e1a042d8405980b2017c04b81ef189207ac61a87490e8a1c0c39c86fb18a91c0e04b81ef00be016462481eb186a1a062ec873918a9016602c809703de25d202cc09700b25abc30286810e721cdc6808df68d03025c02c96af0c0a07ac6778d7080b3108c2f2809703d6070402c87031ab635b42dc86810312060c3ed92011a361aac5b68d748fb700b443091311a42117c06e80d718ea4844653470380b2025c3818dd1026a340c39b8df70f7313ac3b44703812e1a041668137026a33646638d7f0e6e338a340c5d90e921d143814059812e07ac02c87391ab501660e0809703d6108c2f2805924d21a023b4c7490e8e16da340c5e524021ce43558cec8b6f181439345018e921d1c3754097812e017c61880e31a81042e20d8d8a812f042c42f880300be1a0404b8bcb0382308c62a873318b2311428082db05f648f461445018e921d1c60e8871187a4d6c628410b80be1a0404b8bcb0bce07043a5853506e614ac2918171021630e41ed85db0a02308c62a85b70e66184c62c91c323ae3102280c6bd1881042e02f8681012e2f2c2f3810b18aa31143a487470e66316462e8501083630f4375c60309ce1c9a280c1c10e921d143a392011c761aac6288791066e21c2085cc230d01025e5e580970216108c02b925e8217025c401885f0faa44c45e585e70d0207043a487450a02042c2ed8be90bb60f6c0b886eb0b6e3742085cc230215140604b880310be2f2c2f38681038205c4611850107b6176c37585b50b6e369c6f480dd086617bc64a46eb8dd610ac9c746eb8e9614d41b9852b0a4636646df91c323b114063408c23012e200c42f87d522622f2c0e0810bad3a042c21584291af9042e2f3861302161af46be410b8bce184c02b802d1a4212a46cc87db01ae042c6de409780ae2f2c0e080970856108c229cd77219609066de8d990217124465940978d02308c0e08057179614048658d770bce069416d8487047e34d404b8df1198212446d38ffd1556340a04bc6811796140402b8d3501ba2184898885f2d3a121c12081c1219635dc2f381a505b60e740b783150e8a1d1c3998bf307a600b469092a91b161bcc37786eb04ea1e5c2298097113a1da45e040978f72025c085813a9a6b5a740e085e70c2609e42434bf38e921d1c6c888711b192f065f983391781308e3a487451a692fa616287028a03015c0e090cb0a02038c6de450197965abc34087490e8a17f406e8d450a022fa43998d3d1ad6308cb088c949ad71d243a296111bd134f62ed874b0e8a0b140c18de9192a11e433d450197961a0402b85011a7935160718dc29a7b5abc2fe85ff0e921d146d487331b4e34d6162961097d31ae483e472f879e1cba5edc5ff1b3d2f2e34081f900be2de64ba8c4896e7109c6da497581c636d2340c05f0d02081a4b3c7490e8e1c9c39484cf05b6324a340cbdb0d02017c1af852b06ce0db429881710b9e34144b386170bee1864185897516e613cc66683d1110d2dce1af83670e8e2dcc1e88b79179e2f2c5eec70d1bf92de63a3831f17d21c3c6fe4b738e8a1d1c3c7879102c204a24bac1710b9e3414933897496db33346d8497596da333464f8dac92cf05c42e78d0516e62f6c340805f0e961d24b5785b112ce25d24c6c4271b3125d60718d9892cf0d9c1b68b79083a34d41858bdd06da0d9c18581c10e8e25d469e8621131a1c3c4b34d3d9aae33346a2497585be25d43868c9297bb07046aa8d3d0c422f748b18df29a7b0c944b34d3596f210740e087490e8e1c9c39484cf09d60b6c6a28c93a34e47b25bcc1c10e921d1c69c85f316f236443938729099e13ac16d8b6d1fca4b146494b799a7217cc0e0836706da1c1c95882df06161f6440b874712ea01643868403084235f25b9cb7917b61a0402f81711892173c6828c3d16e65abc69a8c3896e730c42f9806303820dc41b3874706da17dc2fa830b18b2098462891f305be09143ec8b73102e4dba69ac3e31a0a30f461887490e8e34d462c8d3d2d6a2db269ec5f300c607043a487470e4e3c7c3944d35987a30c40e082df238230f420c8c409a0b1d2c3a483dd2ab534062ed8cfd8e921d1437d4cf58bf2081a677c7450e6658a46b64bdb97b6356cb578b791ace185c676cd63199a35d25edc05f040e017c61a8bdb1aba107469a81c119da17d46774ced9a6a07046768cefa2c635aa676c1c117ba1b146ba4bdd8e961d1c354823f19052f6e3a5874902e20f745bc8d670b9e556a5bcc05f0c12081a555c5e700ae217c343c803236e1a1c7f2498788d246ea340c36d06ce0c2402f81c10a5614c410381a1130e177c30b85f50bf213f43408dd3199a37f2340ce2b06ce) (ReplayFast.packedGroup 6 0x18fc02c81911b0a173c3a4874b0bea3c4c69c8ccb006607349a38c388c7f0ff42dac5352cb10646019805903ca079c0e78d5b187234e4034928b0d010176032934680672f040f78059006635f42da8cd326fa18fc6c285e52d3a064463c8dd91b121adc309885f236e017492a8caa80bb01749554191814e18fc02c80330b6a334c9be804903220b0c374463f80662f043a587450b9e1bb46c4863f0ce51ba66ad8d8f0e7236122dac03317821d2c3a285b51b1217543398c650d86364a2dac0331afa2f040f780590e961d243a2874702e218f43768d850bca16d435b861310be1ba44878b0916022c1c3268acb0d9a1c5467191e71b221c4c69c471583de01643a285d9031e33046c746e980661bb46c285e503de35f41fe844708961ba42ca85d90e2a36443dc89671a711ee607b93170f7225d40998cf28e2b00cc3768d850b6a17940f78d7d0d6e184c42f8bc107fa016429a852b0e8a1d1c3898c651a723c4c24b46e98dda00cc6c286e90d031a046c84713a36e200c1ea816f1fca47b438a87170f2e2c843218b128dd300cc3768d850b6a35f43a5874902e21ba42d886050bfa34e43f18d8c8dd31bb40198d850b6a17940f78d7d0d6e184c42f8bc107aa01643a487451232228448986430f2e1ba437d8d8e8ddb00cc5e080590e961d243a281710b9e18fc3768d910bee16c448c89130c8e245a381c5f5297d1bb602c81ef0066173c31f8d7d0e8e1aec58f93730e1e1c346498d388c7f0ff46c985c38d8a52fa019cbc107aa07bc02c874b0e921d143a38171006600dc2e185bf0e06173c376846316022c444898911162646ec2d888070bbe17d42fb8615161e1abc31f8df30e121e5a376c7030b9e170c0198bc103de01640b88cfd0e961d243a28dbf130e13043768b17122a191c2d8861516291c0e2e18033006e2f040f780590e8a1c4c2ec880b0bca1c0c6df84c1162e2c3432392508e074c948908702901736d46ef846309822c32389c5c30b7e00cc01b8bc107aa07bc02c874b0e921d143a3817110162bcc6da84631622244c4888b1323762c3c31f85b1100e1abc2ef88031bba1e5c8f385fd1a9237843898fe495e7202c2e18bc100b22bcc23186b7161d2bce2f285c3006607bc3a487450d723092405c5c30b7e00cc01b81ef0e921d14355880b0bca184c9288861098244c49928b6c90171aac2e185bf006600dc5e083fd03de01643a481711b6a118c58089132376112c405803f10ce065410d92db22e237722e1c033178207bc3a587490e8a170c6dc85d50ce61aac5798db50bca309692884c116db1bec6df45c380662f040f7805919b22db461285c309822c0c48a8ca71bb632bc63a4ca780b21d2c3a4874502e237642ea8c890b6218543394c2580b211944f34b6d8bca2db435e8ebe96db00cc5e08cd90bca07bc02c85c309822c3425492509217479ca5f47038bca1adc90045c380b237a46ec8c9480670164612937d17820ff40f787450e0636fc01985c319022db4225890a96db01649be8dbf0e8a2db46dc84690dd92db62e7874b0e8a2bcc33946ed96221bbc58645c380b24df46df85c3178207bc3a583710e920d9c3a281711bb236e437685cf130e2db448c85b10bf617d46a082611b7a09145714b6d8e961d246e38b6d0c2a16c43778914930f1d14485cb030dde2c22376c3fd07aa1d146da844b0bca1ae4581890b16122c0430986ed0c86438a019c703184a012402c8ca7178236c466f805926fa01240f7803305b236d2019cd611b7236fc2e185e52d4e218489880331902022c00892c0806700cc4c34cdf80b24df46df85c30e961d142ea867315e636d466f8dbd0d86371a66fc1ef00b2343c6a08069268d2bce3638dc68e0730945e083fd0e961d14579846308ca1c0c2e78c75195e19cc36094be995f173c0f780590e961d240b88caf0b6217ec2fa8d4d22c6379a657c90f088a373263ac059183a37640718c4c983b038c60f470388ca118c02c937d183a32bc3818c7500b237646b48c4d026a4a4467f4caf80b201241fe844b245203fa63acc75192a1ce46444c1d80b24df41fe81ef0e8a307416185d51bd232bc6604af3984a2f041fe81ef00b22c045868af3218232be657844a95e72f0402c874516221bbc5794cd78a6a14ac656808a95e7309402c8bc10e8a07bc9be874b15e6377c2f28cd71bd237642ea8673192a1aac75f4cd78b72179435b861310c2217c89891b72d2531961fe94be95e735b402c89130e961d241b3836d02e2173c2d885fb0bee0c2c6a98df705be2bca612cbc100b2335c6328c25161a01643a28b1118464742632c05908c6119466f8dd918c930965e08cd719c21d243a286fb19ae01641af836d05a6065c01f8045184a037c6324ce180b20d7c3a2836d0baa1764ac48cdf19c2118c5868b110dea2baa676c7391ac5338e8db874b0e92243c2d886051fb234e266cc5d919f9331e3a487470c0a0be43944cc196122c0c37a8ae8995f00fc653c2c32ad531f63998c54983b012484b4bf39bc61ccc6fd4bcb839a355a56acad904f22c1a4c6c24515b107be20b8ad517960f9c0f7898d084210746be498d9882106461c41ef95aa105c5e583e703de30f44c68d789797105c9338bc180b214d4291847f1bb211f25b9d1d71882108c6cc4ad5882e1c0e02c80928dd736046cd84191b61)))) (q (q (ReplayFast.packedGroup 6 0x244a1f0c8c507ba005c00783db011a022c22381c103ea07f40b58d5b07be0f742b7849702ae168c2d48d3d0d52231446b8bc107c21dc469a90a72102408442a8fb09ab723140b24d3d87ba0f7c2b780cd092d0f861ee83df07c234f42b683af18f6125c1e8815706b25374184960e9a8b12c46a24d53826e3d5a4b5c37d22fd23deb2890ed290123ce47b896b021e23ca6a2c4a7132934f62b683dd002e0f7c00e91c9092934d625888dc9a4312c4b464d0f87ba0f6c687906b0836346e2118e609a1f0f741ed9061162a420a681d199078134061df962e8e07076c3814cff87ba005c1ef801d0ada1a5424f8cfd019e58c40964cfdac62318a679c6a9093133be1e1837499c700cc9a84ce1871e199c3ae492d8a9a24b266fc13f0f6e1ffc1e04cd986521bc41be8805223622441a691e099af1e24333942c99a7199c8a04ccba7c61cfa65cc39b197133061999342994f0e146534cb986f24884aa1419d8e1e0c8c0ce9016995f3f4c0e68e40995b31847904ca785260ccc1694ca586fa537a649c29306660ea41844c7d874a529258fc1f1257526de1cd950892731c9c5ee493587be0f846fc8dfb0a71245e42690ef1b2d2456253857a81cb0424098815f017a0392462c8c5122a245a496c3df07b650f248bc561126a16a42cd83dd002e003c1ed801d163e112448b8dbb0b1a152c33980b3011607ec11b892d136e0a0c49c491796da15841ee83df092e168c2d489170d52033433f80bd11d23b2c4534b1f963e24d263ac017001e47e408249998a96158c3be858c922f1d1c3c28c8f122d24f64cc9413127924d61ee83db088e23165e088c4925b430c49689950c9a24d2496c6470c9224b2635c55f09e931961d591d498b317047624c258a96157c2c64c23844232c260fc2212d352f060078417002e02345e04be9843e3bca47bc10d022223da5e5c5690a71060601c818097830f741ed8bc11cc639bc20c8e7697830f741ed8bc10842109c8314bc187ba0f6c834841d21012646377899097171524a314b6d8ac24b52590c417163f168c2cd8622962b10a4aab4b018716060ca6c910895e70a4c1c594009557005c007808c930f162c2c085871b8a371c883491587ba005c00783db0892245422342e985220ba24bad61f111d251e2c5907092330e6c1e049178b06162488349158c42022a489c94704f22622488c03b27e10bce1799322921f18c431a8264921716542cf867691eb55cc05848a1aae64b02405c0f913d11ee62dd86128e5f0e0c32485410ea51c562328c6a8e2718443058a9a8e07075c82046e988324acca9243738b76076c68d42df8c6256ec339424780720fa20f7c54b29ad0166026803318964e0a019c03300b236c204bc7391ba100ce0198059012e36d2019c033087e499a04bc09700b2358466c8aaa812f18fc02c8dc680bf5ab46e94059848e038c02c8033269e017c16281ef187a315404b86ed1891017e0f780332d5e176c1ed80590e9614d41b9852b06ce148c1b6817101c630f461a80970fb6470c2ff8c4918620c2c62c82df00bd07be1fe874b00660f6c3a485db121607ba31fc58b0e5d07be01996af03de038c1fe8703189107be0f7863f01c630c462881cf22c518fe07180332d5e17f402c934f18b21cdc61a82c518f9091e389803300b2013466b40338066038c37440338dd22f040198171048e173c04b8d790e2a18fc6d18463297e1d2c3a485f50b6226543628dac8c7f00cc04b8bc10c7e1b1c6d647158066091c04b86e917821aac35d863f1b45091e0198059048e30f401f8cd68d0314d42958cac848f1ba45e0805902e2091c3408715189a30e46ec85d50c7e202c60f87db0d5617843dc8c3090170f743748bc100b21d2c3a481711bb2175431f87db0b621aac2ef85ff192235443dcc1cf1d7d1c5638a8cd907ba1d2c29a83730a56148c0b88dcd1ba2175439991c31ba51c56035803f00b21c52340c24707ba1ba45e081ef00b21d2c1b8874906ce05c46ed8d85189237642ea8c890fb616c42328d490bfe377413082452d422e2a123c0590d02091a38ac43b0121091e12383dd0e961d240b88c4918a217fc2d885d918aa1bb63998c590a023112123c6e90e2630e42318c490d5e19fc31e8bc100b20dc41b386ed0d9a2e3c587824704c208ec038928b184631f462c471380b21a0601f9328848f2c3c33f837106ce09942c78b8f048e1a02376c23f048a163c61846e98066366404b8db50dd200cc6cc80971b6a0f743a585350e920dcc29585230e8a05c42ec91c317d2370c39b8d608dd336fc0c8c7331b8614046d8405d80d2022a019c05d006606446da86e91b7e079c0f281cf188235846a0931723b11ba60f381e5188202546b0419187fa52fc02e85cf00660ff402c874b0e9205c42fa85b1001e1d2c3a485f5199614d429584971e2635040e6808b188101760c8803317820ff402c874b0a6a1d24295874702e2319402e85cf0bea332c2d8800f26c21ba437686a9092e3c4c06687131a9a07340458c4c8e270d9c3a38463133243a447a46ed86e20d7c362823901b633147898bcb256a3172374c74b0e8a1b04339405d98ca00cc02c86e901b632e47898d49039a017462446e998ca0ff429a852b092e00cc02c8f130dd2079c02e8c308dd3073c01946819972073c652463f8e961d14aa2419198ca) (q (ReplayFast.packedGroup 6 0x138c42947d58ba21bea271cdfd0c9e06f44de84e3006a36b46ab80670c9e00cc69887d51642364c9568c9d26b24e6a590c60916411f5601a8dad08361f546c949bd9bfa00d46d6852b0a62342427e84d1137a355c42a8b35883e371a4dec0351b5a06f40f88069160a024420d80411b25193e01981db1a6100d60198d31006a193c0ed8de28c9f00d44de8ce7038206f40198d3106be0db42fc924b1bf60b5c154864f1b2613045d78dd7227e53ca327c1931bad00d60de8dd70c9e00d46f185f924864a540c98d0919ce07f40988c5c964349645f941dd80d64ab201ac0331a6216ec3278dd703ba37f429a85231642342459a803519ce35ec2e9879b090649ec9568c5d020200ac9c44b358f8e200c92987331aae37ec0b985d70fb500d60198d31006a1d243a2817f0b8a0a849188dfa9643375c555c4e90a09193e327885398ba038c6e3464f8c9e364c0358dc7006634c438a92ad1939193e6c9864f1bc610946e3464f9b26193c62e84271b8d193e2fc8d93037a00cc698835f06da01ac0fe92bf2496339c16b864f1bf51f5602091b083bb14046eb41bd837a35d40ee81a11bfa1cd45b68dfa83bb35d43a287471bc61ce442995971bf506f60ee87d51b5a181c0de8c5d1aea04d468496751bad1f5600781dd02e606f46ba80331a621d2c1b8874906be0db43ea8de30bf616c42e585cd0b921fe46fd8c9f1bde08d4152822116691f566ba81bd18ba2c840ee830710a5077616d8d75006634c40de8c5d03ba00ac1b3874706da355c1858309101236b47f287d50f9241546fd8dd7155613ac0bf92630b76378a590c1351a1106f66ba8dd7037a2e2c59080331a62075c1af874506da2db46fd82d1178207d48e78aee97831d241b3874706da0c2c18485f72d692db63a4874516d92e2e0198d310e921d1415082a5299e37ea590c1bd0e921d145908b6d8b961bea590c1a11bfa35d439a8dfa837b35d40de8aab806634c43a282a1054a19f46fd41bd9bc6375c55581bd1b5a17940198d310b7635d40eb8745164249646c98039083605fc3e787c9101a21848dd86132002117c3558ba51bdd2c866f18d750e7237ea555c8531bc527062ca8726937b07040198d3103b2070c62e94071aad26a65fe93cd176923de19388f6934b003c11c8235013245224cac00f0762083c14990ff29520524b3b8be1004658ccada499186d20d6c16749898cf2174c23f49879fc6000a405c80b13bd2616007868302092526005923e927b24f44a48ee908c63b824a4c46708d241a249ed0a11de6119483a482590662092449c6ef0a8a224a49ac3b50eed24b62b888c8915f0ea44574915866645da480c5551a1523fe25888f3874a5a42474c3ab2231238e2aa891491af4f249d248c98efe3d6a462c9750e5d22be1998fc08b530e9c65443df879e08221eed16b03ae076c0e19014817315042bc400f87ba003c1ef84950ade02e40b2459b8066347a2c0c7a10ea50f8601982210005069e1b881a687b7107c2158e5e8173003c5b64021ab02000a00ec545096e03e4a07400f87c2235c007854900422e2c33483db07be568c23f400f801e232200bc1d90386076c726400f81720f8446b88c5001e00742c385810166005c47185a90b360f6c33d88af1dfa19340558c8d220d005e00b8105220e22d61af8371006608ca05cc3e111ae23142c085870042005c007801d0e8a4f2c88380b90209168e7e481cd1c6d0f862d188f311d20f8433f9443215e0e9445a48f38cfe23a425383e100421a644a483a528865292474c02119fe23a2477d0712116107474148dd870a3302453c2211d9916b680681cf1fa9168e34c80208957088409744a18b7200e40ed90d887c30f7c1ed83e108fa008467f88e90a76008433f869918fa22d21f0c021125a18f4334802119fe19fc47488e3115e15542a083830d321d4c45a8885074a4f9212ec25d07c2434c39a905287c31ccc39c905e84bb417486e873721a1065e8f787c71845008601088dd0d4e24f2010c8dd0042168c2d486a91a7a166c1ee83df032e15842a48b8b092e18f412e825b004e441c3a28675114e43a447441978b4616a43548d3d0cfe235c47484b10afa212c8739427114d00862d185a90d5234f41f083dd07be2f040cb8561092e097412d8021094213fc255859b0b5a1bec47789c1120255c44d448ef930e12a42c58587132224d2255c9bd11fe55c44d244a189562aac25044ab9312261425489868943343c25184af132900862cd85a30c4613fc2228020834f00cc11a402198ea003c8fd85a30b5a1c9c0108587220d00860108017024e0db418988f31852037463441979782168c2d486a90cfe069c3c788d70b52166c3398d3d1a8a371c6e2857d11de05a4107859b001e0eac1c383d1046a4a3c0fc8196834f235c6a284a1178216a42d186a907c20f743c7908b215617940d384ab216d069e1ee908b047e168c1ef85ad0e4e1ca4267856709d60b6c8dc84971f6e206412d806125f2069c81244ab8b3616b439986fb216912865e088d709422c843c783dd07b641c4845841b2155128625584a1132934d6a26944a97832f042b085670a060f825e0c5a30b521aa43a28c75220e152c69e8164927b09e445a48ef9096213487390ef11de509c49e89c0922700cc1b8835f04690f866ad8d3d07ba2f041ed83e10892) (ReplayFast.packedGroup 6 0x2461b8836704c204bc0e78090825f00cc6188d0d1aa23c0c638409180660244097816d985a0374636412f843e3072048cacb158e10ac1228c50811f00cc1b8835f046617bc0d34037837a00dc0488034806f00dc01a80330e961d1404780031afa00e42e381db025e36f42f086b502da064471d84a110c2117c3e4867b02fe17445fe8dbe83231cc43a4874503221f546df416d8066000c0ed8d7d00720dc41af821b0466211c3e488611c761cc421481dd188104be6be803300061d2c3a287470d8605b46208429025e086c33c95e72782117c11f8dbf1b66201c4018487048d04be21486c30066000c01c874b0e8a1d1c097884708be1f1c16f8673100608fc2e8848708c736fc123c7330b7d05b6123803306e214d41af85230e8a118a047c037006a00cc1b8853506be148c3a2876902da023c361824708c711fc9534247a55a09060358680811f109401982471a52076c120803b011e02346a880651fd232fa123c24700662192123c5e1084a1af43a5874503b61c5425087b908be21843e48cb1043619ec2e8824725f655f2123c5b900721f240bf9131048e1bcc64a4241806634a438a8c9082db003c01a81bd006e1da421286bd0e9614d43a4852b0e8e05b4071824118a21b0c176955d18aa096c3768496848300cc61681db007216e43a587450bc238ec250886108be44c43e48247196205fc10d867b0ba21bcc62a416d8066080c0b680e3186105b621286bd06e20d9c0e78b070d86098456c824501c63142029d31f0dfd00de0de803500660dc429a835f0a461d143a3823508fa00dc6be8d151b0a362435e816d0b8208840ed824116aa2d5c5a889291596190c2338c7900a6080c61c8cc70056364442385e30e12164a029c1f100a509066c2863f0315014e9268d3900a632aa01bc5230a6a11f40de8033092600dc2ee82410a02118c0018dbf0b0a06443984463801e140435c80330e961d24231842517ea16144c186cd1a5616c42fe87331a591406007803306e20d7c11a874b0e92348c6da822108c61aec5a88b59125610643668bdb0b61090600785230a6a11f4019837106be08d43a587490bbe16c41208d231b6a0884231892a848305cc2f185e70a0235042318982806f06f424985230a6a11f4019837106be08d412080370bc6179c28085bf08c62d441108d2d198e34322dfcdc3198e3502280c4250e62062c2808dc2848300d40de80918c7e372a01bc5bf0a4614d423e803306e20d7c11a86b9006e106c21287310852000c1f08c410072076c423806b0f8e1f2c4018867048211a4640924d007632cc048814303e23502120c3e1159a4b6c0f882410286350201bc6b90b7e00cc2c2800308c62d4413e80330e8a436401b93c51991161635c85bf00720884a3f449380661d146dc8d271bb61af401c85c703b610942498585240221843e4817f054219f22c2c5e30bce16146638d4c8927003c6ed80330e961d242ee8de90926177c2f385b102e63532249c0331a4e171c01c920110c244c43e482470de605fa0dec00f006a00cc3a583710a6a1d241af8523037a05cc2fd81f30b6218a464d924b0b9a1b1411a847d0926170c3b487970c7e37323cbc0330f2e219631f8d1e8f2f08845658b5103b2118c2348c41249a32023b4c63f1b01170e291853508fa1e5c6be8d890ed249342e1846718f11e5e00785230a6a11f43a4874b02e616c42d98cc7121a36e46df8dc30dae36f4019800302da0f4c31785e90f2e21943e38873184632040ec924d18812436213890d01263132486c4630b861ac631f8c448b8700cc92689ff0442166e1118c6c892700d40de81f30c521b14abe41bd806a1d2c1b883670e8e170c0de85f909221b1412f86a8837b17e431f81bd19360dc42fc803306be08d42918535257211f42cd806b092649346d880e11909166e1b8836704c200cc1af82350ed2373c2cd8db1084e31122cdc6b10b36088437a898d1a991ac656586f50b3506f631f803306e20d7c1b387450e8e07f40de8261046a373c35880e318891ac601980031a8236e411082450d622cbc48e88538c3a34123b4cd7d01c630e237ac1c303b230c22e1c0350e8a1d1ca5f86c5032d138e2e18628837b1b1c0cbc3cf0f2100d66eb84e31bc606f40cb8035006634c40e18d57121a14120cbc19709c6378c01a8dad037a14ac29886f50bee068432782fb09ea214c0c989388deb065c2718de3006a36b40de852b0a621bd427984fd10a61da449cd13f193d1da698d876890a700d46d6819709c6378c0de81fd0ed331742108dc68deb14146eb464f8e921d1c2fb8726832f138c6f181bd0e8e193c26781971aae07cc3b48bdd1615065e00780351b5a138c6f1864f0e961d243a386f51bea17d40cb85b11316133c3a487471271065e0198d310b9a17246c981971bdd1bd601a91631b59193e2718de3006a36b40de88530c9e37d42f586f510324be4486935b1aad2436295853112cd1bd68f684031aae01843d88d088c9f003c42984e31bc600d46d681bd006634c43a587490a561d1429885f50c9e2434584924b0b6237ec2d985cd1b261bd440991ed1aae259e3d88cc709f91bd601c91310f92091c37a817e90a7138c6f181bd160a193e0fe885289c7375c01a8dad166a06f42718cc71aae193c0198d310b7600d46d689670bfa37d43f18dc689c7))) (q (ReplayFast.packedGroup 6 0xeac17694952cee0dd223ec07100ee097a176c3ab0322010ca5480fe834f069c17681e503c638fa176c1a71fb6079c71b41a783ae403a0c8c38506da1d143a4803305a206443ea81a68477228c87488e483230e141b6803305a21d243a286fb0e960db41c2803305a21d141d583d104761e349e0858b02c20b3c07b86e7006a0dc429a852b0a461d1c29885d70ff2113c23e8b5101122d4c10081a923460644acb84f7141627148ac882f14022824a4e8a0284770e141b68033059e0b443a583710a6a1d2429183ab0476077c05b826504be124c17693da84770e143a2874707560f443c7838506da00cc16782d10e921d145ab803d0df61fe42e8823b04122d525abc3ab070a0db401982cf05a21d24295874516ae03ac0b286fb02be1fe42e8819116b2096c3664b5984020f744ed4b57870a0db401980ff059d2d560c889da96a7594c5f0957296a300d4666955f089d0046008800701652cf62b384070dfd2cee8da8150966f1d042a287aa8a2f150c28b4b35a8221264084867f24ad2c862e59138960b21943ba4acd8aa62022565c6f3098d2b1e25d811909ed1c6638f871908cd26f6a90800b236126362ab94ac9317155429e87a11b2d260e20394dc92df158c3c283af0ee91dce2b4877292cf0e343af4951880e125a49cc5630a961dd4432877686531bc4194941492570e8c350c10f19790696350869b08cd00ae01581c700ae4e5c0d2422d845208b41ba49298bee1b84233490da30a44ba475c1cd219521ce9a692d09053107c2598829255521962fe91330c62121a429c6310bfe119a404c53d0af1201e1d390eb21ce4cac3b680bd0cfe37023cbc37d27661da687b8ca48e5b1cb40e987268ec3011c12b83fb0e63175c3b1400f801e33da38ac00f26391c2e0078f8e8e13003ca5b46ed801e51e2375c00f12dd1a7e007869e84d3003c13446bb801e523a358c00f27a51a360079170835f003c0d74683801e4142340c00f25310b9e00782e68c9f003ca424643801e51da31fc00f266d171e007948a8b87003c8f845c1801e315a2dfc00f19e116d600786828b63003c63342ed801e0bb22cdc00f2811164e007868c8b0b003ca344581801e5182280c00f28e1138e007945e8943003c8fb4493801e479a247c00f0ec1121e007918e88cf003c2d84023801e008a231c9510516250a229c5410aaa54242bc8345091d0a9e2a085550b01077e0219232806f055ca964035806a4a2401b41a182ca055c27e418b8a8a503a04bc04107e9017e99d830d036d00de22981a1006e017c0d080370316114c0b987db0bae025a0c5c18b08a605cc0d080370066347c6b18d8103be017c3ed82a710c238ec6e784911b62036c65a42a78066347c01c8d6303be16ec3e48cb102fe0a9c2e882211b99017e3a4852b0e8e14c4824805e831700dc0d0845319da37440c5800f02e61d2c3a485d70b62181402f445388a6118a04bc0971ac5118e62280e31b61114e01b80330342182494d42a79ac60a946e8424184820a9c59b864716750a9e3268649176d09065dc8b3d0c962efa0d0c24103421d143a48035006e118ca67803306e214d41af852308a617342e4823508fa040405b82a7032227da229c00f00661d2c3a4845288c7003c019874b0e920d7c1b687f908a7114c68285b10bf6118c0ff862888c7185c27144538b4a564a1f0c74b0e8a0d9e2e4867285c30c74a6142a780660b846888d2b054e3322170d1d3054a0aa466742dd8b92091a0d0c24125be0682135cabd07062a920d0c035006e09ac94483670e8e0db40d0830b0e0e2024327812105ba49cc2da85cd017a1bac4e6927114c90b7601a826b006e4a240d0836d06ce0c2c40494be83430dc429a852b06ce1d143a381a10f1e1b141308ffd093506860d080670a561d143a385312362002c006924102560584279809310a61e42135c035251200dc1b3836d04d6068496f830884d700dc1b3836d061a09ac2fd81f52a2909ae298852b09ee458401b826b00ca024c04681c100820db41b3830d0dd628e46618cf905ba0b846aa426b8a5614c427b91610b69091e3638674848300dc019835f06da2de4120820100d2091c13582cf255a00cc691837106be3224119821f13ed09ae5bc803304824d9c100424796f200cc120820100d2348c6b382a325d23372120c09316f106f603392ac82db00cc0ed81cf1a19023e01981db03ce30b201bc037011e3fdc120808e825f076c0e18d48812323ac478826b11d9023e01b808f037a00d40198091025e05b4123800301c630b2123c0330e8e2de45b981db16ae2b2c101824710c2217c3e491b7108e000401592ab1879091e0ed82471b72366435c85e50f71091e0ed86bd06e61ee43858cc71b5105b6047874b0e8a174c33a86c3297d04be019812f0bde05b410f8c1d190104be12380e308a5024601b81bd006a024409783e108a700cc616822118990f8601a81bd006e024409780e3048f0f846dc412f87fa00cc5bc8247000631040ed802b025e211a123cb790122023c35886bd006614ac298842b03ce2b2c5a982030d9a01dc6a186070d32454c31f82f905ee13da0c8c0330322166c69341918442087c646412f8f8e200c0978d4102e61f6c2eb8462825f015c2294091811e00cc3a587490e8a174c2f786750cf61b0cb1e820316f2024462080dd1901) (q (ReplayFast.packedGroup 6 0x1b92231c4ad09622c1a0b8c77f160a23220aac77b1f9900a66818578802b1df449c400d802a00340aa88b1005209e446c4155802a05c4a88838f02aa22fa0b8c00d002a22fc0b8827508c508ee3a295e482e3199c0aa400d802a05cc00683ab0b3a31943a38173019a08ea006c8bf002a0efc0b88155071e334c00645ab8386076c81545a38b46070c0ec8e448b4b0e3c669459d87562782296c52f091213ca00fc16702b5005600a801f12120a1413e8926864713fc893431b880e24320bac2c70679006e3ad801b226502463868f0080370e34380400d801a006c0ba8091126602ca0bac17502e20c6c2da8090863705d40b883890466007a0e4ce47039239c2155d551245505b61d9956c82ab05b4472839b02a905b615588cf063605b419188ba82ab0cbc0aa431b865e228c1cc81548557237c1be82ab2936228a155c2ab06360f163c08c6286370eec0a287470b4a16742d7817711b20c6c38a828111550c6e18d88df116e14b462788ca86370aac1cb88b106360d362b1943a8557237c1be85a50b3a16bc0bb88d30a82215c47287470556233ca4d81d1114621340a283bb21de201445b871504fe22aa155c8df11a6215c472832f06fa05cc0bb8323117605b41da872311460c4c1cc810905550c8e197839502a90c6e14588d88557155c59d4271a25a0742123c5c1069a573210ec10d20b108367478fbb02623e1a0b6c3b302e605dc0908d6482ab232c88588de802b2d440aa8745002a0e3488a816d003e058c1db965482ab05b40aa827f124a24dc3cb892e833b11240fe844682db007c45f401582aa005400f833c82ab067400f892702aa0ec41064155803e249c0aa816d041b09bc4a1419d803e595404883b102db05cc0ba948682ab007c0484015ac8656fc00f800d002a02343108090825f0f049f1873c81231fe44be8283124d007e09783ab075e08342d7812f075e0ea42d28729043a05b41d583ad072605cc00a801f033a0ce409280910aba091c482870f021a3e7c121824502a9091e0b981710e1e04347cd81c31f3d067609785af075e0ea42d28729043a0eac0b9824704e209bc0ce890284e305cc0b889050e1e0c8c80b81c31fbd091eb21816d115204bc1d785a507560eb42d5800d002a006c067808d0c4210f4679421d825e0eac1d4892504de25020b6c12f075a05b41d588f104de23b20b6c16d025e0ebc1d5820d927609bc4ab416d82da04bc1d5820d025e0ea41c9821d04de249210ec26f2bda2482106c91d07520eac4a0893f0e860504086820d0f7e562a106c3a90756250418c829106fe0e4c3f282ab0f3905b6373812f07520ebc1d6839312b607bc0b6893b124223b449289310e1e4e94af7889882db256c2d7812f075e0ea42d287290dce07bc1d583a9075e0eb41c9835702da08343af853b043a091c4ac870f2a11091e37988ca843b258c379899e841b0eb41d783a907561b9c0f7816d0f120f1410689b904e2255a106c20d12e209c44a0420d8aaa05c4387821d063635bc106421d927e09c44af420d8e1e0dfc18d87f7043a3f7a0b6c9b111f225b44a6895d06fe05042ae820d0fed04be453812f0b3a16bc3a286fd001a006c05888b716aa36fc0708c94825f229c1af8745025e0ce4a51412f914e0d7c3a294a3025e229c199816d114e091c3a3827d1275091e2d787470b4a1ca42ce862502e605c41238d57038634c2123c7450b5616740b9817502e21b141238261120e34a46868d2d048a1c3c4a0490782e6070c6aa8d4d0e1e0884492412f914e0d7c3a2812f1152528c0b6c33302d922a619c95be82db0d7c3a294a3120e16bc3a385a50e52246c38783cf1bf904be0b9817102da04bc69148a782ea05dc453838912c1229e455899d079a22a45ac81710446229a5acc00d250526760ba817712c32d441ba495b92b62584379899c92b71bc4377895a96af073c71f4891912232ba5aac6f111bd2d4e21290d8843f3f7410f8eda9153009c88a8b5511522d4c0b98171079207fa5aac27d11552d4e006801501162d4c1e495be96a705c45a980e11b42000a5a9c00d003602c42d5859d002a023431084450cea3bca5a8c00d002a006c058810493c305d40bb83872a22598c1ba49338ce20e3ca88489183b2070c7274029870e00340ba8171003600a4a8847f984fe0a2c49947d58296058a3d3c71705d11dce1cd85c18a5a365a2dac38f046514b644887a7287d14ae391885a8a470d5c18444938ca6124c3bb851d0a5244cc1ad863a89270d5c1b191330a4218ea23ec71f0ee50dae0c281fe85db56446ff8e1b01ba3a820c8c0ab1415003e007967703220eaca54820f070a0dac5f085c107a20bb416982cf03064e342da8b7508fa05c44ca8c330d4e486433f852d0a6605144f989c313c2495c089810909fa27aa117c22f1c5e3e8409b8f54845f08bc71281351ec108be09981311cad031613285b104bd003e06282ed07560e141e8800f092608bca6044938756003c062819121fe43e410790e518c226ac022823d0a45003e06283ab032243e41c29115041e124c872818f008a003a291d1fb00225672249c2ed018a08bc16a85d10756083c1c2935f0df503160c890ff075643e41078385221208cc0c684930e120314ace4493870a083c11983ab03224d8c2ea935f222a1a7c904806f11d10bb61078191070a) (ReplayFast.packedGroup 6 0x11542a481450ac234940668dc10dfe1a949f584ef104300d429c446d8f762082235c83d08be132c1e983d907ae23342a188c309460204216881b104620c4235846d0986131431e80ab0dce03dc07c88ad1172464c11380931cc510b61e983d5010210b241fc3f507e6001ca64483d907e152c22f84cb07a6162c41e907107e658fc2eb875a907f1f14470483d8996128c461482588d62094261483b81f2337a2b2d09f210249f483444d387720052265c83b107e2384265883b107e23842a584d30aca16343c388408997152c97384d309961e1c41e483f9076134c265883f114a239c470854b0efa1bf413f88ac907f134c1cd84ff11a20f641ea85590e1a20fc9f048418516236a41ec28b11f920ee26987c593622332295c40729ba5334a0884b909761b14a0c868d07e20b9a269c8c10996058445244cb8996134c295854b0f8a26644c0878b25cd14ae26587c51332134c26587c50a964b9c3c3828b1375134e3a184cb0a961f14973878b0f0e201c26989a312f5132e26588e111a223342ad814107b20f5c59b883a8997132c3e2840707aa424a265c4cb0a5626fc3a1883d09a6269a41ec4cb0a5626fc3e288078aba0e9c0a9c841017a054c93887c30e0e2274a858407259254f2295c4cb0f8a0f4c1ea87850f0225fc4da852b134e101c84090630952265c22a894f07da2c5459a452b8ab659443e09129133d132e29584cb0aba239a265c52b100e050426588cc89a70f54269883c900f05041ec83d7100e252c4a987bf166e25e41be8399065e2cea4a5c807077e2b1c3a081412b16495cab887bf0cfe258c5828547129e231a403c7c5026204cc4a583cf02660504403851b12f1201e3a0814107b20f5c1be94810ff61ff43f98b370a8e2684403898e92a7562c0a883991301252e1e983d5207240c421b8e58907b05041ec83d70ab61eac41dc83b133d14ae3e2852b0ab620f41cc878112960a2c4cd494b92a6268a4a2c32f221520f63c283d307aa25ec20389790dde418c84885d722721bec36d912e8a571e144a5883d12e652b40a7919f128a25ec295896492e705041ec83d70f7e2cdc4bc483d8e8205041ec83d507ae02f405f894510b61a9c38384991b82101c4bb897b0a8e20f24a5c7410f8a05041ec83d706fa0e6413a8973017a0cbca4d83c10ff61fcc2a3894a92e70e641be815321d60cbc92e494b92e61dc4353831b129525ce24c8dc1080e264a4a9c28b04ea254c885852b063e25ca4d1c28b1345132e3a083d307b20f5c2a286ef09952cd6a9e8771225d2c5625c81a4960b101c4684ac791821e1447349b187a60f643778545239a313a420c4071669134e56384d28a37151428d47c589fe23442ad899f10821f14b2889b1160a239c24788c0960b156c4cf8ac790821f142d449e1918e5a1c46d49b189fe26c4468855b119a05041ec83d7166e23824dcc6ef0a8a130a4d8c4ff1362156c46849b19076267c46849a5876a005228dc3d307b20f5c3a086ef275a146a4cfc3d907aa043c26a432b80fe0cac09f44cd870a47aa264c4c90a1a13324cec1870c3a0822327c64f02bd26562fc849892fb083c1ac8299046a444c022802292e32fdc605496d8306540a4b1c3d707b21eaa4b0c3fd22ad134e286850b0e1a134a447c65908cd062e6cb818b111e1444416880892bf01c489e495d8082110c8c048a1808622824adc3a91a6e0c3c0d483690e0e572413048e38a7e238a006c3af0712153400649599206493a4abc15b1761253e2b09304929b289c07c8a5a835718c40d5419f8486016c0cf494383f63f424a0c5d10c66119a0b8c1db02fd003600681708b5f00342d745b5801a16d22e0c00d0b81214e0068852834b00340d24719801a1c62432c00d10c900560068014927f00344ca493b801a269249cc00d1a091c2e006870a926f0034aa34933801a4b3a375c00d0dd51a7e006869e84d3003413446bb801a1aea358c00d0d611a36006868c835f00340d74683801a1a0a340c00d0d010b9e00682e68c9f003432745c3801a170a458c00d116116fe00685be8b3700342cd4593801a164a2c2c00d0b09160600685808a03003428044e3801a138a42ec00d10b9123e006848e890f00342434467801a119a011c00d004506561168194860b0c143af49318a9a4f5a0ebc1cb03ae38d2497d44b1a6a42ac2148e8292531554493c4b12d1d2496875898c92430424ac3491d876e08ea48dc187228124562a68762921b1b4431886d28e1306343844909840e00fc100490780d200fc2ec8ce286070c0c17e8374920b0a64a17487b8a821bc443d88049207002c003812a91f308dc9a784808e071c0c00148f79ec604c472c452d8a5214b2116c033045908761cf821c91e30de447b48ed884a2c52475c3612b65239618c8d1291573c4c45548df80ae23aa249c77b092505de0bb892891b31b0488e48d3807a4bfa467c56b158d232e1c393648fb70ea448a45c786c6171a0b9c1730fb523260198d0c917f00cc61648bb8066348a45bc03b173522c63a294c68b7f45542df42ef87620bba358c5670d61089eb1f8226915718048be470b8d1a1c2a454c39f2bd9229e2e495ea91470c949d44857864a52323fcc5c92a2d07a601981e88fef0e7ca7646fd871e253a2e3c3710b8d17062b487190ee916d62b485af87120ebc0b8459d8536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc12f4251864e03e412846bb88aa46a435d49a18a7a29ca4cfc0f90275266e37980f92095265e29f8a68932719b432d8466931f0844052498197e21c3c5e248758762505a36bc8750dad2336466898092c7258c57d828917dd23864708a7e93032cb413a8b4890eb09fc1418bee8daf21d45a440b98dae02e45c046d784ea1b5a4bfd51f113125ee2cc8ff492f314e437184be92ef24448fd49738f0650e24b2d65f1505249e53480ab14051ea62ab87a91319239e53e88ff1431230e34c86cf11861b423e1c7c31501071604981c48f871f0c473892692c70a2c1428b1892a70fb498a494b8e9245e2473c7c325e2239c107914b0f860a2c53f48a5914a0fe205cc28b1731001605c800491cf239c3e1492784fe280a473c27514311f0e3e18a4e91b71a646dd894f08721b42440c881024d23466db93f522b9230e31e80270b920e1c465820f241223a432b81f30bf64f3c233874905e522766db88d122b91f0e2f488db118605843c68561276a36ec54187c30d325084368894f0872257a3e1c9d30aba0e9c22a85610a9228649ae87c3113a1db433f92dd129e30bcb26915d101e4de2461c5e911b629a40b089d3276a2a0c2a3878d11ce28641d586990da21b3c2e48c77147e237446188851e224562473c16113a64ed4541855d074e151c3c6935d0f7e1f0c877889d0eda19fc367863d0ea60e0451688dd18ee28fa46dca7f0bd2239c46d48eb85ea451a46dc9d311b62a0ca958a1918ee28fc58d88e091cf05842f448e1851227aa46dc785025a09e450c48d581c23a9a468d64d27e9231e1da878106a502d648880b52422492243ac28b16b91b5e13c8bee85d30e7417445e982d629f40b28a810dae17a49dd83ad0d4e033442d812d1a4a098c1e78265079a3c7443a836905a623422f4c6d71502059446383ad028a1e3c2f48387041e232c0668d252412319440d86a506ea4dfc66281f101ae31722f4c5e91405231e36b8a8102ca52e4a778a8314d2280c2aa84a710891b5e46386d691a3150453f88c3096225d2463d3b510f7286413c8a7e90d30ce461547a1865a21ea396d35f0e591b5e54087a10dae12c453f47a19506155446388690a821e8446148698a82155450c967d0af21c1c42787b710d1231e2aa8a03070620945394869870a517451f8333052622bc46e810902ce01e409c813d01ee0cc4167818313d51b5e2a08a8314fe23cc50c464584e627aa2f4c8c70aaa2a0a2dec0b907060e9c2a0857b215e212c42690e721de34ecb3887530dae17a42de864510d1233613f962a918f249c53f48c3900a28b2460cd3f0e9d20d62a08834917b22bcb1087da91730c949e348b38b3625f2456c38f0029229600584be908303e456547f38cfe4512077c0ef0fe520d63d08804904b4ecc8968808903703bc63288eb0fe701cc09547c58cce15bc0a2823d0a9a54fc22a946b2352175c057868d0e160fe420493068f57338433395490dee1a3438586150d911d063c2812c8d37105400984be8d13052c0b245c18f7e225c69d958b0e0e042445745af865e00a22a1c69b0b81139e199800e898b2f7c37544938972520a23ec633226510b6344849287b3101c22a953a87af055c24c43d589760b9a123c327048d0f4e2b5858502bd0aae1558c2686a3104ca6e434f8362119a1a5d0d509f909461bc86f304a20f020a0c723028253521a4c68f08f9050624484fc817310b446a8543085a235405c85550e860d2c1e983d907aa0f5c9a08579069e050442894a5114a207c33f961b11862c149838d95094e231a0aac0cd093102e61a588d1085a23541ec83d507ae239c2b484c5114a05042ab80b911820ebc0aa834911c21dfc3ba93411b56139c6ea434991ce0d2c4688569017223040aa842d11aa1314452855706a1055621688d50a7615042d788e0817310b446a88e7098a22942ab834b11a20a2c46d80b911c21dec31688bd06a60d5c18f81551c7a0d2205cc5570171150e29e88cc898b1314216816a898b13149da88da898b10b446a84b10afa13146928279116513161a588d107aa213441883bf098a150c46644c598f613ac278909286a31d041a840b982820f5c1ec87410a821eac42680b886a30f641eb814126810d2e26288cc86930f641eb857906a2212c1a583490fe509c62a0827110090d461ec83d700520d3c1a8934089971c34265475b8ada00322a1c8c10efe150a262c42d07a60f641ea88d50aa614f4566884b109a20e441884d5098a130c08880f701f21b9c45e88b9194e05aa28dc0f90eb5132e196873a88d71e2c61b442d885a231c46684cb08d6146c41a85439296238228dc7c509962102235c54308d60f4c1ec83d71a9e07bc31e86e71049132e26588c3085a128c463442d919a117c23584cb1186146c216881b1062252c470878b13c230dc14188ac92970f4c1ec89b88a37132c461846b095e236c9da81612d0e239c45288e10aba050428d48fd88260232420c81f085911ae23588c08f8b132c461425184a213223adc6f30991159697a862288d7132c46192f108d615942c585870eb6051446d84550996182c01a941f108111ae23588c68acb11ac46385650eb71f143ad456587a60f5446d860b095e15923adc4cb0eb62382420c3d307aa253c84a90670bea20da3adc4550a9219943c3953f28d61d6c023889a907b) (ReplayFast.packedGroup 6 0xdac310962f09d232946548ae90ae61424b17836b0c4213a44c78ca486d715cc6318ae90ae60dac92d8c4486d730e457485730a1213a465485732c5e549c5748c731872059427484df09ca3334284838706d61dfc5e44ca5aa960f7a5e4ccb309321d8431b85f508950dae3c78bc911120daa0a0c5671966126424b918509fa05043928636988b159c24c918524de13f261ccae90ae61424b1782ed131f02244c78c3895d358bc2b98ae9194a19a4ae18c450cd208dc2408b3d24cd32962b98c63195e58bc57487890f06549c652803b197e50a4046806b282132fe652803b00ce0234310831b080e540c7ff8446994b32fc3108e0d194932fe6038a4f254132d614d870a995f0bb4657808915d215cc29581649967101c88f4caf8ae6318cb178ae90f12301c3c18a4f12c53296224844d008e187c1fd4c4d823624125d8c18518da467411b4b0399ea2e62574d62f2a4e15cc2b3845b080e104c5d892dd189a318c95683ff15d2229c9398b0288b7159c24c84972592116c652459d8e3a16725d8c41317624ab4690896295d32ba411b4bb1aa4e2ec418d94292996482c7ff81fe9733081c5cc81fe976334849504bab894224ea5cacbb1175609e45ca4cab84065a5c8a94bbb9776062c6084ca98ace2cf424b845d2b7932962fe91f497bb07dc5ee8236975715545d54c9f89f212e49014bc98a9e02cc8fc917a949f129c2568a4f28ba2f2264ed60d13052e5e8918b9704692d6603f954e83972d640f181ca992b2c647a24c918e9219744894c8d882217d4a9d4c8980824dd24d8c9b11f4d3216afb956e990315ac0668d25187213a49db4c7d8b1e477a56ec27915b931e656e827913dd31d60378065040d31c62b5815f023e02341e9809d05d931b60c2820098d3083c1c393df22450fc602383f11865319e2ca932e98c733540b245338a66307262bc15702c931561b482112c9d31460b283c72aa9313617680af188b02b461cc165078e0f4a619d3a1046d18ce319916c98630ffc90684f896af00449564b0384022ba60c2808c837301fc57441b787fe50ac9f381b70372513a56ecadd15c6365c569408f811e3122574c01716ae38d256dc79326f62ba40408e1d1c96398c1218add07ca2b6a574cae916162c244c58b02985330a471080dd1d4d30b6b1182732c4930a606b80d31c2908e674781cd2051072e0e58e48835730a411c81ab0ce518de31b86a895cb59bc3b38a9f0f522b92614c2390baa08ca611d025039a3a0a5aed26d0d5219745ae4c1d8a62567c1ba45358a6a54f401a48fd930623f4a6e4c178972567c60ad4b308cd2e3e25884a7171d2c3e25884a7161d302e30e95ce934703e44d1857697fb0564a144bfb82320a7a5fcc447008211325fbc51f23192f161c58183066a461c9078bc497eb159c3858bef8d1a10449824bdfa482468a5eec03b23fd2f6e0578b72978b0e2c8d0422787e6175c1134bc1880e53325dfc28b04ea0a145704bb38b0a50ba5d8cbd7274a30525d5cbab14f52ebe13a8a1c975729dc6858a16916312c42538a6c88fb11f44584ba98a7a2932391c72305552e8e933823697370e3c28f84b90ebe21ec8994b998b9e188a48ec20f12392e5e02291fa971712e438548f9815e570c47c452b880e159c295858501864eda5c0c04123211ab685586ad21612de6244926496eb2ecc3798bfa96e70b9c4da4b6d828e56524dac9b5015a008a5b5c44d089217341fd4b5d842608e25acce57039a404a5aacd21215103467768e8101a23d0a0a0c56902812106418884096770cbc59d4b518246046c0114b4983064392596cf1316592cee192832d17452cde91b8bab0dde2ea259ac6c324552bc61928af087ab0f5427e4b2d85260c4a32ec66f0cba119a4dac9b500451f8e2dd87e29633036c0698eee8e2b0a4c3928714962b1bbc2634b059efa3edc0999046856f00cc15b4afba0d623b468d906095af3be40698f4c958f0e6c1d28b6a95030b9c25d90d529b9293e25684a717f1193e1db864e831703e40c549b5894234624d0c27915ad1b9625c86e4862f0de418b487b8cda1c02322c3790736155419380288bb308cc11b85c9273d169698587c3017221ec66b85250206338433383890e8a0eb41e88645041e1694a7383750bb2572a322c0b902061f0c1c489a12b62191450c49a190f626d43e18103134121ee98581030f8602e41c48745028a293c10788cb10f60334177487b820621ec3e189a1986e2682527c87b149d23ae19c956090f702e41d6814502061f0c1c4874518f602ec2fe887b041e23ac465410381721f0c3c4810314060a0c53f4a4f950629fc50c88e7920223862589682820702e41e788e7001e0f1c3e187890efe1e2c1c4816518e629f4107874506ea293c4a588e102064bbcaed4a4f9342541c11e49a1932e28fca2e8a8291cf02e43e187890efe1e2c4738c1704f22e5a473ca8314fe268447349e193224f6416a49d38306442411b8755291126fe2be918b120126ee0d6820293730f0c19c9386936b4ed405c49b182623da24d3c1331f75268e8c4832a92c73ba40698f3e919b556498a40b982c605ac2b087c30a9602e43c3858d279623345a580cd0d32126436884391a8502e605c81628daf1bcc39f425f816e3bba05cc0b9076e05143e187451a4a03344b186d7071e083c1ba8c8b01df)) (q (ReplayFast.packedGroup 6 0x159c12783870ae62cf46598499230a0bb414e81b70d8a46fc79385f5271a0c0c3fc85cf0ec61dc427e94a10396224425884a7181a1bc45db429d83ca101c2b3849708ba58bc1768b3d078e093c1c38573053a0c0c3c4801f2a6a112c02383d306a218ae25385b196222c4c575898b16190c0e203918526622cf42b38bc90f1d0a760f284070932159c24b845d2c5e0bb459e83c7079e093c3c1877f161e15f4985884d07a643bc4f78047089646fc3fc8adc83cb58bc14e878903ca34843388ca3047a153498a80af1135079612781e50c5658bc14e878906060f3c04985670f52072c2d84723ac9a0e1c7fe951900da1334aa0921327bd18aeb17829d0606093c0f280930f1215cc1e781570ef216c62b9857d1096439c2d880810a1239da2d8cb0715b22404585429d8b6215cc12781e501260c0c3c7930b0ae6007c0ab87dd0cd223e417381010a121c8c482942f053a18ac46747dd895a129c52c45b18ae658bc12781e501260c0c3c7801f0ace0f3c2d8835103961ea62c78f1300de48d23bcc1cb0e2b163ca999466860758bc12780930efe093c0f287132c5e1e0c314830308c60f3c8ef4303849e0794389962f0f060f3c2d881cb06051c4e7898778860718a4b3d83030afa02044258e7921d61c4c305898d15c116c61e781570ae61424b3245118b3218aa0f2c24f012607921a8d66f2cf615ec42690ef06a250c457187a915390d4656987a9152507962b98511003e58bc3c48783049e0bb40f284a7095a0d440db86c52a6a17e4ad794b10b1e189c4b88bad0b961bc444841b7879e477c63181b686a3588cb3d8ad916122c2ca5883a5131e155433f933883cb1444b1783cf049e0dac2d881cb03ca163ca9a83508b6315cc288801f2c5e1e243c1824f0b621b14a9a94b10b1e15cc2848ada8b6315cc0b282ed2c5e0f1c2b3824f0796279495084e9092e2bec0238c708a23093c314962f079e159c28885730a124a82288cd2108c631f437f436b86d63cc2263c325065a2b9a1b5c0d71cad0d4673c80d71e810c0e56c87a9152d0bfe0c2951c849f15cc0b2857306d60c0c05e962f078e549c0ab82ff0b620d44044962f0f121e0c2b58387080e06bc25d8299120a13f418480f70202591c383871d0e4a066c0f68f210e16166c11a86e72b6e082c33f824f0aaa516c3b3424fac8e093c288857910961f7453d8a8f14424d14412424f94f62a3c51084c7105e20cc3ee888b2a46093a1a8c065011a061401d82370cc60d422d8d62f05fe1e243c1836b02ae15cc1818065078e549c2d88621011215ac20381af097613f4b2387072a0225b460581010b222fd438a85552a1259f41a283a116e220945bb471594e2129c4ce8a7a8b6302340c2803b046e1b1c63695030e290bfe1b581572c5e15cc639830300ca0f1ca9383870b622e2c0468b8b0ad6101c0d784bb0532241447e84fd294e52cc1848ccd05fe1e3caae8101260e31544e94b8b830a00ec119823706d2529c184878f036219b461c45b1860615ccb17952706d615ac0ab85b101120f1c20381af097623f427e84450e0e49bc983950321be38f40c181870e322e2c5cac4b1094e2f4ca2e8c0e971738f42be884b21ce2e54650899d820228d407c832d1ec116c6032808d030a00ec11b88a70b62540438ac3ff28cd16c65d88c6d0822445ca33435186a21c74392870a86a3519c186841119690c0e1b5962f2a4e15cc38a838718e616c433489132b860d441818165133a188463a8c2b17560404482499d8a120e1c2d88669122631cc1a883032b86267439143518b620d4428486211fce3c8c10343519ffa16c433495c31226267463983c7070e1c8c1a84ae989721ca2391c0c916e6007c5fa88cf020216422d8c1650e4616c4574472395d231cc2848165006a0484391878f0a9a19c4581d5c315012ba60b28ae90a122c0a38acb8b06d658bc1e39527070e15cc6398715133a188463a83df040e00cc6528303036230e44a583750b360a6449d4ca5ac5e2e2c38a862107be3ffca93820706d631d4b2047158ae62e2c1b5962f2a4e32940b285b198e604842b583c7080e03242d881af09762414a6e84fd0202333438e8c2b0ff21c522d8c1210ad60f1c1c3800b030a0f7c0ff86190c3e30e449d894b132616c4a6a878e994b15cc0b2962f2a4e2e2c1b58ae99ffa15ac65283c7080e06bc06484bb15d213f40c18187187649bc0808207285e437c0bb4b8b806a0daca93962f0ae631cc2848cbf195205944ce838706062e2c3c48cc2971706141ef8caf0c2e2e2a181c06d02ae4694aa083030d8e081a654d62f197e1e242b9850918e600d41b583c72a4e0e1c7fe8ca906a2330e2a78a809983060c4c8910886a32674b03801f06a2305c60e861718ea46921a8c56709ee0d44b0094ea997f15cc284836b2a4e58bc6908b0318ae32fc0b291fb0e461e3c4e98101120a0b9a65fc18507be07fc2fd86230ff22e66080822e96072c0c7fe84f91876081c2fb8b98995f159ca6e84f708221c743854ca9800e06141ef937103fd3296003818515d1314650f8805141930e61b48213061a2dbe38e84668b3b12e42ce4ae987be07fc30c915286d715cc5748b6f06d52eee0c189e096070ffc5814b6f967a14224c7d0ef27a90dae2b9962f06d63142272d45d2cfa2dba26fcbbb18110dae57485730a12) (q (ReplayFast.packedGroup 6 0xd4c27283d1067e3484314818f000600848558e832116108c2d841a187aa137c2468567028258bc2b981f90a7618ac0d086910c421c0e36986670d7f166c3a486258972153c29c41a1870e55841c395b124da21c424885670672189416f8b9b034118ae1c3848d0922159c1d7877509ca0f4431285d3033a137414e866d0a9d18961c38bdc8b6342ac812908b243a47bc641885f04f21ee229dc4df2c5e0e1c0a095b10ae614eca8d822c8a7715cc26f8491028258bc1c381f92a5a0eb462b94670bfa0f440fe8065011a0614296803b046e010401e80250382086c69086a9000613942d985d123661f3c406810b9efa41c485590b50216422a0fcd62f070e05042b981f92ac108b67fe84910a6e142425c94dc83f3137cb178387028256c47918491045a14ec2fa81f90c3e139429686210d5114ee2258fff040508b626f962f070e0504ad883d5091a159c11681f90b62546c360861d0d1a244c11b84b924aa14e47fe853b149e150a2d8c22d0bea58bc26f8387028256c46908623049e49547fe85439efa3edc0988e82845b137cb178387028256c479183d5092215cc101818709ca150c369868d07863ff411686e128cd150e2b9926d0a6f12444388ffd28cd14b6109949689cb0ebc2a144df89be050422880110ace56f401d845d12a2023226fc1410869131e1d4894a89432b0c2254451abaa038c06d8e20886b2c6446a8c94861351643ae41b383660c244c28374881b083c1c38b9687ab009c49182ff8c7a4e420a0d62f0282083c1c3857302ca321469282ff023e0464af18b7286130a6c0da88b285ff0504b1783cf001e15cc63983090756083c1c394ef190a0334afb8d25228a1e3c08c867f04764e1414f859905fe38f45618b9507a90f7e192899e87bb38f453d945d14790f5608084070ace0e1c65984970ec6114422e863d07a60614044804f07be029c3048e3d0afa213442888230f4a11bc35f8a6c85ff050469281192bee58bc1e7800f0756083c2b98c73061253bc3c7823b053e16642b380cd070e1d149118c1d18ca45146428d2124e60f54640818505fe0f7a1eac7450ace14b429c8759228207b495043518de62b02184c141041e1d5c985430385e2305214ec7471795093e2e495a483cb10342fb84f883970da407a84a0836f3cc40698ed4835717348df414183ca093cb1783870ae606dc0d5814100ca4ad49a3830306e208ca0a0d62f02821e243c181ab036e0f1c1e781e5080e159c1278b3d09324614a9a867f0d86072c1e584fd180e1c1c14e84a706122e4c21a8abe86135294b3e83a7155d0a76381934700d20cc482081cf202505060d581b72c5e0794127857302820a743c78745060701941e383cf070e31cc95a8351268e1c8c222823307ba0da402f41418ae658bc12781e5036e06ac0a08b3d0b6105061e78141053a1e3c3a28065079e4d1c1a884450e050a76389874700ca0f3c9a38351088a0f720a0c4072662116c2228703268e019c0a08c44835706dcb1783cf049e0e1c0d5806525ae0a743c18789256a4d1c11b82330cd22644315962f036e093c0d5806525ae0f1c1e78387256a022c9a3964d0466055c1b4899106050a7612787a9053a0c221a8c065078e101c6398723256a4d1c5e084f919f608da184c1b70356093c2b9878f0e8a019496b962f078e0f3c1c38c730e464ad49a3823313c20da4181c05f0612202c2638f60853b06dc0d5962f079e093c3bf806525ae58bc1c392b5268e08cc4c889ef060615f20d5c1b72c5e0f1c0f284070ace093c59e8499230a19fc0d587830f121b0cb3d81cb079613f4b3787070af2212c8738ae50ece129c58941cb9fda4d5497f41ab83ca101c8c28499266232cc59e81b700f258bc1e78567049e0e1c2b98b0f0afa213c3db81ab0c6e1e3c2fe84fd02124bfc4698139007e278440541ab849e079459e8b0f080e15f442690ef036e461424c962f079e159c1c3877f0ee213f47f692ff11a606ac01f899118f106deb1783c7079e0794203824f0ae606dc14e83510c4a1e2400f81cb094e0f54362861b0c2a1c2c1ec953d0a6e14bc29a84070ace58bc39184fd180e137c383871d09c91c8e0ab872287ab0f3c225934f034d072e20381cb07aa3c4c1ec462586a20a740db962f079e0794203824f0ae61e3c44d83d50b6309cc5c743d58396247c2258fff0e050d4614e81b72c5e0f1c1e781e5080e159c12785730f061dfc38983f10396477c97a843f0c4a17242e585cf11220d441ec93150ee2315c28f84fc86a3129c2588c0d0dde301214ec1b72c5e07942038567049e15cc14e83d50f12007c1a884a70b6219a41ec89130d161b14348844b126e4d3c25c823718e64b321a8c573003e1e241e7835102ae2e621eac29d036e58bc1e383cf03ca093c2b9878f11362c3c1ea489b8e8a159c22a8ca30a9a02bc5b682e702c90f56b1787452616101c2b38387028a0324061815707aa08bc08087f90c4a46fc2fb93092a790f56225822f0202012c1ea86ec853b58bc1278783053a1ea625889ee853b15cc14e81648ef312e423a43f1880e159c22694cb25ea4b621eacfff18410a76b17877f0f0606dc1e383cf03ca101c2b3824f070e055c4f783f1053a0f641f7877107a90fc622592f50c4a15f43fc8303909a43bc56e429d9ffe0fc47f791fe836f58bc1e781e5080e) (ReplayFast.packedGroup 6 0x315c984402f894e00ba14ed0e721d6159ca28958b1a7614bc490402f804200bc0b7ca1d050627d2017c0210a7e00bc479810b84de281a017c021000a00bc51040e789c6520a054c0ab13e900be137827916c10016b17877f000a4ed414e4005a61658bcb408889004202dc2538021080e1dfc16484170b6a14942b483af0eea5a047ad83890e8a133c8128cb31dde422c0b7806323da0324061809f102620641ba913102160404b008f7d01ce00bc054800482170ebc3bf83890e8a1a0c29d86ed0b92174caf4810a832b17540ca4687879e069a255c0610d0d118e23184aa86a749b41a944e58cc656da164c4e528350ade16482b68eb31e3446141718b7605c2266c3a909991c8e0f689068c6f0e8431b42fd85fa57f238ac74d0f85169601085a48e2710dc942470380ca4ad2374c20f19151afe2dc8b528d0f17cc343463782221e9a315c32519d518961c5893e830f52f40c385fd0635186e05182188bc31dec216838d0b62138c28f875d0cbe160438c94828bbb0e5c1cd8b9280530c9c1bc80288b630e34271875e8a272114a09864d0a26209a121cf45048640922a7c26f168914b62968a568a770e3437c875c8a6f54d45fc452d946e137e2aa88d6895712ac5c28283164d12ae13c826f169911fe5a78b8888c70a2c13a827f165d0d4e9128852867f08049ab82068367083c0d942ff804e0bfcb3b423987fe08e4a6e42f58bf213ca16fcd5f21750a762b9850916a9092602083fa84730ffcb2b41c3870e23aa0c3c4072662101c2b394bd1966461431b414192264a3a08cd2c51b3900860108119019a4c2a08cc021023232149854119ac5e00846328141119607c42284021830e0504010962f0ae604640e195310491070e1c3856b0126070c032956318ae11541ec8407256a4d1c1f7847f046e147c33784fd09ca17f489d8b5c83870eb42b5815f1fda10d208cd30b030e0504010962f0ae6070c3348913070e0eb41e8856b028a117c08c947b0d221b4c0ab8491115608e420b829d0c3614545fa8353097208dc96682f518460b7a17ac0e31ca239d474b8e430dd239aa16fd0b1000612ac83842398a12189c27a85cd17ed070e0a0962f0042061c11c841707b2101c45582df00fe553c72891bf0386173c72142df93de12c4845902504f2320a11cc3ad0232055c2b987150a1208e423182de823315ac0af8c290232047c5ed422d8cd2317a0c3c2492c5e05040108573045a059420383d90ace0e1cad88c37075a23ac7fe81010cfa061c27282f509fa21c493685910cd2570c17342f5828a101c1ec84bb182e0b9c2fa808907de112a0c3c3ed0cde061c30f85dc845b0924b178021028215cc17a947b02ca315c248822d28ce17f464842f58ae600840a0962f070e30dc47582df0cfa15cc28484b1095a2dd486342df8ae61424854422d98e614241c395b11ffa124411694dd09ca147c3378b0284934c2c0108b3d0ae658bc0a08567075a057c08c811f0a1226d40578ad6804315cc0b2852d09be055c19f81412c5e0e1c2b583d50042509417a824911ba14dc03292b5268e4b5c11b82df0da114de29684df2c5e050401083d5067e055c17a8249075a0e1c1ea86d10d9e18542cd935f0456575a124c387075a0f4428a86d10d9e247c2e48615060609242cd42f5828214b404982f48a5b0cfc0a0962f070e0eb41e880210a5a07f4368452d82820cfc010959902820bd626f81570fba0bd216fc615088a10f42cd82df2be50c0e38e87250605128657484f8867f0504b178387075a0f442b584df02ae0324061833f2b7a58bc0a08021284a12849a38093082e101ca9e8bc10a5e38f422284fd0e0e14b425884a7171e59f4607452da1663bbcb1b90aa894307040fe81f103ee22c41f8d0b31f6e3bbc8559025000633a42f082451b0d0d4e0c682b1058650bc173433f89be05040ab88b105eb574c92a854285bf1ca460d933e8427159c431858f280907e630e8466834318c42fa86c10d5100861ea84df091a12440a0962f070e15cc0d08f130042024c0328417256a022c9a3964d007a14b411b8233075a0da462b81f904260c4c38e87250b361aa2109c38703f238f479385670ae6145416b82130d22199c2cd854f2351084e9368b9510e240948458fb7215642dc0e7885483f318b427285150057174416b402183420f5426f848d028258bc1c38573004200ac10981f92ac1084e24684910ace084c3488703053b0ea47898f270c36244c34687230e3a092614d831284270ea4789838704924894250836906e2084c3918c7f0d5107e6b17814109be12341ea81a1004200ac19f81f90f560684010962f0282137c24683d5005607e434885670ae60a74793861b12261894346429d8d7e1b4a0fcc4df09220504124922508960fec0238e3d172a574a015c567070e15cc1d7862d06a61dd427283f107a20cfcaa484dd0a9e0a72010c4df03423c4c24881412c5e0e1c2b9802100560f441d4822c8057137c24881a11e260f540a0962f0ae607e434882df05b60bd42cd802a85eb0ea43a4871d0e46519a015c21b0da6189c2d985cf185a000c7419025211617cc01542df89be12440d08f13004215cc11641f989be12440d08f1300420f54b17857324da14dc0fc874505be244a0fcc3c3070e1c8ca33872505ea084c3544021828258bc1c383af0c5a)))) (q (q (ReplayFast.packedGroup 6 0x27cc42b88eb067203dc5dd407f80fe0cc409e811105122f8a177c53f094e154c2bb884f0f6e212c41c87e905de28d45238291065a044438882eb1146543426c839d1905139e072857305de27cc0b295c714420f7613c8a8c85df0a2454640e5a6160eb429f85a5094e154c2bb88510f5a21344188387000a15cc26f87890cce335c67095610a06147417783dd058a0b1c11b91ff1f0e029c48180e51f750f761ee84b7133628d226fc53f0b4a129c2a98577109e1edc00284df09ce1cac52381110e220c94289832113e5144e19c904489cf169429f84a70aa615dc42684df21de0ccc2738293144209cc4f98bc51e4218f4373874f151d137e5478271146903f638b94028123137c25385570a7e15542bc884b21ce34bc07e80b726160014289885f13f202441418a4281231e2439580908a2714fc2aa8579016e15cc28986b504fa212c87388432a5219fc14189ef0aea287235ac53f0aaa15e442590e7140e23cc4fa80cd13ea0a24421889113b5144e3c488c50a7e0e243c495b10aaa23743d544df894e155c29f85550af2212c8738d2f01fa137c289452d9186282226fc55701fa137c2aa853f0af2212c87385730a5a282413e884313e219fc2bac8b118ae5122296c555108a11862308a0089bf155429f85791096439ca9487a8854f09bc50440fd894e0a9c98583ad028a001407e820f0476033440d8d24898f4824474840d036a264a07ec55701fa155429f85751096439c69786b52616155c07e82a70a7e1d141c3857309be23cc2968a0d0666195462a84c713a6070a296c5550aea213c3d1884b21ce14b226fc5550aea212c873952914390a9e25385570aaa14fc2ba884b21ce34bc07e930b054e1d7452285550a7e15d442590e71a5e2134521864709bd1d7629f86b5948623cc50742a78aae03f498583ad054e1ad226fd0ef0aaa14fc3a983450fe61db2153c5550a7e15d442590e7070e15cc3c795b1054e2a2c14489f0898f0a244ee40fd894e155c002857301fa0bbc3c485730e56140c86442ef870e1e24ab08ce10cce2374ad885032bbe04041088f87101601fc74795bd012a08da07ed30b000a03f4a7782ee854f083c9f08843068a19fc15382650c7a1032177c5550a7e15d442590e70a7e137a07ec3872616051400286b5041e131c07e86630b36164c0da88e881fb139c1078387075a05148918913081a08d4008950506ea1ba41778045256a206c07e822e8d6b15542ab853f0aea2134877884b21ce1ad446e952918a11ad62aa8575109a212c873884f0f6e43bc1c383cf0e1a54a46288a1f0526114c2dec6e727f23c8407b956713b9155e0028103094e169405b89271ddd14b63868843065a1ad439e4513948a21144fc44dfa8ba283ca948a3e800b0014b17432180fe0c8409e4005800a14b45368021050627fa135c0cd08690016002826b2616349434c914b16961b441ad87b126c909ae1358005104e1e24603930b2bee4a8c527426b800a209c135852d14e109ae135852d0aaa144c1c48e3d09be38f446e95b11452279c4d18a668a2709ac2968c070a26237426f45138afa213487787a514dd09ae00288270a5a29c43c48c0704d60084002852d0a26137e26f8a3a8a271554603857b1096439c09088b113fe09f44f3426b80420014413852d04d62d6c2898abf0706155c4128c0884d715542968789000a15f442590eb04d61504b16919f10c62f52135c52d0f1215542be884b21d600843558005047e09ac3ae919f0b7909ae425852d00421e24002886304d516f65ea89690b7a2d02135cabd04d61ee23aec4df156914b698580050a5a1a9c066959a8a5b129c296827f0eb91a0e1458a068a5b129c29685730d0605ac9858005119e0a0c54648cf8a7e238c42590e704fa0a0c2aa89ef09be233c52146838a5a15cc0b5802114160084002930b0a7e238c42590e7140e1554144868313b6233e09088b091870a0c545475d80424c2c00295f70eb914b6253852c91672c8c09e452d9186008405b88b30a7e14b43c4875d118b02ac77748c39166008446185550afa2134877875d28262a3a461c53f0eba211452284df151d1d763ae8a0a91674c2cafb800491630cdc4ad48ab8ba6175cb44489b86724d92349c69316391936553864d1589224633f944890e34b5ca7f4863879e56aa42fc0ab13f121560d48ec1191506ce01981b2904f15a44b947ab93b628044d189f6813f027c86f92a4800b00143d58a14903322c44df8a6c8fbb12c446247b98aaa209455c47ab800a09bc01089fe8f4b50c451445b5824222ba289c7890f063042002c4a7000a16d43d287ab0156144c1418b9e8a2714fc28947ab8f4a16d40108005165e2cc4323857d109a43bc8de86ef16551e9600285b504de0084504857d109a43bc5038647237a1bbc50045b58f4a0084002962f0f564ed44ba85b48f57001401087a50f5315544fa8845143d1e96b1793b5000a4c2c01087a50f4f09bc50547a58afa213429f967d0e0e1e94137875c8f4b0484457826f141243bca1889f68ebb14fc341c4df13f1192e05589c48b6b2e84a098b328a4b101c14e42c98c8e192c55440a98a7e3142017c121189a06ba002c4a7000a15cc284962f005e1e248544005894e00bcb178789080e159c002853f0ae6008405b8eef032202a41d28c97215e1c1c33f94bd2a7a) (q (ReplayFast.packedGroup 6 0x239c51844ad803e340425680912d0e2892256ca35146615042aa8579109a43bc256876d8dde28aa256d67113ed04de4d88137026a3d620ccc201121206620f4ce331cba04cc714410ba54a07a200fd62f003e042c25645b586720b4a256ccfd01ca15c400682791515042e08585a50aa615042bc801f2c5e33f407285710b6a155c07b884d1062003413c84ac8b6b169467e85b489af044438884d68b6b154c2a08579109e1e8c13c8a7714861bbc315410b803e33f413c810a895b29dc2ba8a8a87bb1c344c041678aaa209200fcd0102ce007c0729687095a0f72261c4550e8a05142a6856f0a7212d41c689150dce1bdc87084c3097e0f2c1f1800b24664492256c01f02ce0394b4384ad0b6a14f45398a7711c254a22dac8ff2cfa1c3453f44ad895a14f44738a76895b23fcb3e87070e1e16d4521416781ca007c13c816714a5091619288fa803f58bc00f876d0ad60e940728573095a1154b2394a52cfa19fc383953d260a16d428483ff048a40823b6c7630f8512b61d28555095a1154b2394a50af259f433f884b0e0e54f487385b5274e28e23b1c3a50387070cb2381d0838745cc425401f87ba070c0728385075a15cc3d380210cd21f0c547801f0a820744426884f14f620c43d184b70dde130c31583e3148e120426f93fc838715cc3d381c304e627ca0b3c56f028a1f142a6838d1f9a54fcaba81670d761d7601d92328e7b1bc439d887710f220e4877946c8e5f25ec25f406f80de1262396d0271ced1c860988f7886070c4c2e583028e371c2c34696848c6f0e9c38686a08a470d6429143df8c6e04441ef4639874e43ac873932b2b1602f408494490ede18e218dd4f906351ad61a3910c8d1f004c0038c988cdb14e427786fe87a711741e94639876221522f0c70d276254a22e1c36106d20a5c06243498ef60d242f044938e32124a2d7c5590e1a440c89593b28aef151c32386ef0fbd15d625b8b148a770e3400a44e792be126a271c6630da5131e37b8580894b58fc44186d2853f152c2d841ad83de353c2e8878b0712152c3a283ab041e232c17f823b060a0ad44c9869f11d2131c0d6829f00165414634442d89fe532a1cac9ab22990e3e1c7866d0b961d8a190c38f0cda246a108d0371dbe1194823402b98660da4015418f87160c82072d62f00ff0e5427180910efe0e3403f85731c7a4c2c63d8707031e12942a981d10222212c42788390f6e440c07288eb1619063e03f84e301224c2c108842d031d138eb178573000a17a403f8211072a28ec0888c0703a2213c3d187b710961fa40728711064a1cf44f382eb027a182419c819b21e5129e67e930a885b12c467e8bd2872b084403f8005072a15d4253439594d228a451d829114960e5418b84e70ff50846048807f04224c2c2bb84e3085a29b41458a4a885b1dec21680bb18f61a3c38d85c30b0214ea271c747071a19543bf892d066631ec31c87210b86138c29d85d5291115de1088091261601fc002857514d228a4525855306f215dc1458a6c8aef2b3c50a83971c7a16ba2bac09100fe00142b9877f0a0604047c3853f945203e4533450da76a0242108d62f180e024403f80050f860744426883121de4c2c253850d14de1cbc4ff82110aae1b9c07b910514cd14369da8a6c894f001403f84a70f85024603f809114e103f62aa83a10e2e03f428695088123001403f80910a7e15542ba850d01fa28ea2bac07f03a2212c8738d2f147514fe5e8899728b90246252930b012201fc53685550a7e143440c8a1509621c342be884b10722c8c26b453f80fe29b40e8884b21ce240450a88430cfe0a24066944913cd03f6697811101f9147613a827f1651024671e851d00fe0014534809114e1147671e807f094a147429f8a4b03a2212c873807f0f1229c469788dd147514fe5388a6f0e1a114c3778a668a3b074442688311452147453344a794de09c451444a5800a01fc53444618e0e0e8c65e43dfa9ee0f7a0c6c35b07a102a619a93f880ff58bc03f84a7000a15cc054877f031902a603f93b5015212942a9853f094e15dc42690ef0aea129c230852c8aeb504c46144a5800a15cc239c103124e02dc2818ef8815302a4b1742e982220ba2054c07f094e02a40c7c77f000a15cc0c6c503215102a603f930b28fa01fc9da853f0b4a129c2a98577109a43bc42587e92616063c05484a5031a0d141a388a3141d063e03f93b50a7e169425385530aee213c3db930b031e06344448279148604440728325027a27bc03c833927f506361c3853f0b4a129c2a98577109a43bc3a3818d0caa0ccc108855718aa1b9c07b8473118229e20c7d3b50a7e169425385530aee213413c818e8aaf0e1c0c683b586664cf2108c387031a0ccc94e418fa1de2a2ca188a30831b060c3a3838b0caa08441da8293028a52cc0c7818d0b861bac9158b2d184d129650f84a51439147637995f08a2717f439644e78fd2228a26fc293066a060c167958f1e4113661b4835b05a50c860c1916881231c344db407fac5e024403f40e582220c8203fc00500fe02dc07282ef951a0a0c50540e58322129c2b980e5070a2a0c5058553108a09f454789f30f1223aa072ca83146a282c138827d151e27cc1c487892b62291c39587111e0101fe072853f0b4a129c2a98577109e1edc1c3857309be139c177807f148e) (ReplayFast.packedGroup 6 0x20c43db87a302750bbe15381d10aaa03942bc884b109a213c87388310f6e1e8cb17968702771554072845f003e04ec5398a77051227a458d88b10242274209dc5a500fb03e41958555003e0cb42ba86f30a3653a409d813f0e76178c084807d2cc222c414189da854f58bc07284cf054e5a1c2a98a01050629da153c01f00fe15cc107823d28b2578464592e1066e315c18741d19a02039442185a500fe295cb43807f05dd070e4f4877f13e106d622a9296836757fc4a54167841e0ec44a58593041e0ec44a59119036a06cc2cd8234803f4c2cb17816703a2070c00f8a170316287a0b3d30b0ade01fc15385550122115403f809103864c2c0a284c30b4a059c22987450a9a43d2229c1c308a64c2c00f8a1701f22024412884c8987070c985801f0aa6285a153c765038758bc26181d1261615f41d2801f03861694153818b04de28020e1c1d10385130e2be84c30aaa1d8a261d30b00fe024422a856f0afa007c0a2884b109a439c4188901098629dc0c580f910361d142a68539096a2b2a2bec07f2616007c2be818b14f515f6b17807f01224c2c00f88430b4a15f4b4387dc8afb01fc547807f012215343a2930b003e05142b784550a7212d438b884d00fe15f42588a8c8e2f01fc413871710622b2c53d484380fe154c53d482781f229ea412c831159500a629e80289037591c47f8a8a903350dca58476580fe28823adc4550ace14d4afa85408e2f01fc38b452d8d4e0ee4a62407f80fe58ba0b7d46f29bd01fe985816f28ca01fa0b7c16f0eb60392138cf67079e3e520b7d3b502de007c1388825031629da138d3b504e21694296427182de007c2a98a7882df05bc40c93b50eca008413887c28ecb00843e18a8b096215f442590eb0eca263450f48199032206c412c4b112ea50c240dc4b10afa27644258925143d20669da8a0704de28723f9d4370d751f7e3d089648fbb09bc5b147c5a7024ab23dcc067024d155e30e85568f5b0d64b3447ab8e1a1c445e347a981f229323d0c70d0e22291a3b7c70d0f41178619685e08ecb2b042a9c553101214f437993032be11c5e29e8a7a873b2b1c5c4839d178d1b5e38b876e87bb1d941ee4575865a1b5a1cac369072914a62a2857488ff524423f447d8a5211f23d3c5592869124e2cc849281cf1684073402f876600ba165c389059516ae0a2891c87e316ac1f847a5879226e23cac14515010d2e2b3834a84273494109447d8a4211f2182c7490609020e25880828f275a1c3c488ab07e5183e42f8a3a8107020c307842e8f1f1e3c1118cda8f1f2fa480244978816125a3bfc91715991dee5228d9714790d4e99a8353230915fe59a8c7a862f34bc2bf83168c77171c31d476f92fe34ba3b1c57d0af212c4261466d8dde2932325c64b139e2a9232cd2c90c0254ea165c78926c90aee16582ba8caf517452146199cea134474c45ad8e1a2bda2d5c5ab0b5900162b9800502c916fe1078b490cae16fa2dec4212119140e28f93ee89eb434c84a84d11f7d131613f8ad083d300fc9174137826e07a2239c18929f90b4e7d884d12101001600280e481df07b41684005800a0a84a5c816e818b186430f8466800b0a840b780050ae603bc2f4816a800b58bc150816f019a0394150816f076e03bc1c283d1028a001410781410cde4d7c062400581de0a840b788dd000a3494267930f25ee240c0588c2881df0394150816f0ae603bca32879481df0a840b78d2502ae0a840b78d2508e60a840b78005099e03bc19c8385052659e40d48c8b04c6085497684c481df001426782a102de11cc19c800f070a0edc48192f7234602c4077946505a63fec2b994d30f1d11ce1e782a102de349400282a102de003c26785730a060e141db84730526502c4d7887117c21e4a239c903135e03be1b480ee800b58bc23985bd054205bc23994b9000911ce2b985a509ea001423944f5ac5e0e14150816f09ea1f0c081854d0ebe1be437b80cd0ade1a7c96e44f5854205bc06682a102de58bc27a86590bd215cc59e850901263d3485480d91d1d1966150816f0ae651943c744f5854205bc066854d0e8a15ac150816f076e0514aaa84550cd9128625084f48bd30e1444d456d9aa638c224ec7470ada12722dec1d10f8515c6a2e89f88aaf1984369454188aa159c9828c2f08221404990450d8132008a26bc53d13a1130e29e8a76895b16dcaa644538a7a285a0e8d6870a1905be00f930a80bf017c64940fd870e56c200fc01f01fa28320b3ca21143a27d44948a1e81fb007c0b3962f03a202440e8816f095a16944268831070a288450e8a1701fa14f4507828909be27720b7c16f08a612b62be84b11439114e4268831109620e487383ad028a28842298a17143215549d28a1f0a7a50d45078745021213341e584c30cb24a920b7c02102dd074603f85710ae600342de85e90aa612b43b1854103a2212c42688391062285c25b857509ae03dc2ab8a0e8ec715c40068a1e8b7b0084256ca1f08a728743ee89f482cf33f400f84ad141a0244b438a1f0ae65a1c3b185e902ce15040e8884f0f6e0e1451080fd0e1a283c2298293066616f23b1d687143e00840b3c9f51442285c1c18166895b007c6808a10894f55940ff401f803e129c13c8a30894f129c00f8d01095a1dbc2d28a35144a0244b438762895b007c256876f946a))) (q (ReplayFast.packedGroup 6 0x6ec181420b8f120e24135820b2b620b9613e84b2841709ac055837f276a14f43a1878907120eb42be829106320e8413784532ac2349406692a30d322d2c1328109055a066c3d8820b09460b9436587eb0c7a208c3ce85190a1e11ba3f2c66b111d00ae1c58237005608ca3eec33515e51ef67df8e9302623e320eac66f0f79071e0ea901d038e3fc20eac1e103aa3f2a3dfc41f1d091ef61f69238837f000c0df95fb1c9116f621585bc8ef70cbc57844ab89561f1a1c7c54b071d0f6e3bd8afb11da0f6a3d3c413081614122d6c7110b591dfe93296388ef72bec3bd8427083239c23bdce650842419235bd0d7219e1adc859477394ee1bbc545475b946203e453b44df8716137a375c32f0d6b1c341cd889e8d071e1431645558a96259a2a0cb8d04ea2f9a28bc6eb2b72008a1eec3dd0f562fc2252d63f174509ae13586b513f615542528a090f0e1a0a252c6b513f60cbc2a08a0b0736145a135c6b513f61a0c35a84a5138a1d6c35a84a5138a02dc135965c8eb752e4b2e46b5894a27140b085548c6f4e8c35a88768a83155425289c502c21504503828b13f515062aa84a5078a2712252d2f313f6129450385550a82282c3c28279025a27d20a9c4ff02a515062a085552ae2280c27f88068a834bcc4fd84a5140e15544fe85410b1631dc4fc952b010212bc4fa8e831636024a2a0d2f313f612945038c7713f227f4305952b010227d458d80930c523a120a8c55d074e508c0a84517a2162802252c14b0a82129428b454182c6280c2aa877314021dec31b8a0a8a2f145c5048541276a282a2a0c5550f1a15743ad451793ea15543c68a0103de123c6a796870a961b9c505863d13fe18dc501935d0f7e208c41892e709fe27f42518516894b15042aa834d141615743c684a50eb62822252c5550f1a28044ff855f0a960b2c2c684ff094a27f404083e50946398489f8d1c8eb728043a686ef11721d6a2a0c5550f1a2804b43816114122714377854113ea0d345058c770eb727e446e89f7020219f4a0e45418aaa15240b089c5047e02fc9da8a0b1d9619fca588541129e1d6c038964d16711dee2aa896f0e0e0d344fa8161125627123b9c16113891dbe93284be8ed715244668db68ecb16544d947638a924c523a5cfb3208204cc7bb472d9f1a3efc09990528e3f3e447e190568e2f3e4c7e2813320b515b62b68fa28d4701e44778421084e419a0c8c19114e10b261648aa50c922af2326c64d1575195e0a38681000e0dbe082898506de0d74013863d26950b3e1b68033059d178637885e08c8b17342e986d282174e4c08582028bc70d64a9c4005800a56a22e3c00512ad16a6002882888f7001423d45a5800a2a1a2bec005148115ee0028bcc8af300145ff4575800a29f22b9c005156d15c600289d48adf00145f24555800a28122a9c00514a114f60028a888a4b0014535451b800a28ba26bc00514e912ce00289ec894300142594453800a286a1b5c00515090d460028c0283b7128434894cc82a715740a9407580ea019c22541d983b60764624416782ce576c1b5845306a1132e5388a4b14de28a43b98a6688a7114c37442698bfa164462682690e4d130e7bb841b1edd12c62c4853882cf1ba40b38453870e0efe066816286d71a64aed41678dd20264107836b02ce08d402280b282cf18f4331802702cd0daeaed86e90352083c04c80112a0a47ecade893b030a21b42e4820286a3083cad0911286571e6c02588d0864f1c7c35143178b26171c132430f8b9221b2177c7490e96119a111c3b9271508860358414843f087c11082231d790b7e2459264855b001452f42a7854e2ac43778ab2854f1bc41a8429d85be1b9c4248d5f2179092e00293c283a31cb40e8909f084e41ca0e8c42b26d5070e0028afc83170dac06d80e31c3101be1ff806f22a5056e0ad8b170de22bb20adc6ef0de62bba09dd19508cd03962b0853881230e6c9f0408397722ef41f28bb480ff313c8e5852880fb00140ad40298db612fa010c0050495007e265887710f2439c3f282ad0ed50016002801f00fe008404894b92615008603e8029145628c407280290a7a007c01089c72bee51745114021805214f4258802113ee09fc51285550af6214440f884b003e1ef4292829d1446289c1fe8b1b0106277a072c02900fa1554515853d146212c42bd884b107243ac00f8a2d0b52271c5168a2b1a4a04243d3407d805201fc51a40298052591c09d85550af22134877807d28ba1dea03ec13b0aaa00a403e883514f101f6014818b0b4a591c09d86450aaa15e442787a30f6e2134418884b21ce039422f898b00fa29520c5c0292c8e04ec322818b0ede29e20c5d6470aaa15e442787b7109620e487390eb003e262c25b8a550b5203e44ec832b038622c4a069678827700a403f8a7b03162a3a014c0e503a2155409d80290b4a0a9c1df837901720c9c48c929f100219fc41688190ec50a9e0e8855501ca04ec01485a50e8615343a2801f054e143c29e8ba914e628f450083ab2d0e0e241d0829106fe1d8c42590eb0fe2539410584d70a6605140da42a7ac5e0394b4381d1027600a42d285710506195a014c2a7062e0e6c2aa802914790a9e2aa82a71096439c697855314790a9e5668a4d2d0e1d8a09dc57329ea0a9c0e8855501ca0bbc5d496870ec6212c426884f21ce) (q (ReplayFast.packedGroup 6 0xabc74680e3214d0abe17b81f1261d0a7e3d882f7082e07e40f88958852b0a549e88c00852b1c343888bce84e30edc34983168497083c296405f85260ea402f422f8afa08bc0b2423b8d560082117c07d0a36001429e88e50ae908a61c283b4844f1e1c612417782ee28c2109c4b304e6114a105c20b02d5070e12581c28417169403e80210d1215f42b896870a36149426b93b5041614f41ef857484230cb451841e183c20aba0ffc1fd0c5107e69f485bd0f7e39ba0e6c20927fe07fa0e5c6f314f107162cc89c082ef1bc43798c12825f0bbc31f41159192073445f40e58dca576409340c38a92115407240bb8bf2511a04fc5ed0c81018624c815d000a253c00a835900c202ec06180c905ce027c2c284bb061253740b092c109fe1e6c15f808d022a0cbcb09411582ee292205dc0610ad60f4c24f409f81862ecc1734061800a0584012801506be253c2b5814b028a133c24c8a95092a03340ab852f06120d2c05d8707013e07141bb8fb72166422c03085eb080a204c40a87c924760454150838b016e3bbc05585dd065e04bc82382bd02e2000a08acfb702023df458280e9067a0b6c08a41c5838a072c1c581010cfa2cdc0c28f7a839702dc0aa8eee838b0d6c1ac838d0476040405b81551d5a06163d48a2482ab02ac525409f8932055c00a835f152a05142b584950a5e0d2c3838005299a13fc18480bb019a05841ad837706b2253c04f838d047605542518a4b065e177409784251452094453341558202253405b80e11d61027e002849902ae533427f8309002a03340b08185013e118c1c581010cfa25344d48f94813f001424c8157299a0c2405d816109fe00541af8a95028a15ac24a852f0696253c86f80cd013e1c9438e815508cd061624c8157002a0d7c54a81450ad61254297834b000a253c0b090df019a0c2405d94cd09fe027c392871d08ce0eb40aac6d10b921b3a04fc511013e0e2c33d86cf0425027e080833d1676089c4a68f6880570fccb1f8730802b0f5c00a8371000a253c2b5814502c234941e58309019202ec54a8495299a027c29784ff069600ac44185f708fa055431185cf0bb258240bb8b7a82ab055436741778d4623bc73584191ce9055659085f709fe0da478a85c90b364a3438e888302aa221c52c8211227e575a0aad5d725d207f404681e9052900ae3688371152a05142b584950a5e0d2c00294cd09fe349404f90df019205844a7815500560fd4b1f804102ee150404083ad1d0505de35b86ad0d5e1acc866402b805644cc24382291e2a1814117402b838a00ac08081cb030a07e49568c3302ee07c4117c3f104270eb45bd402b830607e495692e9005507e6101820905f230ea0e2c09307b62b520aac1c10126084c5ac410ba55a4d5200ad4bf0029013e25480ab1d5900be30b81f8802b05141ba80050ad605840aa85870b16126424a90df0176030c06480cd02ae14bc1a586e1002a0bc41a08c3b067a1ca437685f7021634cc3688462802b05141ba800502aa12640ab85870ad61254297834b0dc2033406480c30b1602ec27f8161002a253c01786550dda561461d87292b2e17dc027809307b604dc15b81c515f100be3708499019a032405d8005129e133c080802f2c0230ec59d87290a22002ca8285f707e6023411783db1c5625347af8ea91eca3e647ae402f82021b8424c80cd019202ec2b590df000a253c017872508ce05dc138829f16ce09d45d3429f82020a561138b0484e319f4080832d04e202041138e571ec2410c0498041007e0aa430e898684e319f4080894d13523d9a113c4a3099505de0808717026e2c14956804102ee28c4536832d042105de35986af0e5a172438f41558932055ca66404f88e643c200ac155028a0dd4138829526be1954002801502c2152c4a7856b099e013c10d93cb0932125486f80c30192055c173852f0e120c24a66802506961554aa4829f09fe543c0bb82bb056a089c2ef81c506d6221c1d6874b072a0e821d6c4a3095e29b21d0cf6b02663ea21cac41b084a130c0998fac86d70dac81e8395205e40d47eb87e320210e5620d91b910261f244238fe086d741047d2903b206640547ed8419095632c215cd04f134e3e1a0e2c1c10389013e32a8005002a013c002854b129e15ac0a28499092a437c0ab852f06120d2c89985110ced013e002894f016e05141ba829526be195400a854b0ad61e1c2c68499092a437c2aa913309fe055c173852f0df20aec15a82b92c7e0d2c027950f02ee4a6a138c0050a9605141ba856b04e20dac1ca8787092a1d7c899830512810e56002816108c50dfe055853e86d700142b5854b028a0dac1bf81212c0614cc2c584f286ff0c24002436b8ebe44cc182887a84e300142a585a128b21d7c13883098b165332138c12117f500361a8870f0af5001603e851b02d600343a6832d0de20404002867d04e10c0e3308bef0a0100360b585a5060614941bf81450e8a15340da84b500fa146c26b836b0ad6003429e83950afa57dc18443958de60cb41d0870f048a4ebc43c850b10810dfeb43816a86330a0c13540ab815609aa184c27908a50c0e010807d0416146a0edc40703b5082ea7a807d0aa616941c493b50f1214f4105866719c20014080956106120c0c2be8b830a2a1c3c7c24303a9de0eb40a28cd5024256c406486d3072a) (ReplayFast.packedGroup 6 0x49cc4ca862284d3152c03e40c78ba6471a000c4a10b5220ac000879e81830edc0d495db0dd2059c06380c102ae19a4ae1897d0626193ca1781c504d10af632283fa85771bc428d42b78cc2140417795f4856b4bdc48180b085671de428042af9cd2038c83742ad9dba0384822429f81c6037476a429586621dea0dbc1b70523036c0708e9e810b021407341f9889a07e4073428f8c8a0fe2143c39b04ed0a0622583db01cd06ce36e81b284f70f9407342778ab21c349d74271867a0802136c3c7079a0dd200fc32d0e1a156400f426583064cb2129d5052729088e22a85610d4e216c4a7849b0196345a0f0c6690da5065e9e5866519761e1c498854b0ac21fca0becf951f2e1ccc7c6414d8a3e149a096c0ab1451044e0558a66821b3c5c1aa809281cf044c4e6810d14ca039c53182ad025a29243c58389029a29849e5826b04de09f450989e52b6217a451c88a9144d0536156812d1492039c53183890f1604345328c77051228e4ad889e4825b0434532832f18ee28e40a68a6104ee0a041438a13025a27f20a6c55d01ce298c15693cb04d60dec13d826d2902279450986390ff5044e0738a63055a0584524828b04fe29849e589fc821b039c53182ad091e29243be854b021a273437e819a821b039c53182ad091e2924197877d0732044c5138379287e23c43fd8a5d0fd218b451c833d052204343fb8d730e0e05341118a128227039c53182ad091e29241c689a509a6296c51c8a13043a29741a4827714c1039e0738a49055a044c0b089cc8227039c52482ad02fa29740cb8a39022629944b78707073e1a8452d419782fa29740738a49055a065c532896f0e0e0784513855b021e0cb439e41e181ce2924156878511b9065e0be957114b905f60738a49055a296c2a286ef03c229642a4817d14721a0c532819727661d3c40283770c7a289c1498333262a499c7a4417d855a296c0be89cd01ce292463b839f021a299411c870712dd07861568a5b02fa27340738a4903c229944b786830e0e28e41cf810d04730c9437786370e7507861568a5b0dde15140be89cd01ce292463b8a39032e1d3c4028647144e29843c688dc832f05f44e68c771472296c37780e71492222c87781970f6e1f9c3d185c1062a0cdc513894d0e7e27941c081e1027d065e0738a4902fa273463b8a390752296c44290ef1f3a17041478a27065a57320bec2ad01ce058452440e782fa039c53282ad069a08e2073c19714721da40be80e7139a0ab441e8a5904fe25ac4fe94ef14c1065e07389cd032e09d4afb8a1281cf09d4509828513ca039c13f8a392bba27f20cbca5d032e29940cd8253139a09d40898a131472577414289e484a70a2c530819b29de05f20cdc27f04d5065e1568239069a05f613a8a1282df1564375412dabba2792073c74d21fa0b8200ac58b1cb90036073812d0f625704096800d000a0592006c0e70f6200340fc812d09de074417b80152482312c1fa80350185005607387b1001a074417b8073032e454c06682ed107a4dea006c19705ee01cc8a980e7002a04b40cd810902de5344277800d02fa20f4066814505da02dc8a28489006a12c4228417d8212066c17b801502fa299211dd0d5155905f618a8a39139a562c3e087ed0e1e0baa006c315000a0034129416f85ee01cc00a812d0336042418a817d02de1c1c4e68a65047628e2129c57306a215ec11dc55d2732467a0bec073032e04b417b915302fa2924030869904730a2c5304197825a181c302865882fb0584156416f82120c5409280f109e615442af85730af6467c3e087ed001a0baa073c2f700e607c49b487d3025a4c5c8c14015825a0bdc039856901ce0c9c58f801481cf15a40398889047203c40924015825a1ec4ae087b1025a065c17b816f00e615a419392bb02fa039c0ab81eb07720a842e3885b09e208ec1ad8253002908ee1dc856904ca43943b8858d0a9202dc176419783f213c442d40e7825a05f40ab814502de0bdc0398569064e4aec0f583b90e8e039c15982532b35039e1dc890f01ce1744b1d875681cf05141dc8569064e1d1c38c84670c8615fc24986db01ce25ea0bec16f025a058c2b482f7075e0ce4986832726fd05be096816f0ad20bdc1d7930d0e8e01cc1e783c928661dd479182530d3a580c911871906ea49040be416f85ee0cf2096c2f702de4a4c1ff819710b61f44096885b00e60bdc8b781290eae0f3cb1d960a832f05bc11d85610fa61ec46a1844f05ee4a4c039836f032e1d142a5858d079e04ac0948903067a03c41c680c326ea443a0cbc16f00e61f4c11d82f7032e36ec0958ec92a0a0bb20cbc16f04761f4c3d88d43089e065c17b83ff0f6234748ee87870ba60bdc1ff870502523b24a5c94ef0b4e09c211dc16f05ee0ffc11d83cf02d508ee3d88d1d004105be3d882f70336042418a829f055e11340b782b726660a7c3d882af089a05bc17b819b02120c5451c8a6502c21b5c05c416f82de1ec4157844d053e0bdc084823b025226640cd87c302c20a541458bc2852b0c5438882eb14921fb43ff90fd29bd05be3d882af089a0a7c53082950f620abc226829f05ee066c0848315056a1a5c1a686d10af215ec10587830e2215bc175837d02dd0ad614a82f7111204a214ac7b1055e113414f82f7052a1cac15a42b78af215ec36b8350856b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c28d8215004614f433f89090ab218243b38899065a2a620f0c23f03c209cc9da802083c303f40f042738a7a00841d280050aea1e242d2827300fa0aec13b4273865a01f428d426f9d06107484541158dea0452126d6631975032e2b085490eb2508434c878d25ce236c06586570ed61b44982866112720da2125c4552a7a13fc1918cfb1b75085e2e982488277166c09d41e188a6076e137826a839f03c498041c382c605c60e1827d04d6070c142818b29de05c20e1c9e304fe09ac0c5828b29de27ba0c5c273050a09d44ee417193c60a24529405180a2036c0b4c2d3214d01467a58f0d09a23cea00ac01502d20d34028818b04960d243c08695078a0d0414a947b18320a7a0b4c47b0496070a028c015069a092c00a816906921e0434a83c504b100560b48341052a05c423d8349002a073ca78953103b602e439580511e6e036c82241cf802a05c41a4847b02d2085c0e7824d03c24ad401d840b095d093627f8bfc842f00540b8961d08f605a406495630e064d1c0f0823709fe101c5fc81a100c100560b8834908f60a541a08169031600547fe81db01721cac028904483c30a541a080b90e56014415641db8ac213fc0ed41cf87964c3c97f84ff080e131c5fc417182c62d7c10b820f049901760708ef680a316b414287aa807b1a0406182f7129d005614a80db01c205a400a803d1e661c0c76b403d81c21114220843b00a20a447688ed31db2558c03293470b72009401e8ebd1d520dcc43091310f920fa407c817080a310ec220844501b61c0c01d92b51e5a3cbc79a805d00a2179435e85b91e52073c8628416802b038c72c80e303160054afc847a82d3024c14a81e107aa02040c58169068230d414f8e5726f6394c21284191cb2396c72a858705be257a19dca4d04f6292a0f0c1e102d311ec0e1820f042e05a20f0c1e1049a0d24107821702c507860f0961d2972058a0f0c2950126078419d866911f2062c2a484d50102395c2658e5489ab1244b3f86cc8997107c20c8e5b2302394a0f0c093031607842658fe70922134e2c581f8899707841a086c50ff2189c2fc894e83c30784a3d85f50c4e0d043fc418b86820a540c544c7aa6a400a262c0db01a63ba2261cf3f1e76107c7a342e585ca09aa157c2af0986038c20e9088898739cc20c8e7e896b131c1eb427393c609cc508434d849a0d34b0e44b3807600fc2f144b18ac212bc8fe9280895f158437f927523c512ae255827f04ea2caa255cb4704de2dfa252ca5304f228421a4cbbf069109361268285051209f45a6424d849a0a0c1458ac8849b131457f405b8c5e016c2f6824d10dd100e8d38402894701ac95a44a18e2a082a1a5c5f30695127e0a68c6a885f46ac3fa842e86f30de441d4493866218a41f280851cb51216b2686b0880325249c08880870735647858dd9226d0c16aa9889c858313fc203900284b354c424c843b196d089e8d4861b0609074e0e983352911068e27f8226812b0e0c1354031a152111c84f81f90c1a00c481086010d7242843188095262e217490d4095a13e36bc6d890a722ea1ccc0f8825905824292018d081213e179403181a32102018c223909f0d56025400185bb090a1f1c85486b90062428477485d319f611e443690a70eaa124a04ad0a92102427c0fc86b9214233ec8538401012a124a200d0a700c6427c2f2903f080247ca0d1c23f034610063ec88170801124e39990a4890b46dc2f9840088fb173493944778ab6043c8758839029e135405e896088df144c3bb445987ca0f7c54d434988b20d244d0445986922bfa227c5590d69105e20b861287d3105c1f44403882e100a200c417080110be20b84a081cf10bc07344318862039a214c42901cd113625180e6889712bc0734427884e039a212c42501cd01ee03d80e68847108c07344218842039a20fc41f01cd107620e80e68837106c07344198832039a215c42b01cd0f9630880e687bf182c0734001883e000202fc33300bd0f6e1d9851684cb0ce413243038ace0c0a04fd37b0949016e02d809e861f1b04187439dace60e72134c2690b610b3e1af82ce87af155403e43d38a7601f21e3c05b013e1f5c435824d0bda1a121dcc3370f490ed61778932875f0df41e08a150ffa151ca5543ad8172123c3e143a183f20a0427f83f2873f01b4a204399841e0e1c1d58374872b2ebc52940818102039a1bbc8930a521bbc2a283451066222c3a842c98592193218bc59d0e3a46a4a2a845916a10bde25e869e83d7140c9fb848309ee115c5b7405985ee0c5a026c04d06ee029c933843300b207ac81f80e30731013693384330bb613ec556804d06ed0a7e14f94b486ef499c2ed84fb0866491a026c04d0bb60ddc1fd42f785ee15b21bbc077009a026401180331896499c219805903d6176c27d847706ee0bdc1ca856c873300cc0268c4b24ce10cc02c81eb0bb613ec03b818b1c0a026401183fb08ee0e541bb8316872b03c486a437783be060c08043718b0e0b7a1b5c28109221b421b4c5f906b70b7c20a43558a9e2df21a9ce2501b6385a1a8cccb2b890d2614283488697018c2424349851209cc5c241e583ca515a193c32f02790c5e47b856c83a3074422780e68053435416f802885f30d4c34f933485ef04cc09a8e2683ff11140ff42f183f618a2175c82714690b8649780e6857f) (q (ReplayFast.packedGroup 6 0x30e061807c8a271dac03e415382a601f2287c68300f907560ea807c8a17231c03e432b865601f2216c42d00f91426456807c835b06b403e45078eb201f2281c94700f90f161e2807c89ff1d0403e44fb91a201f2279c94f00f9138e8ab807c86470c8c03e44e192de01f226bd2e700f913564cc807c83df07bc03e44d39b8201f2266ccb700f9132e668807c894336ec03e448f9b6e01f2242cd4f00f911ee9e5807c88df49dc03e446da40e01f2234c48f00f9114e8cb807c886344dc03e441d8abe01f2202c4ff00f90fae2b0807c87d31e1c03e43d58f0201f21e9c56300f90e3e3be807c87031e3403e437b8f1601f21bcc78500f905860b0807c86e7163403e43698b1201f21a8c58700f90d362c1807c8693152c03e43418a9201f20d2c4bd03490c7e03e931f00761c4c8ae42f780fa1524335895285cb101c22342db8b1601f216bd15d00f90b4e269807c855f18a4002862283c70e1416b41d78b46078c0eb42ad8c3a138a154c4550ace0ada152ce972162108484c42a38b1e247c24c425fa7ba56b4369424b8da2214c14040d781ae038c783401f95262a7454f83810de2007a050c0a1013244da064c4ff080e2cf406480cd02ae092c12f87631b6e1dac0238b72853f152c3c3858c84df36dc24e845522ba23444bd89890446487c24288a484bf12ec63542538292051c01142518f1e09aa121c629000a445a120c2ad188503a613b80e8845f49ec974422587360cbc379825106f20d441f180790c120742108c565000a18a20e9c3bb07a5067e0988eb482f716ec0bd418189fe4b9a0bbc4c10861059610c92a52491047608e800524e5049e0089505024d03ee28e854e810707d4130402188960d02002c083000a0b9482385cf000a0b9404185cb2d1617342e490b100421d8c00181650c3a172c2e485cf05ca001404180210b9a1d8c07d92fd195a2cec108827902ce0a2c5b241658286097a07dd2fd265a453c858968b0481020e010858b010600842e585c9000a0b942e785cd0c3a187c2d987630f0a0bdc07d9069214a40fc6d7816514da05dc13d838b03a62fac18f8bd682cb000c0e0821b19621f3c40687cb10ce40fc85282a5007242846d7816507d61cd437790a70ca21dc431790a282cb191c13d8bed177a0c7c1c581d317b103ee3b180030102428473b81432b4e3ba2010c61d0041020e03e808305ca17242c590a08107187c94485cf05ca000c0b285cb0c3e173407d807d0b921d8c0cf861d000a429415290691b5e1e4401a81810e6a429c2888083291213320c0c6490c8e1bbc0c0419f8b92173403e87630b9e0b94001838f016e050c7744165800a0b9481f4143844a09aa07dc00505ca18740a180fb207d050e30e8021000a17342e485cb01f6050c5188cad0ec602dc49e8a6c828718742e585c90b9a173c17280210542000c3b182a5054629b48378f7b08d2094c77540fb8b160082074c26f20e101ee4a491b080af018c637400583e607f417285cf0b9a17242e5861f0382000c117814300f60594157829f18b21f1c40191b700ae03ec7368e491c4a03a41a68d9d183e130416d823f1c36090c28380052c19015e730901920c2015c95e82d282cb050c03d82e503fa173492181651cc23dac0988fa882d71c840b541658286490c07480fb8c3e0202074c14300f6173c17281fd0b9a08bc00185c90b96070473d8e7f1c4a38bc62c82a9098203a43e687af01f5050e2e782e503fa1734117800303e6172430f8599038239dc0739021214231643e3880311be428c2488f3f033e050c16d85f1214e480c0b240e7a0d239dc20e908080f7039c03d42438b9e0b9400181c103fa1734117861f0b920a7c62c87cf101a16cc12183ea80f7173c1728003038207f42e6822f0c3e172414f8c590f8e46dc284807b0a090a7e1b4906c80f7133c0f981fd05ca173430f807b1cda392403182d280f7133c30f82e503fa17340f9807b05a6162c845429189c24b1a073c2e5062a187c1fe80f70c120204073846d027d090e172861f08be07f42e4836908d20d2405b81c10c3e0b940fe81f30b9e000c10d8cb10f8e200c148838f0b92244c22f836908d20d249c885cb0b9a0abc30e85970b2a1664a82837b06e658141298399053e1aa4518878502c2191c60c824316d10dee45093b886e702047368e491fca0b6c19e4291852239b4724935b1cf90a4620e829111be406a14fc29f055210747124369a10a107473d434d883a3f9472443499c12107477242f78efa4bf2172c2e50c3a187c17b8341889a29b217bc5c90b9a18743b1802085d3109c74b858b1d0d0b9630f844a85a710142f98e49083a406215dc49105010ab66d7842b1b910a7e7b782a921110a4620e8427210d0a161988085027909f67438421211d09de13b8419084239aa13bce75084e419a0e5c1cb146509ce213907484cf16842ca890b003508be00191af0072398210ac18502022cdc7b34213866a19f2105c46f0ee907861bd826a835303e44e3416ba1424214b3a8fb482cb41e485484271d1d04763628628822f020409e407d82d6059403e811700424eec117407d822e082c22986890ae201f428d81170afa1bc408e871105d21fbc315411d800a128208bc165022e084c17294ef0041045e0028575066e078422980cd1a4a06a4b3c807d1916047408b826704c6) (ReplayFast.packedGroup 6 0xf161e28162842b2cec10a45798a8e29c218ec155063a183a0e4c6990aea0efc916419f9d5e067c7054085810a0f9474241c7838e0722096c12d1dd10ba6174871a8aeb0e043684573a3f612ba258c011082a44f42ca8b2503a2582401d84b0882f05fc8b284168a170714285934c81ab034406a80df1c3d113e0f0844e8a3f427485b84211d3112d625a851e8ae30d240c0837b02c515be2b784210856367a2b7cc49083e30f20e4c1c91c7115b623a93f508e2002c003877e8ad710840e345698efe030a2b3c4b3107d157e213855e8acb39ac215907a8ac711541f584e709e5095612a8466863f06a44e8427d80d647f418f84d284e709f41394561a55a0b5a2afc4251d2515767db84251f7d09ce16d82728ab7240c8d1455582ae138a2a9c10123d20e14a6d416982d23eba2a8c44b0eb5136e1c3820f046600cc891863d07564404007448787d61252238c4712c7d09f616d827d0832109484a42738a0609cc8554423ad0e335c05b441b85b603a21aac2fb0e550afe34c964c84170f4c10542a5857e0d5415284211d250afe855908b08463a0a152c41f06a909f62819067083e41ea139c41b211505e60358b7923f905ae13e8179084242840b5827284fb05ac842827d04e70b6c152417982d639ec243827c82d705ac15f82db1d2e05ac15f842705b642c20b5c17902d6136c139848f0a4a011c2789181217113c629284550682499425944db9bb636242e6893884e7136c278906d04e60b6c83f44f189e220fa2a1c8590b8913c626d816b082213c4b3a879b11063e240988fbc89e3220c85c44db82d6399c74885cd07e61734b36848e82d705ac743848785b63a5a0b5c42b090e150c0b5883f02f213c20b5c42b07fa05e426d816b1b72030a0b5c79b07e616540b545438856428227bc4db018513c66dc84b3891e030c02383f90b32165434d4487885641b2239c441012d0ebe020937686bb01ac95680d386ba3c1c0698eac86bb038406d8e9a86b717e4250845519364ae428d4355a12a10ac73a434d9dd23b8420c8ee6867f0aa42924311a17e41e421290a885d300dc36842bf85d2428202dcf1b200e3f3c02d9004852b0d2424342638bea0aba0b4cfab08323eda09ec0790a8610ac3de406f80e20d6a01bc2db006e154c03786c705e901be01b85530b921544363834d05b64c64339837b0042040c15f816902ae058a01bc0370eaa01bc14a831080df155416d84f108222e04035807904c600dc3aa85d10dce15541a6836905b618f401a802125d2023404983810d861bec89c867d24c200fc69987dd004e1b6c107806f0176435427b8109027a1eec43f873f084a036c79c43118aaa0b6c278429580d658a420a4263806e1d542aa836905b600d46d785d12c7e1bec0e886db00d643549568962806f00dc2ca82db0aaa174c0e8806b082a0da431e8035004e4ab413196350ab60384096426383a24ab4262896301c23a8a096cee1084a3bc205dc31504020a5201bc35d0d860fa41c0855505b613c403580bb26ae00da05dc4f1170214b40358d430c0e024c04692ad03e211cc59b81630176166ca77859d00dd02ee33d812d0c6a3ba48a58310806f0b6c1b4855506ba0e041f486c309e22e0431e8035017613c40358093067e4ba49568b810c7a009c0b18b4b04c658d401b855b062211341aa4311889a1472131c6b119aa157c2d340bb85b614b403583e907aa0e0420a8311017612cc13192ad01264ba42ad833f16020c547958b37089a17741d78b90896700dc956855c806f00dca96808d255a12cc0ae809325d20cfc189855f96020cf22aed16906ae44621aec55505b60d74278d63f03a10d76010806b06d20b6c01a855d062213c468b88fd255a00fc2b086790abe58d41ae91691021158618882db09e201ac68b88fd007e4ba41a68369006a0dec0b181452c6a33540af931316760cf481f455f8ce621b4319455d8aaa0b6c389855b8a5a429c399909e8aab17e436382ae8aa70b6c2938b8105a5130e2a984c30aaa0b6c4b1894304a11556261855305b6149c020931f12c5130e2a982db0aaa149c020855b01aa4c7c261455b9dce107c77845558aa60b6c12884c501c200fc0fd94af1d45154e16d80e707ce09422a8c6c7222d153e54a84d68a97039c01d854a8a9b00ec1a084e3262a019490985c906de00f22a5c0e70a934c7c271454189420d3408e930481cf039c2a08e63083239ba260d0631ee21304848454181ce108421390628a7b327ca6e453b88ce164c31d4251846e0942299c3410292444217ac2f5055e14bc64642f5883a0abc12182f48a5b429485d842520ed14a68528e8b084e41da096c1130de604b206ec5291dd6037473f452981c60384708409b816e026c87245278a4e41a4831841f20e5149e29390810836427a293c419084a4232050d629249501f6050807c8193032403e429f853e01f2137c26f00f914963b1807c8a3f44d403e4181830201f2174c2e900f9127e24f807c87070e0c03e40cb819601f20d1c1a300f911de23b807c84b3096403e44b1896201f2257c4af00f90b06160807c860b0c1403e403d807a01f2263c4c700f911ae235807c8447088c03e437186e201f20cbc19700f9146e785807c8a334fb403e4517a00601f21d0c3a100f90eb61d6807c829b053403e4309861201f228ad1e300f9))) (q (ReplayFast.packedGroup 6 0x834236421f843e08ac719842b084e3efc4418faa8457087c115806b255a038475c422b9f5e05a420f8d471f7d087e0f38fab03be111421d8fbf1f5e1af400084651d72036cb048f0e841b012c10641e788823edc0efc0e31c65053eb0a814e829b18b40b0814d0942077c64e82c083bf164c010909e83b3107420284ca83af220c7a882a92641071e1d984ad1d8d06fe36c846e835712341da41a784e6149a0b9c1ab02e6024c1fe81bf0a0a149c0fd84c700ca4ab40d38a950d8209420dfc1ab012e05ca0d5c17307fa0fac37f8065263e01042b0417387fa05cc0d5834107d64c1422a86c109063d4429241ab83560ff420d80708357220c0b941a787fa135c01b84c2832702e40f787c282e70ff428281f882930d2c7f241318e1a16bc1bb8133274504be1cd8944809b04c40eb81c1034e0a8c0a492eb076204bc1c086c7009a0efc8a1404d83ae013419880b7043d05260eb81c1034e04c4151812f07020efc24c413183ae069c2fd81c11e261a642c781bb000e12bc176412f83ae01340d385fb03820a8c36785c9025e37ac26680cd00ee491a097c5c90546126424383bf0a0e0b2cac14115883a0c5a078c3810995035681f82db208d034605c96870f85031e06880d51d4a036470940b184961b4a04cc5d310a5005e04c80b103824ae400b804d018e477c1e781c2818f01ac7fc40b181320d040e0915b094602c400b82db03a102c60e080990bf203c204cc1c109e602c42928f27013102c600b82db09c6070498884f3002e07040fc86c50355005e1a084a1002e05140a48147190e18f49908525008e008c3d384e300ef00a40b1401783821284026807709e602c408a8f270132031c93381bf038e15ac20f80171c7d045625081c10162141403b84e3009a11541f5834126421494023870300523d4493381bf0ade2db41738162816301dc27184a1009a0d040e080b126421494381843f16b102c6250807709e601340e08f27013211045ac409989c60d048ad8703050101de25081c10f4e013422a834100ee02647fc8433022a15a204cc4a103821e9c026834122b6169495a8ade811f0f246774077894201340e09229022a030c2be843916b101360e081c30382026403b80b11ff2181c078804d07d60d041b7808f0d0e0dca047c1c1013201dc0588ff90c0e03c42c78455068210cc04792650b2d02c60e08099068201dc30380f122b604bc292863d190e1154058817324ca350c21d804d05b6311a097d2b503a102c6292866f0b320d048ad812f0032002c058412f8382149431e8c870682456c04c860701e201dc22a92b5011e1dbc061408f83b2023c0f388ba81e30d6c6f681930b921492073c0f101e60c32026c099009a169204cc4e31e2613ca02cc4e9025100a604c8161005202dca8296090166495460c85b1070e06b41078047081a319c9ce80e711d201640e882db11961b5409785d103be331c62e8d09026205f20efc657041e0e1c0ef8398825f195c1d582ef025e077e1799605279d0166014960902c216c460c80b7035a02640598047081a077c07388e90cae083c92a83e10b9224e41e782db04da0bf402c41df87d64c641b3828081cf0c3c15d402982c20fe401480e700ca1d7490986a50b81039e014849107f211e414085f50d8201c416d85bd055d01c622480e680530fe423c8455068205841f584f3185e01c41d580cb0cae08ac919875d03be002c23e85130b9224e486a8029029a0dec16e83cd079e3c9431a8af510ea454402c451386820fe423c84f302c20fac22a8c2f0196195c115875d2466002c0ef81d105b600a429a816108024eac62e402986e2435401481ef0e5d11f63b285f90e8a07bc01481d084570eac038822b22be17021fcc45502c20fac2928513008e171c61781610a26149402385c7242601b4032891307f211f41e782db24f6016223ed27b18b6341c0988ce487f312440b085130a4a011c2e3921300ca030c1fc85870dbe138493683810b7a1b4a1fcc04708fa0b6c28284dd1ea21b4c1fc84e1244911f60fc847d0299161e06181610a26149402385c7242601b403296070682161c25f8181080a0f3c02c45c78cae244c340839901e6030a2e0c3ab02c20e1c05791a50cba574434045bd87d60f841a084cb08aa10fc21c851b2632125431e85c91e4e031436085f5004e1d248d483b50a7207bc27086e30cea0e640d043e182c20fac05b80112a0a30642d8838705fe06b48d2840d119617241f0830f273a19cc1cc88e921be581417992ea8b0f010c2c392548b7359345b540ff899a0964a9e96072c9a3a5407f805886a7101424f419facd603840cf40d781ae0d4a028d3490f861ee4028453f8672040212dc161091a169c0cc8f2304b656c4b0383eb28320d7c1a884052925020e0fe81610105034e5ab81010a7e034a041c18d2a5a0eac34c80828b6302dc2838c188b5b074441f81f88b4b14946ec82d68b47345c009919a8b2f350c271825b09e5164e1218263255d16362fc82ae8b17499c11a41cb83961bc43b6458981da55dc8f4804305ad161eabb80c28b0b0584094418d86c606322c1c0ab14dd113e0c8832f089d15fe25c85048afb12ec282421f846e087c135457b9f720b6c7e343d581c23bea1e9c9550b4e1c9a00ac57b0d2a0f541e98935276a005223ac47507f515ee34a83d52b31) (q (ReplayFast.packedGroup 6 0x1dc06e804c80ef01dc042c381038501de04283eb00361a641b9854f099a072406680770d9e1724313843d248d02161f5829f003602140b1850701b902162cf85950b420fac14f801b0d320584a5c94ef019a19ec05b849929761ac430385f90c06024c0b580b9018e0214040870d05890286a7d867c8037006c0b0818a813f0c6ca5e4051828a0aec0614045827a42a200dc3eb01ae006c1a084550cd24c549908c2f008a1b4c1c08162808b1a4436292b7087e128200dc0d700a203fc34a816307020bfc00d809f034202840ad95d70b620114257415b813e014406b8163070203fc34a81a1046e16c422840a19226124424484390a0a0d44a22409f81ae058c1c086d30cc603fc028809f0502095c1fd82bf05d9027e07f849102c60e040288450803703fc0b1838100a2006c0fc81d10da6124412b82ec8037006c02880d702ca058c1c380ff0d2a068404f80a10b72131a050c4911559027e04f80a10c4e01c429485cf049e163c11a965b114258ec0ad40ff82c6078c06b8051070215d417f80ff0872126401495d681ff0e0436780d7070e15d41f583730a9e13342de8521081659348d280ff04660f0c12f82b10329078e0b280d703c6058c1c086cf0cc6189a037d24305b601ba0f1c57502c5059602885950d22078c0b28269082214142d6426983f20e8428241e38d22165402894bb2a6e59341fd416587d617dc2fc8495093248d4297964d073e4b2c282807081af006c06b961d01bb1a442d083810aea1b3c30a89550606158a06bc01b00a258741c0816508aa09341c182690d16035c1a086610c8a4c5206bc01707d611541a082ef08ce030c8d486e30b12078c0ad880b01ba00a406b4269870212841f592dd260a15d421c830482cb58740288381011702dcaeb404d87d6169c2e484671bd64c6200dc05108f6006c045961d069211ec1f484b5111a065c02684230202592c4058e0101c63ab2045c01b07d60fa423d85a10b2a1a440b1857503de0e241e885f90e020d84347923480370fac23d8269011616842ca859f02ca058c1a483e9003618f43a281ef07120f0c01391ad0e01022e1f4847b06920fac25a8343090a07bc1c483c30c7a194c045426987d211ec1a483eb0d161a441348343090a07bc1c483c30c7a022e2c08027044d014602895310116024c17182dd05b602e4000810f15210b8ea98809300a210ec1f586ff07022e7421a4051aa62022c0288163070200e2028d5310126022c91484c7088e46141f586ff05ba0a7c028850b0491022e914809300ce1ee404584070582101429b42dd880a50a2162ce1d1c960f1c74442bb821614c49fa84b28217002c0039638811b042c04642b9808e1432154caad00ee21f2151c089010e008a0bbc08108960f7c09f81770e7d0a4642d8a1082a70e9c0a9427d8e9212f406141a58682069424e4119aaee537202bc11900ad09de2f9840284e7157c2b2426d89d2000a125c027056d08ae16283d684030b6c00141f78b76105a0bccfff042e08da09ec0390a2e1284b04813c807300e485482b907d6132c450813c8073000c21b843d215241e485f8179038207c40fb902920161af407085e71fd200e477c86bf1e9a117cb044179a15201ac95a813d81c23be2001c06f045e01bc049813d03fa000c0008b05057205e40ef81331ee610647b641dfa07a106481b4179806a01ac8b092ad06de0dc421a413d80de024c0018035034e01ac04692e9255a00fc1888351027a3714582817903e20fc209ec00300de069c03592ad027a10940708ee2827b000c03781a700d64ab41ea4003827a01bc972804101261c4c046931f00d208040fe81df0006010493c808c83bf01bc02087130bae077c1fb400380063fcc7b9901f1e7a426c1259094800708ac20f8f451efa409485a80030497150c6bb422ba1a23d3c815900d1f1a17142f992d2840301bc020808d00d2024c09e895d0401077e2a4806e827b01bc1f380410e261522037c169006a01bc30482a5027a3a0c62d84251cd6077c1a885052c7e2de4364802083bf316c304822b054904f63048035085210ac8388dc503be04f2115c03503bf13dc282406f800202047418e9300de17e40ef822a80df05a428280811d2601bc7418169049639d462d803506e21142125c3fd0457220c13b406f81023a4c0b48c5b1d0600d403782770b9a0832037c16901023a4c1578c5b006a01bc148821e83bf17ec2fc85f7002e394473a851f05c613440a4406f868217e40ef829100de4b7210fc5f90682149422a86c10552139a106c4f30186098c2bf868c83bf16341a086c11ea24c8209ec79b027905a60408e8e80033edc0b480011f56079c7dd416982d200047d581df1f7e10ac20f8e331f5e0ebc7dd41df82d200041068faa82d300047d5816903be173410f8faf08423eec8e38e32843f077c0b480011f56341c68485f91f7620dc10f86c109e1087e0ef85f900023eac0b48d091a0e3eec1488837068215b436741df82d200047d58fbf0856107c71992851f5d05a60008fab03ce1282000c1df043e0d0400083e31a0e109c0b48e330bf209f419f82ae83bf077c10f8001088a1282016c04311e9000600086bd1f7d00062ae8fbf043e117c0008e33005a10ba000c21f0942087c22f8fbf0aba10ec0008fae843f087c7dd420d843e0fac1b98d470b9a) (ReplayFast.packedGroup 6 0x137412a4037868213ac935830b08ae0d3a01ac3eb004a0e04017801101e2058400184e924820a3c0f3402f87d60094008850501e100460128381003600bc05b80fd02c254140088125000500be01281610702006c017803501064c7c15f86d0806b031c012402f804a0e0421a400787d60094b43800708f6044c01b824904d20404242863d004e006c1c083892b620a7c282834908461d140b0802f00b20b7c17681fd01a60d740db844d02663aca017c3eb004a121431e802703de0d243298037005e46a422e829f0a0a12e41c4838104920a5436084cf00365a1c211847b02c2001c0e084fd0932020c03680cf047e0b2c0f98081006a044c02b8e02806f0fac01284850c7a009c00d8381071256c4329829f0a0a197c0f7879308f61d141a486d116f21a3434c82810dee089c1e1810c806b020473680e11c0d00960b1802500a600dc01f80350bde3d443668491054900d616d8369006a323c1698071049e092436386c512be149486a848b016e12e409d403f82c6009401b815705b60da401a801b033e040419582d300e200fc4af81890f2900fe16d80fb05a500de032931f255a010401f8045034e124436682d7006d014e1f58163004a0b6c003805302be0d5c1b183b700b608bc0358097046612aa04bd699012d01ae3e28b5703ba19a42c581e280b7058c01282db1559014e0b1802505b62ab40b1802505b6019c8d892ad008200fc022812d01c2258a022d2ad05b603ea012c00302ae10d40de8450801b113c0aa4007808a001c006824900a60d44012845507d6146c31e824a804b014c16d8025000e03a40298b5700b601aa046c18b000501ae02982db0869016e1a882db008a00940068249049e006c032836f0106058c030848d00b5014e0128007001a006c2a0807103f62d5c26380fb035e020c1df854f03420942022c3eb004a001c006824f003614140b9829f0a8201c411781fd03f62d5c26084c701f60d3405081af0106014a012c00d004a141402281c9094101160128505001a257c124822109620bb2012c00d0492093c1778025008a02dc5ab82ff0e1612e4035816906d208ea035c025008a2d5c0464045801a006c03581fb008a13a407d8ef901c242a2022c00d003601ac0fd8413020a092412782ef01ba0dc402280fb8d8e094206ec01b001a01ac0fe822f0402025e262819480d701ac176408d85b605a2035c00d049200942098105000e093c177848b06e201ac86a84d709720e04363870b0a7624f407d406b86d205a2012c3eb000e0034209836f043d001e1f5800d0492220c8c08f510682001c11c8025082a1154990824d056d01462aa8162804b0fac0068883230208e4124824f05de0094078824d041900960068883068225741248c8f03ae0372006c00d004a014416b85250cd21f12028c00d004a069c006806b011a0b6c1368050811b0fac0068b57004a06bc14f812d06220e0401b808d00a5016e1f582ef2bea1a32029c583032204bc0aa405187d60034012801b0a0a0a7c0d381dd00d6088416b812d23fa16842ca962905d2160c377852c804b0fac04b87130082014a006c035054a0b4c0b4838105b6058c00680510b59003615281690702058c64782db06d20b4c01a841108260034692802506ca30c42488795008e59241f583f3056607aa012c2d324ce080c00d400d87d60a940b4838102c6323c16d836905a6499c01a801b03821aac277815702422084061838308e212241fa83f326f6003419e816b004a16cc27282a100b605fc3e3880302863a8c7788ecf1c1638b477a416982d22aac00142d383a20b6c17042a585a60a9210ac33d0429075e0ad81d683d70d040f542678692099a1ccc1c1092500f601e84e283670ec40d9438788b6145a1c1c20900350dde202852a82170fbc08541a5828e069213bc46902c5018e031827686cf006c22c41e5880a0792015c34900550d6e0ad8d1c8697136c6344345803621ca1a1c3490ec10cfe0ad8fe6863716fc00d431789da168a172c40505c90c3e1a0849c860b317c00d4303870256c2116c22d00350bf6202898285e70d2443242e3a9c2006a162d18700350af6202912e8577006c54d42b1803627ba13ec14704f909a61f484b4835b11ac0d6425f803618a2127c61d0035092630b801a805f00bc00d42398cd2570c00d41b38db206ca11ac545065a03e440290fb027d079e8d880e883c7150429341c98d8a158a0dac239068a4e8a0d7d3b5078903360668000832b3c3478481331e65062e033816129c5059638690a682b7188400d40fb81f614745be413d835e008c1738363014904761c285b481ff18640f340dd89e61414250811d03f1036e271845506820fac59e84130102112c06d92ad187e3104a22882109de1624b3540db89a6138c2ff84550682120c407863d10a60bbc01384b90369035e05c90b701ae036c00081111479036e0ab80db1ea5035e0948001021e2742042c72b010a040c85b80db01c23d4c0148f00810b0214066c111021e2722065c54d05ad0216094872b0af501de00d8249057a3ffc0038caa809b48a43dc401b80360134037d4b90196058a026c01b009a141ca778162809b006c34c80850da201dc00d869905b2013424c843900dd013602683bf0035013600d804d059601dc89f80cd0b62031e1c095d6809b0e0400d86990d9e)))) (q (q (ReplayFast.packedGroup 6 0x56c00d8183006e25dc017809d01361b0c24d403780160e0400880130206009401a9529112e006c0c18a4b0a8e0e2c44c87ed21de0e9411b85e30c7a1d4c3a783470dce228c1688335146d00be00582db000e056c017403580160e04003801514ad00be48880b28023002c009810307020fa400380150022295c52a813114990096005838114220094135801300160b6c1c0800702b6005400d81c10d5600bc39583dd217a0a343f087c9006a0a840c1817b201100d6003801500261cac00582db07022cec19e904c805f0fac00583e90702001c00a801b05c6058c08080c0804b001c0ad80250d32477403780070016086c1c0801514ae0fac005801302061c3416d83e9000e056c00a80b507a601740b240258436002c009810307d20e0400380151712585c5c3813116fd004e009800702b6002c16d95c08027002c1c08163000e006c04483768023002c1f48381012a078452a400b80b2004400980a70016058c0ab8434802700bc012800b0022058c0ac8c8f000e056c00d803500ea004c05b9505055a04ac18286d11e2a08c44a5868c80270fac005800702b600bc01a80250022058c0ac8157191e004c00d8341045a0ad401b852525ba1aec34586611e2a014c429894b07220cd412e4037801600440284035800e095c182402f805e0b5c1f58011005e001c265800b02c6055c21984e2805f004c012800b000e056c00d802f0ab603ac8d187990202012419a8205060e00da017c013000e00bc01a9261060900d60038013005e58a4012801525c219f43e1801b0fba00d2017c0250016001c0ad802f1dbe00fc77d8eff0e663c0201fc007002a0d52017c00702b63bec39c8efe804b002c008816302ae0b040034011800e0c1400884050302101c0174011800e0c140ad857502c2004c005801b0b0a252419b88dd01fa56c474e867d033210041ac830700e618040728501002200da009c00b000e11ec0cb81a3112a02dc21a400d800e00540064011800e056c1bf817c801700fc009800b0032011400383050c7a009c0ad890d0da200941a8801106b61a4402a805700ca01ac03688dd02c501b61f58007002a0f6c8e281c5035501ae003815b0036229cb22957a80cb015c0088007060a00fc0ad86d10d2201543e1801500360c5419c833500d5015e0038305007e056c368869100aa0d6c009800b003218f4013890d0022005400d81010cfa015c9df868d0b36175410c80650a6203cc036957b01ce0f6c816406d811e058c1c891db067901961f58007060a056c368803f02020114a82863d004e00941a880f506da14e4246843480af1644aec405584d2160408084bd1fd500fe01f8055008a001c00d80b700ae02240438065066e01b2032c007008a00fc05b801b00ae021c044806500db04f40b1406580aa011401f80b70036001c02b82a300ca009423983050c7a009c0ad86d12b6223741c4825a80cb006c8e28163066e06340524057808a022c01fc3eb00aa001c182863d004e056c368802506a2004400d80fd02c647141d9848d007e015c45a853923360c3418981f12bad015e0228007060a056c12b960906d5015602c8045000e056c3688011002a006c02a847b055a1f0c03b805700ca01b4035c7a100221f0c000811100d62912036c00702b6006c05d8183167501ae00887c30002044451b8007002a0044395961901ad01960088007002a058402dc7df010901561f58059008a001c182863d004e056c48686d1004a0d440088015003601543e189552cce48542d392612af6174c25f831500ae080c03c808908760a8c22e85150a7202f4173814f15462fcc0424057800e056c02b405580b20114003815b0da20c1432f807700aa015e1ff8f1705010156022800702b61b4402c83050cbe01dc00a80110e56006c0e086ab00aa0d5c28c805701720ef40ae80b700b60cf40ba82a104d21bdc11585df0bfe02c40838eab03ee13d202dc04500aa001c00a805900ae0ef405b815b0036081c48480870279015e003830502b61b4400d83c303321a44134405587d6001c182865f0e8a18f4013802506a2006c02a83cb02c6108c0f7838905da0f4415183b90672028c9de4055808a001c0ad86d100b20c1432f80770e8a18f4013890d004a0d44008801b254a12341b5803f01120dd478c838d071209c2022c3eb00b6015c1fe801101a2006c2ab845f000e0c1431e802702b62434368802506a21aac37f805300ca110407f800109ea0154268804480cb001c0ad801b050201f4151405b8036155c003815b0da209f4346405780ae001c0ad86d10922009421d845080b30d6c0034057800e056c182801b0aae18f4013890d0da200941a88053213a0fac003815b212a006c2ab83050c7a009c368802506a2115434691a90e66426a029c3eb0bfa11541da40458b5242da01fc3eb06da25e201bc00702b6006c7808efb0e6e1ccc76f82131dfd00d600380150f423c02012c3eb000e00941b9815b060a1b44017809900720742017c00702b6111c5fc8ec2804b0fac012829f000e132c0ad801b060a1b442d380fd02c64714a0c849112ee05e40fc402587d6166400384cb02b61b4434c807703a200e42234011800e101c1a9400787d6006c0128381000e00441a080f10aae00bc01a80fd06060cdc1d488dd049a0d641af867d0b3a00dc29187ad0362) (q (ReplayFast.packedGroup 6 0x101c03b8157000e127a01ec081005e0eec05280be805f112c01d80bf00063a0c12f80ad005e4c9c08f812125c658a49568cc1042900be05685fb012a097c0018e8300f626f403392e303f60ecc18592ad0bc500561ef80a5213d002e7ca82db1f05001e20380c70645000602c814b000e000405f825f0162158c00580b90f86040c1d68a83090a000ca95809d0252577450c400b817e02b42fd8095016255c41458279002a114c0058191016e035a00ac29114ad002e22988e9144100060a58163001603443e1810f002a005c18c802f0002161407e89f313d213fc270846113b900be00b80d10296058c1bc8a8f13e629ec00e821d096e151451a8a4708ee20bc26f40158632058c00a8379079e0b6c53884a91b6240fc7d8832d04f2161451a8625144100560b180010b0a252409380fd25fe0d2c017400b8296058c1bd800b021e00042c2801500da049c0d68073005f2254614401586f630dc01e400b829609dc0b18a8318ee54ac51f8a19035a2c6c036801713d5001e02c814b002a054c017857102c6001c0318a7b05ca1014ae08a8f0dde002c5388c89042e12a432390ac8017101420383d90d7a00c2003c163080a101c5fc82e50ae2026484f80071b96372485f8f7f095229c400583cd079e0da417581152af100be0a58153005d018e27f80ae805f058c3048571080a101c26780630952001c538801707b2036c4f985f50052248c00282ef091e030c46c8079097200ba003c4ff06f2001a031c163210242a46d88379079e40fc1548331064a110c065806313e600d40fa91e4802b016422580bf04be02f4058800509e60fcc05a82db015a17ec12f81c1017a133c05a908b204a00541928148817f112c1ef909f05b642aa02cc7d500b2037402481530102038463b806507520cdc58d8053017e0144072c37b07120f42070c2b10126097c00b83e5004239e205fcc7700ca020405f92710e0e038408488af00ba08d402b40e1a6ba1f043db8c7700ca02040a8828502720cb415880f700ae1f740ed40dd80b21f540a584ff06f2138428780af00a6000c05f84eb2c1a3d3202cc7d500b2043cab8804909fe13840298707074632f402e40d7804201c677482db1ddd01b605b834906f612140f784d70ba201b403c843b2bad00f6242863d0ae207bc17b845504ee0d2401e84e309a6214c0138070807b07bc242802905ae0fbc1268455069201c401e40d3879e0a72068c1532ae21f0a057c405080e01dc1bc850f1ffa127a050c0af07de0b5a04bc097014101ce0d6848503de17441c4846902c203f412c804d05e601cc4578700812f0a2c04b407d8646055c03e40cf82ae2d0a04cd2c30096046201ec2f70e8a030c04c87e5081212fc01e9606818f1dc41844007800e0532060c3eb08e902f6003858c81770fac29940b5800e0bd2059c0070aa102c60038262815b001c1574021800e0082053c00704cd029600383eb0421028e00383988143001c252409d800e379204dc00705e1026600382f8812f001c1ca4095800e090a047c0070399022e003875a810b001c1644083800e1dca03ec007030d01e61f5931880ef001c1c34075800e2e92039c00724d901c61f591a880df001c33a406d800e19da035c0070cf101960038a4280bb001c53b4059800e29fa02bc007146101560038a5280a7001c50e4051800e2a2a024c0071519011e00389d6808b001c536403b800e1e4200dc2db003500d601d8572805700ac01a403f865e0a1a01bc3bb0a1100d613d850320d100be233865d07da2fda012c3eb08aa2dcc17384968037006c012947305ae07742a54025800e0094279826303f1009600384d5068216340e882410bde4fd4187810b09de0c5c25c841105561974137401b800e1d1c292848f1ea2011c00d824103f20c3c2b382230976104c15c89b508c5006e24781dd091e14940238548802b001c16d80e903fe077c8234013880a048c207401189d6000a006c3250369002e1f581d9080a0d0422a8b3d07b2101c0648b6d2ad214f2003c011001a002c1c08025000e0054037847e8023009401a8011000e005400982e304ea2882009c00b0026040c008832f006a0094017837d05b6001c00a872b00360f043ff87b70fbe291c853811101c60c9a00dc00b0702323c003801507260c6c1ce400d8016004c0818381016e003401a80110016004c08182db000e005400d832f1dae0cd439587a11ded00960058011005e0df40124035802200bc1be800b0026040c0b7802f002200d401b8397128a001c00a8a7a806b01bc01f8035006d00fe13a8010806f001c00a8a20806b00d40038015146900d61f5802f000e00542bc800b0702058c008801302060fa400d8cd9065203dc3d0827f018209aa017c00b07d2001c00a8a8f005e0044005801302060fa465c8a32805f0044017839b0016004c081855900360cbc0b7870d04fe4ebc1a386e7240a00d419a82931e4209aa01ac00b07d22912017c00b07d2001c00a8a8e804b004c0b781028023002c1f4838114aa00d4017800b070219b40058013020600941c08007002a295ca9488990f461c340088669058a02b400d8c610306058c11c833f0e7618ac18a8a3718a64fcc97683da806b0094005801302060e04003801514ae1784512402f804a002c0098103070200d42f08a2507d6002c00882db000e) (ReplayFast.packedGroup 6 0x128400a8004802f001c2f4800b10d203f4253401588d2121437b87e500b606c46494005801600141044013800e0584001800d03de099493d802d244e00441a09321005a001c16b804b0aa6514c1f6957700660302002c005087e10c4240845700dd0046000800b0c9602140358eb71c1e04d476d400d8a0a0052001c001000e002c009808100060b1c05181610022097c15d83670019004600182c70026436c166800b00221be404740118102002cb1480ad04e63a0a001c013002a001c00b81610022025405685fb0fb62f7c00140118022097200bc00700260204005833904be3a4c1ef83e505610056040800b1d1d004e02c800b8032004c00b800b0112468cabb82fc8027000400b800b080a005400c80070026007400d8385023a02a419c82d509b20d8414b81831a9607b41e8829d050609e490182611541002e0008015002e0064043808904a6001c00981ef003e0094153800b0002001c00a80130032005c043808904a6007c18f8025870a0474054833909b20d8402d83790415007e00380150032004c6c1802502020e1400f805b06f255fa012c0190a7e001a00fc29301de324a00cd229000e004c00b80152abe0064270801f194e016c980840509f210f40698038803f000400a8007002607bcaaf801b054e007416c82db0055006600d82890002001c00a80132abe07bc00d8019009a009c16c8025054e064c01583791016007a015c00121a218344e14025aabe006400a804d0026064c0128006804f004c0c98007002a0074012cca700b60de4066401d8002001c00a89d1002607bc00e40198002001caaf801513a2004c0f78017080a006400ec2a703523e0a00cc017000e018c9148015000e557c0098ca726020e1400b8019008207a414b81e50e51006600a92292602005cab182dc8027004c00e801700322c8436c962705c90076003801700320d241bd81808033001c00981bf07521b6400e83850032324c19985b706f20f4200cc007002600741c281bf07521b6400a87b91292019c1808d8305f600640a382cf0dda527c1bd818c803b516400e4013802a001c270801300b60ea401287b9009a360c0a38299066e0c2c0d887230452039433e4025800e0054270801300b60ea445793530cfa5164242838906f618f42e8846705360c34189833700d206ec45b8027036610d2009c013002e0c8c00a8017039e0af2009c017000e004c012867d2c5222bc3ed811b0f320dbc3918228804b005c00a8570803b19f49a9838906f60a5200bc093000e005c1c4837b2b62023200bc001002a006c00b822f003a0c5405f80ad013658a416a89c6803b000400a801b0896005c0498007138e0ce406a401b800200540234017800208bc00a89d105420cb407c86f30cfa3e0c7b3913f1f160f7c023401582c2001a006c44b1cf1001e000800713960a2c0234007800e09ac141827f00a9001e0158007001a0cbc00a8017022e0424001801b0075005e3da90ef051601746278050802b0034003802b002a00ec0ec80b90516020c01f8048802b003401581450e8e005402e8051128a091c3cb839700ae019487f8052802b0a2c006c00700560034064803d00a90036526802b14aa015400380b9001a00741d980170102112c2828015005d005e5128145002e02844f180250fba0cd407580ed04fa0c3c0e340078056001c01a807d0f2e0a2c0b8809702ce0192003c031005601545268a4b14aa191c377951311161edc40e87a30512278c01b8045030a1f7451b8325048a05dc0038a56808b293452a86ef00aa292c3239513111620cc264833b080a3e0c03a8f80806f015414489e3020222840c78096806300ac05c803101ee00dc02a8a4d149615dc52a4037806a01fc03e403585160142018c0b9005605c401887dd006a00360158a4d14aa28dc3888111001900d6145805d00ca1e5c02840318056072c33e800b00ee0612015c001006e01144e581d314ae293401580b92b1a28dc0368a4b00aa12a40a28745006a01c401880b6806b00044e58145015600c687f809680570004022806d149600dc4e58055095229341c681c30056101420380610062001401a8d4706860fec02580cf2cd500d6203834903021014216819d006a07d406a807113a605b418e4045806e01b40b181d30516012402780450385013e1cd802100e602440274073865e22643db809701c622ca022c06d0516011401b816303a6012403e832f071a035419a80652b1a02e401581d300920cbc06a833500ca1c3c0a2838d080a429c288809704fe0edc135820f0b56060c0c7814126be196c2e18993018a58244dd404f8172101403d403782c601b40398037033602dc0808055030a013c525407380da01e403982db01160174024822500ad022e145807880fb0a2c02e407b880e027c1df806129f201f2039c06d00f20cbc080807b017201cc03b813f01c63df203dc32f020201ec19e904f1ed21014059904680f704040908003080a01dc7c34079820201540c28a4b09523df416d8f7480ef0a2c045406d82c601b402a80970506070c1358671047a16ac19086dd13561c02036c06d05b6058c1c7828b00ba0124112805704fe025c1358671047a26ac2d540738f66439c048828b009100260049577017501b60368055186e0c62036cc3703350166202842d080e0262003c40528fa))) (q (ReplayFast.packedGroup 3 0xe003800305b6002c002caad0052491a001c10100060014161800706660ce493d816100b613841a2928b0002002c0dc89c2800b000c0038161000a49ec9138011001200b4021800f2aee2cfc02f830f00b50026001800d0022001c0b08005001223741c2805b09c211bc9a681bf0dc226b2004d27b244e001c00781d500be016c3a384530012069405080228023001c0b08003000a49ec9138011001e017c02d80cd0759004600188a1000e058493d9227002211a400a81ee800b004c166800702c2000c93d9227002e00b4002801108d20056053805b25c222f2002c013059a49ec00b802d000e05840019227001a) (q (ReplayFast.packedGroup 2 0x36002800b248d0026002800700160f3caeb4005800e00a400482db00090026003802900162ab2002c00b08a100060038161000a0024003800d066e000402382891385003600089d1001a000c00580071c463d8406f80d91d5200a4782400d800206a2004c00500020cb44e340058016001c46e82db0009) (ReplayFast.packedGroup 1 0x30016003416d8001001204da000c00d05b6001400381610002002c2c29241080a020474184fb0041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37983 : (runProg 6 (evenMask 217) (s37983,get4 s37983 0) p37983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h24 h44 h60 h64 h72 h76 h78 h80 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37983 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7545 u64 64) u104 104),(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5095 u14 14) u78 78) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1788 u39 39),Z5778,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6714,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z3866,(R (R Z7769 u44 44) u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 Z1216 24),(R (R Z5181 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z1973 u104 104),(R Z6072 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,(R Z6861 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4248,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1402,Z5373,Z1402,Z1402⟩,⟨(R (R Z2289 u106 106) u124 124),Z6280,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7036 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z908,Z4551,Z908,Z908⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2468 80),(R Z6544 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3298,(R Z7273 u44 44),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3660,(R (R Z7605 u44 44) u104 104),(R u65 Z32 65)⟩,⟨(R u24 Z1108 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1825,Z5958,Z1825,Z1825⟩,⟨Z2673,(R Z6747 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3910,(R (R Z7798 u44 44) u104 104),(R u65 Z233 65)⟩,⟨Z1307,Z5208,Z1307,Z1307⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨(R u103 Z2830 103),(R Z6893 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨(R u12 Z1421 12),Z5417,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z7091,Z3043,Z3043⟩⟩,⟨⟨Z958,(R Z4671 u106 106),Z958,Z958⟩,⟨(R u29 Z1566 29),Z5586,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6582,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,(R Z7345 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R Z7706 u104 104),(R u65 Z65 65)⟩,⟨(R u24 Z1149 24),(R (R Z5133 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1859,(R Z6000 u104 104),Z1859,Z1859⟩,⟨Z2737,Z6803,Z2737,Z2737⟩⟩,⟨⟨Z340,(R (R Z4147 u14 14) u78 78),(R Z7825 u44 44),Z340⟩,⟨Z1346,(R Z5296 u106 106),Z1346,Z1346⟩,⟨Z2156,Z6160,Z2156,Z2156⟩,⟨Z2867,Z6950,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4374,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5445,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),(R Z6420 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7146 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5652,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6622 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3463,Z7390,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7733 u104 104),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),(R (R Z5153 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1930,Z6030,Z1930,Z1930⟩,⟨Z2772,(R Z6840 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4183 u14 14) u78 78),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1370,Z5336,Z1370,Z1370⟩,⟨Z2220,Z6224,Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R Z6994 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4462,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),Z5505,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3208,(R Z7240 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1005,(R (R Z5076 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5700,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3546,(R Z7521 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7550 u44 44),(R u65 Z20 65)⟩,⟨(R Z1041 u88 88),(R (R Z5100 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1797 103),(R Z5801 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R Z6723 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z183,Z3875,(R Z7773 u104 104),Z183⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R Z5186 u14 14) u78 78),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u103 Z2015 103),Z6080,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2815,(R Z6865 u44 44),Z2815,Z2815⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨Z1407,Z5380,Z1407,Z1407⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6292 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3000 60),(R Z7046 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z923,Z4576,Z923,Z923⟩,⟨(R u93 Z1530 93),Z5541,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2477 80),Z6552,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3305,Z7278,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z7617 u44 44) u64 64),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z5118 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨(R Z2679 u124 124),(R Z6763 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4126 u14 14) u78 78),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u8 Z251 8)⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R u8 Z2046 8),Z6130,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2835,Z6906,Z2835,Z2835⟩⟩,⟨⟨(R Z561 u76 76),Z4331,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),Z6388,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),Z7096,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z967,Z4688,Z967,Z967⟩,⟨(R u93 Z1580 93),(R Z5601 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6596,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3341,(R Z7354 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R Z7712 u44 44),(R u65 Z69 65)⟩,⟨Z1160,(R (R Z5138 u14 14) u78 78),Z1160,Z1160⟩,⟨(R Z1866 u104 104),Z6008,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,(R Z6810 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4156 u14 14) u78 78),(R (R Z7832 u44 44) u64 64),(R u103 Z344 103)⟩,⟨Z1350,Z5316,Z1350,Z1350⟩,⟨(R Z2160 u44 44),Z6180,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2887 u104 104),Z6955,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4388,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),Z5458,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7154 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z993,(R (R Z5061 u14 14) u78 78),Z993,Z993⟩,⟨(R u80 Z1644 80),Z5663,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),(R Z6630 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,Z7490,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R (R Z7741 u44 44) u104 104),(R u65 Z117 65)⟩,⟨Z1200,(R (R Z5159 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1943,Z6040,Z1943,Z1943⟩,⟨Z2776,Z6845,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4188 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5342,Z1383,Z1383⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨(R u60 Z2947 60),(R (R Z7009 u44 44) u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4477,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6516,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),(R Z7247 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1009,(R (R (R Z5081 u14 14) u78 78) u106 106),Z1009,Z1009⟩,⟨Z1736,Z5716,Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,Z7525,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7578,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),Z5816,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2648 60),Z6728,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z191 u76 76),Z3879,(R Z7779 u44 44),(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z5194,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2022 103),Z6088,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2819 103),Z6869,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4277,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1411,Z5388,Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6360,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3009 60),Z7082,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z930,(R Z4596 u106 106),Z930,Z930⟩,⟨(R Z1552 u78 78),Z5557,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2491 49),Z6564,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3312 u124 124),(R Z7286 u64 64),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7690 u44 44),(R u1 Z41 1)⟩,⟨Z1141,(R (R Z5123 u14 14) u78 78),Z1141,Z1141⟩,⟨(R Z1844 u44 44),Z5980,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2708 113),(R Z6772 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4134 u14 14) u78 78),(R (R Z7811 u64 64) u104 104),(R (R Z294 u72 72) u78 78)⟩,⟨Z1335,(R Z5240 u106 106),Z1335,Z1335⟩,⟨(R u8 Z2050 8),(R Z6138 u104 104),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u24 Z2844 24),(R Z6916 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u12 Z567 12),Z4350,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5429,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2323 109),(R Z6400 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z7120 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z971,Z4706,Z971,Z971⟩,⟨(R u93 Z1590 93),Z5612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3427,(R (R Z7370 u44 44) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7721,Z88⟩,⟨Z1186,(R (R Z5143 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1871,Z6016,Z1871,Z1871⟩,⟨Z2759,(R Z6817 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4167 u14 14) u78 78),(R Z7841 u64 64),(R u8 Z354 8)⟩,⟨Z1355,Z5323,Z1355,Z1355⟩,⟨Z2209,Z6194,Z2209,Z2209⟩,⟨(R (R Z2891 u88 88) u104 104),Z6982,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z747 u16 16),Z4406,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1476 29),Z5464,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,Z6436,Z2382,Z2382⟩,⟨(R Z3181 u64 64),Z7165,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z997,(R (R (R Z5066 u14 14) u78 78) u106 106),Z997,Z997⟩,⟨(R Z1654 u88 88),Z5674,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z6644 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R (R Z7747 u64 64) u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),(R (R Z5164 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1956,Z6052,Z1956,Z1956⟩,⟨Z2780,Z6850,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,Z5352,Z1390,Z1390⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨(R u60 Z2959 60),(R Z7016 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5525 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),Z6528,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,(R Z7258 u44 44),Z3242,Z3242⟩⟩,⟨⟨Z1023,(R (R Z5086 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1754,Z5742,Z1754,Z1754⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7589 u104 104),(R u65 Z28 65)⟩,⟨Z1091,(R (R Z5109 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1819,Z5865,Z1819,Z1819⟩,⟨Z2664,Z6737,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7790 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6096,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6883 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z551,Z4308,Z551,Z551⟩,⟨(R u12 Z1416 12),Z5404,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2310 45),Z6368,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3037,(R Z7087 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z934,Z4620,Z934,Z934⟩,⟨(R u29 Z1556 29),Z5573,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6572 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,(R Z7312 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7698 u44 44),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),(R (R Z5128 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,Z5992,Z1852,Z1852⟩,⟨(R u113 Z2720 113),Z6797,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4139 u14 14) u78 78),(R Z7818 u44 44),(R Z298 u78 78)⟩,⟨Z1342,(R Z5278 u106 106),Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6148,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2853 24),(R Z6931 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4364,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1450,(R Z5436 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3067 60),(R Z7130 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z984,Z4718,Z984,Z984⟩,⟨(R u93 Z1594 93),Z5623,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R Z6612 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3437,(R Z7381 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7728,(R u1 Z92 1)⟩,⟨Z1192,(R (R Z5148 u14 14) u78 78),Z1192,Z1192⟩,⟨(R u109 Z1906 109),Z6024,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6832 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4174 u14 14) u78 78),Z7846,(R u8 Z360 8)⟩,⟨Z1359,Z5330,Z1359,Z1359⟩,⟨(R Z2214 u44 44),(R Z6208 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2921 113),Z6986,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4422,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1485 93),Z5477,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6494,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,(R Z7187 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5071 u14 14) u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5691 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6654,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R Z7514 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3859,(R (R Z7753 u44 44) u64 64),Z141⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1969,Z6064,Z1969,Z1969⟩,⟨Z2784,(R Z6857 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z475 12),Z4234,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1395,Z5363,Z1395,Z1395⟩,⟨Z2239,(R Z6268 u44 44),Z2239,Z2239⟩,⟨Z2990,(R (R Z7021 u44 44) u64 64),Z2990,Z2990⟩⟩,⟨⟨Z883,(R Z4527 u106 106),Z883,Z883⟩,⟨(R u29 Z1501 29),Z5531,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6536,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3263,(R Z7267 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z1030,(R (R Z5090 u14 14) u78 78),Z1030,Z1030⟩,⟨(R Z1762 u106 106),Z5760,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6706 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3613,(R Z7541 u104 104),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3619,(R Z7546 u44 44),(R u1 Z10 1)⟩,⟨(R Z1038 u88 88),(R (R Z5096 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6718,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3868,(R Z7770 u104 104),(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5182 u14 14) u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R Z1974 u104 104),(R Z6074 u44 44),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2805,(R (R Z6862 u64 64) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4254,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1403,(R Z5375 u106 106),Z1403,Z1403⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6284,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z2997 u106 106),Z7039,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z920,Z4554,Z920,Z920⟩,⟨(R u29 Z1509 29),Z5537,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),Z6546,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3299,(R Z7275 u44 44),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R Z7606 u104 104),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),(R (R Z5115 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1828,Z5962,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z6753,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4122 u14 14) u78 78),(R (R Z7799 u44 44) u104 104),(R u65 Z239 65)⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨(R u8 Z2043 8),Z6118,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2831,(R Z6894 u44 44),Z2831,Z2831⟩⟩,⟨⟨Z558,Z4319,Z558,Z558⟩,⟨(R u60 Z1422 60),Z5418,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,Z7092,Z3044,Z3044⟩⟩,⟨⟨Z959,Z4679,Z959,Z959⟩,⟨(R u29 Z1567 29),Z5587,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6584,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R Z7346 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7709 u104 104),(R u65 Z66 65)⟩,⟨(R u24 Z1154 24),(R (R Z5134 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1860,(R Z6002 u44 44),Z1860,Z1860⟩,⟨Z2742,(R Z6805 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4151 u14 14) u78 78),(R (R Z7826 u44 44) u64 64),(R u103 Z341 103)⟩,⟨Z1347,Z5303,Z1347,Z1347⟩,⟨(R Z2157 u44 44),Z6164,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2868,(R Z6951 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4378,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5449,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),(R Z6422 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7150 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5057 u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u80 Z1638 80),Z5653,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),(R Z6624 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R Z7391 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R Z7734 u44 44),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R (R Z5155 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1936,Z6034,Z1936,Z1936⟩,⟨Z2773,(R Z6841 u44 44),Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4184 u14 14) u78 78),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1380,Z5338,Z1380,Z1380⟩,⟨Z2221,Z6228,Z2221,Z2221⟩,⟨(R u113 Z2939 113),(R Z7000 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4466,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1490 93),Z5508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2411 109),(R Z6508 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3209,(R Z7241 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u24 Z1006 24),(R (R Z5077 u14 14) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1712,Z5704,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3547,Z7522,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7551 u44 44) u64 64),(R u65 Z21 65)⟩,⟨Z1042,(R (R Z5101 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u103 Z1798 103),Z5809,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2645 60),(R Z6724 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3876,(R (R Z7775 u64 64) u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5188 u14 14) u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u103 Z2016 103),Z6082,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2816 103),(R Z6866 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z515 12),Z4273,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1408,Z5381,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3004 60),Z7054,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z924,Z4586,Z924,Z924⟩,⟨(R u93 Z1531 93),Z5542,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z6554,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3306,Z7280,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7622 u64 64),(R u1 Z38 1)⟩,⟨Z1131,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1131,Z1131⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨(R Z2680 u124 124),Z6766,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4130 u14 14) u78 78),(R (R Z7807 u64 64) u104 104),(R u8 Z263 8)⟩,⟨Z1329,Z5223,Z1329,Z1329⟩,⟨Z2047,Z6132,Z2047,Z2047⟩,⟨Z2840,Z6907,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),Z4334,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5424 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2320 109),Z6392,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u124 124),(R Z7100 u44 44),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z968,Z4694,Z968,Z968⟩,⟨(R u93 Z1581 93),Z5606,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6599 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3368,(R Z7361 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R Z7715 u44 44),(R u65 Z70 65)⟩,⟨Z1161,(R (R Z5139 u14 14) u78 78),Z1161,Z1161⟩,⟨(R Z1867 u104 104),Z6010,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,(R Z6811 u44 44),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4162 u14 14) u78 78) u106 106),Z7835,(R u103 Z345 103)⟩,⟨Z1352,Z5317,Z1352,Z1352⟩,⟨Z2161,Z6182,Z2161,Z2161⟩,⟨(R Z2888 u88 88),Z6957,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,Z4399,Z724,Z724⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7156 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z994 24),(R (R Z5062 u14 14) u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1645,Z5666,Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R Z6632 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,Z7492,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R Z7742 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1202 24),(R (R Z5160 u14 14) u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1945,Z6046,Z1945,Z1945⟩,⟨Z2777,(R Z6847 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,Z5343,Z1384,Z1384⟩,⟨Z2225,Z6242,Z2225,Z2225⟩,⟨(R u60 Z2949 60),(R Z7013 u104 104),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4492,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1494 93),Z5521,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6520,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),(R Z7249 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1017,(R (R Z5082 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1737,(R Z5734 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6682,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3574,(R Z7530 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R Z7580 u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),(R Z5848 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2651,Z6729,Z2651,Z2651⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3880,(R (R Z7781 u44 44) u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),Z5195,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2023 103),Z6090,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2820,(R Z6873 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z531,Z4280,Z531,Z531⟩,⟨Z1412,Z5389,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6362,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z7084,Z3012,Z3012⟩⟩,⟨⟨Z931,Z4599,Z931,Z931⟩,⟨Z1553,Z5558,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6568 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3313 u124 124),(R Z7289 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7691,(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R (R Z5125 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1846,Z5986,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z6778 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4135 u14 14) u78 78),(R (R Z7814 u64 64) u104 104),(R (R Z295 u72 72) u78 78)⟩,⟨Z1336,Z5245,Z1336,Z1336⟩,⟨(R Z2051 u39 39),(R Z6140 u104 104),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2846,(R Z6924 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z568 12),Z4354,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1440,Z5430,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3054 60),(R Z7121 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z979,Z4708,Z979,Z979⟩,⟨(R u93 Z1591 93),Z5613,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,(R Z6606 u104 104),Z2522,Z2522⟩,⟨Z3432,(R Z7371 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R Z7722 u64 64),(R u1 Z89 1)⟩,⟨Z1187,(R (R Z5144 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u45 Z1879 45),Z6018,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,Z6829,Z2762,Z2762⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4170 u14 14) u78 78),(R Z7842 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1356,Z5327,Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z6196,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6983,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z748 u16 16),Z4407,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1477 29),Z5469,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6440,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),(R Z7172 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z998,(R (R Z5067 u14 14) u78 78),Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5676,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6648 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,Z7498,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7748 u44 44),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨Z2781,Z6853,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),Z4208,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1391,Z5354,Z1391,Z1391⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨(R u60 Z2962 60),(R Z7017 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4499,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),Z5526,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z6531 u64 64),Z2435,Z2435⟩,⟨Z3258,(R Z7264 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1024,(R (R Z5087 u14 14) u78 78),Z1024,Z1024⟩,⟨(R Z1759 u106 106),Z5752,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,(R Z7538 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,(R Z7597 u104 104),(R u65 Z29 65)⟩,⟨Z1095,(R (R Z5110 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1821,Z5953,Z1821,Z1821⟩,⟨Z2666,(R Z6740 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R Z7795 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5204,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6098 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2827 103),Z6884,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z554,Z4310,Z554,Z554⟩,⟨(R u60 Z1417 60),Z5408,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2312 45),(R Z6370 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,(R Z7088 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z936,(R Z4659 u106 106),Z936,Z936⟩,⟨(R u29 Z1557 29),Z5577,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R Z6576 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3320,Z7318,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,Z7699,(R u65 Z62 65)⟩,⟨Z1146,(R (R Z5129 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨Z2731,(R Z6798 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4142 u14 14) u78 78),(R Z7820 u44 44),(R (R Z299 u72 72) u78 78)⟩,⟨Z1343,Z5281,Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6150,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2856 24),Z6946,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4366,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1460 u76 76),Z5439,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z6414,Z2329,Z2329⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7138 u44 44),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z985,Z4719,Z985,Z985⟩,⟨(R u93 Z1595 93),Z5624,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),(R Z6614 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,(R (R Z7382 u44 44) u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R Z7729 u64 64),(R u1 Z100 1)⟩,⟨Z1193,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,Z6833,Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4175 u14 14) u78 78),(R Z7848 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1360,Z5331,Z1360,Z1360⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6987,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4442 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1486 93),Z5480,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,(R Z7207 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z1002 24),(R (R Z5073 u14 14) u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5694,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6656,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3860,(R Z7758 u64 64),(R u12 Z150 12)⟩,⟨(R u24 Z1212 24),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1970,Z6066,Z1970,Z1970⟩,⟨Z2785,(R Z6858 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z484 u14 14),Z4236,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1396,Z5367,Z1396,Z1396⟩,⟨Z2240,Z6270,Z2240,Z2240⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7026 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z905,Z4531,Z905,Z905⟩,⟨(R u29 Z1502 29),Z5532,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6538 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3292,(R Z7269 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z1031,(R (R Z5091 u14 14) u78 78),Z1031,Z1031⟩,⟨(R Z1763 u106 106),(R Z5770 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6708 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3614,(R Z7542 u104 104),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7547 u44 44),(R u1 Z18 1)⟩,⟨Z1039,(R (R Z5097 u14 14) u78 78),Z1039,Z1039⟩,⟨(R Z1791 u39 39),(R Z5798 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z6720,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3873,(R Z7771 u104 104),(R u12 Z161 12)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5183 u14 14) u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1975,(R Z6076 u44 44),Z1975,Z1975⟩,⟨Z2809,(R Z6863 u44 44),Z2809,Z2809⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4258,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1404,Z5376,Z1404,Z1404⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6288,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7042,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z921,Z4556,Z921,Z921⟩,⟨(R u93 Z1527 93),Z5538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6548,Z2473,Z2473⟩,⟨Z3300,(R Z7276 u44 44),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3674,(R (R Z7611 u64 64) u104 104),Z35⟩,⟨Z1114,(R (R Z5116 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨(R Z2676 u124 124),(R Z6756 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z244,(R (R Z4123 u14 14) u78 78),(R (R Z7800 u44 44) u104 104),Z244⟩,⟨Z1322,Z5213,Z1322,Z1322⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨(R u103 Z2832 103),Z6899,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z559 u76 76),Z4322,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5419,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2317 109),Z6382,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,Z7093,Z3045,Z3045⟩⟩,⟨⟨Z960,Z4680,Z960,Z960⟩,⟨(R u29 Z1568 29),Z5588,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,Z7347,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7710 u104 104),(R u65 Z67 65)⟩,⟨(R u24 Z1155 24),(R (R Z5136 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1864,(R Z6004 u44 44),Z1864,Z1864⟩,⟨Z2743,Z6807,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4152 u14 14) u78 78),(R Z7830 u44 44),(R u103 Z342 103)⟩,⟨Z1348,Z5308,Z1348,Z1348⟩,⟨(R Z2158 u44 44),(R Z6168 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2871,(R Z6952 u44 44),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4379,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R Z6424 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7151 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z991,(R (R Z5058 u14 14) u78 78),Z991,Z991⟩,⟨Z1639,Z5657,Z1639,Z1639⟩,⟨(R u49 Z2531 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,(R Z7394 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,Z7735,(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R (R Z5156 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨Z2774,Z6842,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4186 u14 14) u78 78),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1381,Z5339,Z1381,Z1381⟩,⟨Z2222,(R Z6230 u64 64),Z2222,Z2222⟩,⟨Z2942,(R Z7001 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4471,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1491 93),Z5510,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6510,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5078 u14 14) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u49 Z2578 49),Z6674,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3564,(R Z7523 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z7556 u64 64),(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),(R (R Z5102 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1799,Z5812,Z1799,Z1799⟩,⟨(R u60 Z2646 60),Z6725,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3877,(R Z7776 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1223 24),(R (R Z5189 u14 14) u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2019 103),Z6084,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2817,(R Z6867 u44 44),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z518 12),Z4274,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1409,(R Z5383 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z6352,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3005 60),(R Z7061 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z926,Z4588,Z926,Z926⟩,⟨(R u93 Z1533 93),Z5547,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z6556,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3310,(R Z7282 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7625,(R u1 Z39 1)⟩,⟨Z1139,(R (R Z5121 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1840 u44 44),Z5976,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2681,Z6770,Z2681,Z2681⟩⟩,⟨⟨Z283,(R (R Z4131 u14 14) u78 78),(R Z7809 u104 104),Z283⟩,⟨Z1330,Z5224,Z1330,Z1330⟩,⟨(R u8 Z2048 8),Z6134,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2841,(R Z6909 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),Z4336,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5425,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2321 109),Z6396,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3049 u124 124),Z7118,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z969,Z4696,Z969,Z969⟩,⟨(R u93 Z1582 93),Z5608,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R Z6600 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,(R Z7362 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7716 u44 44),(R u65 Z71 65)⟩,⟨Z1167,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1167,Z1167⟩,⟨(R Z1869 u104 104),Z6012,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2754,Z6812,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4163 u14 14) u78 78) u106 106),(R Z7836 u64 64),(R u103 Z346 103)⟩,⟨Z1353,Z5318,Z1353,Z1353⟩,⟨(R Z2162 u44 44),Z6184,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6958 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z745 u16 16),Z4402,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),Z5460,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6432,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R (R Z7157 u44 44) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z5063 u14 14) u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u80 Z1648 80),Z5667,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2551 113),(R Z6636 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,(R Z7493 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R Z7743 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),(R (R Z5161 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1946,Z6048,Z1946,Z1946⟩,⟨Z2778,(R Z6848 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R Z5345 u106 106),Z1385,Z1385⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨Z2952,(R Z7014 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z5522,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6524,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),(R Z7256 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1018,(R (R Z5083 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1750,(R Z5736 u106 106),Z1750,Z1750⟩,⟨(R u49 Z2588 49),Z6684,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3575,(R Z7531 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7582,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R (R Z5106 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,(R Z5849 u106 106),Z1815,Z1815⟩,⟨Z2660,(R Z6730 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3881,(R Z7786 u64 64),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),Z5197,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6092,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6876,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z538,(R Z4288 u106 106),Z538,Z538⟩,⟨Z1413,(R Z5399 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6364,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3015,Z7085,Z3015,Z3015⟩⟩,⟨⟨Z932,Z4608,Z932,Z932⟩,⟨(R u29 Z1554 29),(R Z5571 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z6569 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3315 u124 124),(R Z7291 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,Z7693,(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),(R (R Z5126 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,Z5988,Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z6793,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4136 u14 14) u78 78),(R (R Z7816 u64 64) u104 104),(R Z296 u72 72)⟩,⟨Z1337,Z5249,Z1337,Z1337⟩,⟨Z2083,(R Z6144 u44 44),Z2083,Z2083⟩,⟨(R u24 Z2847 24),(R Z6925 u44 44),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z573 12),Z4356,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1441,Z5433,Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3056 60),Z7122,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z980,Z4715,Z980,Z980⟩,⟨(R u93 Z1592 93),Z5615,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z6608 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3433,(R Z7372 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,Z7725,(R u1 Z90 1)⟩,⟨Z1190,(R (R Z5146 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6020,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6830,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4171 u14 14) u78 78),Z7844,(R u8 Z357 8)⟩,⟨Z1357,Z5328,Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z6202 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2893,(R Z6984 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z750,Z4408,Z750,Z750⟩,⟨(R u29 Z1483 29),Z5471,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z6444,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,(R Z7180 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z999,(R (R Z5068 u14 14) u78 78),Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5678,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6651 u44 44) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z7749 u44 44),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1967,Z6060,Z1967,Z1967⟩,⟨Z2782,(R Z6855 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z455,Z4220,Z455,Z455⟩,⟨Z1393,Z5358,Z1393,Z1393⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨Z2965,(R Z7018 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4512,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),Z5527,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6532 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3260,(R (R Z7265 u44 44) u104 104),Z3260,Z3260⟩⟩,⟨⟨Z1025,(R (R Z5088 u14 14) u78 78),Z1025,Z1025⟩,⟨(R Z1760 u106 106),Z5757,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6700 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3593,(R (R Z7539 u44 44) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,Z7599,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),(R (R Z5111 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨Z2667,(R Z6741 u44 44),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R Z7796 u64 64),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5206,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6100 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2828,Z6887,Z2828,Z2828⟩⟩,⟨⟨Z555,Z4314,Z555,Z555⟩,⟨(R u12 Z1419 12),Z5411,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2313 109),(R Z6372 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z7089,Z3041,Z3041⟩⟩,⟨⟨Z941,(R Z4666 u106 106),Z941,Z941⟩,⟨(R u29 Z1564 29),Z5580,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,Z7323,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R Z7704 u64 64),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5131 u14 14) u78 78) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,Z5996,Z1854,Z1854⟩,⟨Z2734,(R Z6799 u44 44),Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R Z4143 u14 14) u78 78),(R Z7821 u44 44),Z300⟩,⟨Z1344,Z5283,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6154,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u24 Z2859 24),Z6948,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4368,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5441,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),Z6416,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7144 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z986,Z4720,Z986,Z986⟩,⟨Z1604,(R Z5636 u106 106),Z1604,Z1604⟩,⟨(R u49 Z2527 49),(R Z6616 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3460,Z7383,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7731 u64 64),(R u1 Z101 1)⟩,⟨Z1194,(R (R Z5151 u14 14) u78 78),Z1194,Z1194⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6028 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2770,(R Z6838 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4176 u14 14) u78 78),(R Z7852 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1368,(R Z5333 u106 106),Z1368,Z1368⟩,⟨Z2218,Z6212,Z2218,Z2218⟩,⟨(R u113 Z2928 113),Z6990,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4450,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1487 93),Z5495,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6500,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3206,Z7238,Z3206,Z3206⟩⟩,⟨⟨Z1003,(R (R Z5074 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5697,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2574,Z6660,Z2574,Z2574⟩,⟨Z3536,Z7517,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3861,Z7761,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5178 u14 14) u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z1971 u104 104),Z6068,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2786,(R Z6859 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4239,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1400,Z5368,Z1400,Z1400⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R Z2994 u124 124),Z7029,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z906,Z4538,Z906,Z906⟩,⟨(R u29 Z1504 29),Z5533,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6540 u104 104),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3293,(R (R Z7271 u64 64) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z1035,(R (R Z5092 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6712 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3615,(R Z7543 u104 104),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7548 u44 44),(R u65 Z19 65)⟩,⟨(R Z1040 u88 88),(R (R Z5098 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1796 103),(R Z5800 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),Z6722,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3874,(R Z7772 u104 104),Z177⟩,⟨(R u24 Z1219 24),(R (R Z5185 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z1976 u104 104),Z6078,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2810 u39 39),(R Z6864 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4266,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1406,Z5378,Z1406,Z1406⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6290 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2999,(R Z7045 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z922,Z4568,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5540,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),Z6550,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3304,(R (R Z7277 u44 44) u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z7614 u44 44),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5117 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R Z6757 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z247,(R (R Z4124 u14 14) u78 78),(R (R Z7801 u44 44) u104 104),Z247⟩,⟨Z1323,Z5218,Z1323,Z1323⟩,⟨(R u8 Z2045 8),Z6128,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2833 103),(R Z6900 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4326,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1425 12),Z5420,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2318 109),Z6384,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u124 124),(R Z7094 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z962,Z4687,Z962,Z962⟩,⟨(R u29 Z1569 29),Z5598,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6592,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z7352 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R (R Z7711 u64 64) u104 104),(R u65 Z68 65)⟩,⟨(R u24 Z1158 24),(R (R Z5137 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1865 u104 104),Z6006,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,Z6809,Z2748,Z2748⟩⟩,⟨⟨Z343,(R (R Z4155 u14 14) u78 78),(R (R Z7831 u44 44) u64 64),Z343⟩,⟨Z1349,Z5313,Z1349,Z1349⟩,⟨(R Z2159 u44 44),Z6172,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2877,Z6953,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4384,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5457 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6426,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7152 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z992,(R (R Z5060 u14 14) u78 78),Z992,Z992⟩,⟨(R u80 Z1642 80),Z5662,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R Z7397 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R Z7740 u64 64),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z5158 u14 14) u78 78) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1940,Z6038,Z1940,Z1940⟩,⟨Z2775,Z6843,Z2775,Z2775⟩⟩,⟨⟨Z406,(R (R Z4187 u14 14) u78 78),Z406,Z406⟩,⟨Z1382,Z5340,Z1382,Z1382⟩,⟨Z2223,(R Z6232 u64 64),Z2223,Z2223⟩,⟨Z2946,(R Z7002 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4476,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1492 93),Z5511,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6512,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3232 u64 64),Z7245,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),(R (R Z5079 u14 14) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1735,Z5713,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,(R Z7524 u44 44),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7559,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5813,Z1800,Z1800⟩,⟨Z2647,Z6726,Z2647,Z2647⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z7777 u44 44),(R Z190 u72 72)⟩,⟨Z1254,(R (R Z5192 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u103 Z2021 103),Z6086,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2818,(R (R Z6868 u44 44) u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z519 12),Z4276,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1410,Z5386,Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6358,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3006 60),(R Z7067 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z927,(R Z4595 u106 106),Z927,Z927⟩,⟨(R u93 Z1535 93),Z5555,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3311 u124 124),Z7285,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7689 u104 104),(R u1 Z40 1)⟩,⟨Z1140,(R (R Z5122 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1843 u44 44),Z5978,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2682 49),(R Z6771 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,(R (R Z4132 u14 14) u78 78),(R Z7810 u104 104),Z292⟩,⟨Z1333,Z5226,Z1333,Z1333⟩,⟨(R u8 Z2049 8),Z6136,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2843,(R Z6910 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z564,(R Z4342 u106 106),Z564,Z564⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5427,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2322 109),(R Z6398 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u124 124),Z7119,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z970,Z4704,Z970,Z970⟩,⟨(R u93 Z1583 93),(R Z5610 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,(R Z7369 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3760,(R (R Z7717 u44 44) u64 64),Z87⟩,⟨Z1174,(R (R Z5142 u14 14) u78 78),Z1174,Z1174⟩,⟨(R Z1870 u104 104),Z6014,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2757,Z6815,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4166 u14 14) u78 78),(R Z7839 u64 64),(R Z347 u72 72)⟩,⟨Z1354,Z5322,Z1354,Z1354⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6964 u44 44),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z746 u16 16),Z4404,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1475 29),Z5463,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6434,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3179 u64 64),(R Z7162 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5064 u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u80 Z1651 80),Z5671,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2552 113),(R Z6640 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,(R Z7494 u44 44),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R Z7745 u104 104),(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5163 u14 14) u78 78),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1948,Z6050,Z1948,Z1948⟩,⟨Z2779,(R Z6849 u44 44),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4196,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5350,Z1388,Z1388⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨(R u60 Z2958 60),(R (R Z7015 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5523,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6525,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3237,(R Z7257 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z1019,(R (R Z5084 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1751,Z5739,Z1751,Z1751⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3579,(R Z7532 u44 44),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,Z7586,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5853,Z1818,Z1818⟩,⟨Z2661,Z6731,Z2661,Z2661⟩⟩,⟨⟨Z218,Z3882,Z7789,Z218⟩,⟨(R u93 Z1287 93),Z5198,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6094,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2822,(R Z6877 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z550,Z4300,Z550,Z550⟩,⟨Z1414,(R Z5401 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6366,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z7086,Z3018,Z3018⟩⟩,⟨⟨Z933,Z4615,Z933,Z933⟩,⟨(R u29 Z1555 29),Z5572,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6570 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R Z7292 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7696 u64 64),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),(R (R Z5127 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,Z5990,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6795,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4138 u14 14) u78 78),(R (R Z7817 u64 64) u104 104),(R (R Z297 u72 72) u78 78)⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,Z6927,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z579 12),Z4362,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1444,Z5434,Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3061 60),Z7126,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z983,Z4716,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5621,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R Z6610 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7376 u64 64) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R Z7726 u64 64),(R u1 Z91 1)⟩,⟨Z1191,(R (R Z5147 u14 14) u78 78),Z1191,Z1191⟩,⟨(R u109 Z1905 109),Z6022,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z6831 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4172 u14 14) u78 78),(R Z7845 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1358,Z5329,Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R Z6204 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6985 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z755 80),Z4418,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),Z5472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),(R Z6448 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3196,(R Z7181 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5069 u14 14) u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5689 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7512,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7751 u44 44),(R u65 Z130 65)⟩,⟨(R u24 Z1210 24),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨Z2783,(R (R Z6856 u44 44) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨Z2238,(R Z6262 u104 104),Z2238,Z2238⟩,⟨Z2979,(R Z7020 u44 44),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5530,Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u44 44),Z6534,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3261,(R Z7266 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z1029,(R (R Z5089 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1761,Z5759,Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,(R Z7540 u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7604 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1107 24),(R (R Z5113 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨Z2670,Z6746,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R (R Z7797 u44 44) u104 104),(R u65 Z232 65)⟩,⟨Z1304,Z5207,Z1304,Z1304⟩,⟨(R u103 Z2029 103),Z6108,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),Z6890,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z556,Z4316,Z556,Z556⟩,⟨(R u60 Z1420 60),Z5414,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2314 109),(R Z6376 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,Z7090,Z3042,Z3042⟩⟩,⟨⟨Z957,(R Z4670 u106 106),Z957,Z957⟩,⟨(R u29 Z1565 29),Z5582,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,Z7330,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R (R Z7705 u44 44) u104 104),(R u65 Z64 65)⟩,⟨Z1148,(R (R Z5132 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1858,(R Z5998 u104 104),Z1858,Z1858⟩,⟨Z2736,Z6800,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4146 u14 14) u78 78),(R (R Z7822 u44 44) u64 64),(R u8 Z308 8)⟩,⟨Z1345,Z5284,Z1345,Z1345⟩,⟨(R Z2133 u106 106),Z6156,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2861 u64 64),Z6949,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4370,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5442,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6418 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7145 u44 44) u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z988,Z4731,Z988,Z988⟩,⟨Z1606,Z5648,Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z6620 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3462,(R Z7387 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R Z7732 u64 64),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1924,Z6029,Z1924,Z1924⟩,⟨Z2771,Z6839,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4182 u14 14) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨Z2219,Z6216,Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R Z6991 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4454,Z776,Z776⟩,⟨(R u93 Z1488 93),Z5499,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6502 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3207,Z7239,Z3207,Z3207⟩⟩,⟨⟨Z1004,(R (R Z5075 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5698,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,⟨Z3540,Z7520,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3864,(R Z7762 u64 64),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5179 u14 14) u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z1972 u104 104),(R Z6070 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R Z6860 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4240,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1401,Z5369,Z1401,Z1401⟩,⟨Z2273,Z6276,Z2273,Z2273⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7035 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z907,Z4547,Z907,Z907⟩,⟨(R u29 Z1505 29),(R Z5535 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6542 u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3294,(R Z7272 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5093 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1786 u39 39),Z5774,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z6713,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3616,(R Z7544 u104 104),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37983 ok37983)
