import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s31101 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 810734799982854174) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 8389501035) (lf 1130537660042870852) (lf 8389501035) (lf 8389501035))) (node (node (lf 13356032135) (lf 86867056287774) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 1062950676256882696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1144021519816441908) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 810743595673223214) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 1098963530357309448) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 7674593214670058078230) (lf 1024123) (lf 1024123))) (node (node (lf 1581215) (lf 136347495546947) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 9150449850652492824628) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 9076861041537218084932) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 7527136360068471586846) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 1116998268757852224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 1062963871671484496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 810742501865848876) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 819749695416352812) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 1144037459110920270) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 9002947931467330224136) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12080816274) (lf 105564055650368) (lf 12080816274) (lf 12080816274)) (node (lf 499757) (lf 7896071250339426730030) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 1130531059214909452) (lf 6510338127) (lf 6510338127)) (node (lf 14093884496544902529118) (lf 7674737337554715590692) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348923200854310916) (lf 138549404860500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630151012359) (lf 963869282075787316) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906676933) (lf 1130533259848810532) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 9076861061328427384936) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 7896125284738862252062) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132620) (lf 9372062987713613070400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 1071986464089030764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472325) (lf 1116987276527599660) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322663) (lf 900814488709169196) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120967255) (lf 9298276023513268551766) (lf 8120967255) (lf 8120967255)) (node (lf 136905775440087) (lf 7674584203072756809742) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488007) (lf 1144019866924638272) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 9371864819434403758126) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 891797947900542990) (lf 15101321425) (lf 15101321425)) (node (lf 16980582593) (lf 8781541983078813581350) (lf 16980582593) (lf 16980582593))) (node (node (lf 10847144912193109418018) (lf 1135030264486920288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416071) (lf 864791189248278582) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118569510) (lf 1071947981182058534) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 136350381572163) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 9150548917749667250206) (lf 12282405043) (lf 12282405043)) (node (lf 5436465225) (lf 9150593976835685220424) (lf 5436465225) (lf 5436465225)) (node (lf 7986913395) (lf 7305577260705321746440) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 1116988376039227438) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622837) (lf 1135001672419491884) (lf 16711622837) (lf 16711622837)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 1062950677062189076) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 112163272949836) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 9298167915131978907694) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130511268542185492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1099005864776204392) (lf 3482023) (lf 3482023))) (node (node (lf 15637880999) (lf 9150359766565317345310) (lf 15637880999) (lf 15637880999)) (node (lf 114912455614661) (lf 100061195911222) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 130854233006190) (lf 15638257865) (lf 15638257865)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 9297969747952281223198) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 9150485886046581620800) (lf 15772262603) (lf 15772262603)) (node (lf 7315693645) (lf 1130517868967493702) (lf 7315693645) (lf 7315693645))) (node (node (lf 1122439) (lf 1008913529518686238) (lf 1122439) (lf 1122439)) (node (lf 134702591025317) (lf 7084360466799689891884) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433477) (lf 9372081008709192351820) (lf 7852433477) (lf 7852433477)) (node (lf 139104664576181) (lf 8560172030501967134728) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 963870386754863158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 9371756733043346669614) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 698136016963354636) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 9076680872263355498518) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 139646433083459) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 900818886755680308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1098963531296833558) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8781587036667273412678) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 1062944631225090188) (lf 8265006123018195828766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1008911876090396736) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 1098992668690514000) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7453250302387237781643) (lf 900827139401121836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437260579116744491030) (lf 9150404810258172526636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 1008923970718318676) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162455) (lf 7305649320498383061004) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1237015) (lf 105564055699520) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 7527172397661583638574) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130534357749841932) (lf 8523604055) (lf 8523604055)) (node (lf 115457101795695841518534718) (lf 8707800041680603316260) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15369347237) (lf 139648916504660) (lf 15369347237) (lf 15369347237)) (node (lf 127008023060679) (lf 1144013269854961716) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 101166211096614) (lf 15369543845) (lf 15369543845)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260774) (lf 9371864810638310735902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523106831) (lf 9298077857433082495048) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017663150) (lf 1108015261108060268) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1171471) (lf 864786796906020910) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 9298059827641410191404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256201) (lf 9372063005305799114848) (lf 6510256201) (lf 6510256201)) (node (lf 140204310421687) (lf 8560172033800502018062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 819742003734659206) (lf 109964249645128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 1116988373153202222) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 1062934733740933134) (lf 1843421) (lf 1843421)) (node (lf 1144052860462039232) (lf 9076861025044543668262) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 4899528713) (lf 9150449851752004452406) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1107976778201088038) (lf 15638257831) (lf 15638257831)) (lf 3375425))) (node (node (node (lf 2617434119) (lf 810737553727979550) (lf 2617434119) (lf 2617434119)) (node (lf 16308953267) (lf 9298167906335885885470) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 9372081006510169096264) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 7231799291609604079624) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171597) (lf 864790095440904244) (lf 1171597) (lf 1171597)) (node (lf 499763) (lf 1116987273641623596) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 882790748243132424) (lf 1810587) (lf 1810587)) (node (lf 8121131113) (lf 7305793440084505690132) (lf 8121131113) (lf 8121131113))) (node (node (lf 156136825651220) (lf 1117004870861127756) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581245) (lf 7084369478396991160372) (lf 1581245) (lf 1581245)) (node (lf 1876163) (lf 1130531059751780372) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 1108019661100728436) (lf 3178761) (lf 3178761))) (node (node (lf 15637717129) (lf 7527055295275178770462) (lf 15637717129) (lf 15637717129)) (node (lf 114912455614601) (lf 963870381587464246) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 135252279517302) (lf 16712016073) (lf 16712016073)) (lf 3457357)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 7527091324072197799966) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 918839882737614912) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 1130533262130511942) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13490004101) (lf 1134993975838007326) (lf 13490004101) (lf 13490004101)) (node (lf 134702322458773) (lf 810742496564248620) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 138546787287118) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 9076680864566774104072) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 172037) (lf 1116992774085738550) (lf 172037) (lf 172037)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 1130493675819008012) (lf 761933) (lf 761933)) (node (lf 2072701) (lf 9002947939163911618582) (lf 2072701) (lf 2072701))) (node (node (lf 417827) (lf 117653516222531) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 9371846808334429126708) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 9003083073541012045894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 900806792127774750) (lf 3154468903) (lf 3154468903)) (node (lf 130306960662733) (lf 8265105220901695832128) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 1062977065811017832) (lf 8523735119) (lf 8523735119))) (node (node (lf 3020005381) (lf 107213927071788) (lf 3020005381) (lf 3020005381)) (node (lf 93696104730988573316399126) (lf 7527136367765052981292) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1117015860944044116) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113038991888536552793096246) (lf 7674737324360576057356) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 1008911876090257472) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671898681516) (lf 8265042160611307880494) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523603999) (lf 1130538755796418572) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 8781695104366632828964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517413499013) (lf 1008923977362178134) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 9150548929844295155764) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079)) (lf 3506479))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 4362461229) (lf 1116979577060179998) (lf 4362461229) (lf 4362461229)) (node (lf 52232104501263) (lf 1144024264971239496) (lf 52232104501263) (lf 52232104501263)) (node (lf 909421) (lf 1130537662861443182) (lf 909421) (lf 909421))) (node (node (lf 43433863667727) (lf 900827139535339566) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 991317) (lf 130852286586990) (lf 991317) (lf 991317)) (node (lf 140204310192311) (lf 8781587005880947834894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386419851398) (lf 1008916280780783688) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 1008901980485746734) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1107970730014720014) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 1062957276547874884) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 1144052856904466556) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 108864000450630) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 900806791724818462) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 9372080983420424912926) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 1135019264605536332) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 828752500516749320) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1712271) (lf 1008905279020367907) (lf 1712271) (lf 1712271)) (node (lf 1564861) (lf 9150548925446248644652) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 936833943771676680) (lf 1826971) (lf 1826971)) (node (lf 16712130793) (lf 8560226080294565445652) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288063580368977934) (lf 1144026468625399884) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 581699) (lf 819754093865517108) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 8781541999571487998020) (lf 3326217) (lf 3326217))) (node (node (lf 127554490237064) (lf 8264925058224903012382) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595131529) (lf 1144014369366638646) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 936856485035114564) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 9150404802561591132190) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 9371864829330008408128) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1130537660177088582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839052823) (lf 1135024762163740750) (lf 5839052823) (lf 5839052823)) (node (lf 1135041812513980596) (lf 9002902895471056437256) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3556941829) (lf 1144021519950659638) (lf 3556941829) (lf 3556941829)) (node (lf 8389140541) (lf 7379562416274619760686) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 882790748511567884) (lf 16980353229) (lf 16980353229)) (node (lf 16980549869) (lf 882806693040783396) (lf 16980549869) (lf 16980549869))) (node (node (lf 1466531) (lf 123158389325908) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 9150503893848021368884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1130517866685792292) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 9076843033735778336848) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3277175) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 9298059819944828796958) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 1099005862830047336) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11610988683) (lf 1008900880973791267) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 8265006130714777223212) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1144050653250650196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775538359) (lf 8781587004781436207116) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447049751) (lf 1135012670153392192) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 918829986730311726) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 101165472792590) (lf 14967038111) (lf 14967038111)) (node (lf 17114800353) (lf 7674728331454972461094) (lf 17114800353) (lf 17114800353))) (node (node (lf 1368103) (lf 1117015860944044099) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 9371954894725486215220) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 167130062766124) (lf 1116979577060229150) (lf 167130062766124) (lf 167130062766124)) (node (lf 1712209) (lf 1135017065582329928) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 7674476113383164837896) (lf 893009) (lf 893009))) (node (node (lf 11745222795) (lf 107214061289518) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184567) (lf 94563637772332) (lf 136902151184567) (lf 136902151184567)) (node (lf 778333) (lf 698139315229851656) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 8781325800401094754324) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 188425) (lf 1144024269602144328) (lf 188425) (lf 188425)) (node (lf 17114325167) (lf 9150548926545760272430) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 1130494775867523092) (lf 843811) (lf 843811)) (node (lf 3227907) (lf 1044949475108126800) (lf 3227907) (lf 3227907))) (node (node (lf 12416508069) (lf 7527046288075924013086) (lf 12416508069) (lf 12416508069)) (node (lf 7047094345) (lf 7896125297933001785398) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 127555698122856) (lf 1908841) (lf 1908841)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 918841536971112478) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785684) (lf 7527055302971760164908) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 1117004865827668044) (lf 1728595) (lf 1728595)) (node (lf 68727329415221) (lf 8781397851398063046664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114358739894408) (lf 1116991674574110772) (lf 114358739894408) (lf 114358739894408)) (node (lf 2056381) (lf 9371954890327439704108) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1062934733338279944) (lf 2056395) (lf 2056395)) (node (lf 16712114361) (lf 828752501456273430) (lf 16712114361) (lf 16712114361))) (node (node (lf 10551960982613777367054) (lf 117658683621454) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 864790089736650804) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130511268676403222) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8781587035567761784900) (lf 3244301) (lf 3244301))) (node (node (lf 3154485291) (lf 7084360459103108497438) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 9298167919530025418806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1062957274601717828) (lf 16040943819) (lf 16040943819)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 15772000427) (lf 7896017198347805163550) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 900825483825446976) (lf 5302231115) (lf 5302231115)) (node (lf 7315742797) (lf 1107993270875504708) (lf 7315742797) (lf 7315742797))) (node (node (lf 7305658333200028598407) (lf 107212987596830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447573) (lf 9297942734051098345516) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 9371954907919625748556) (lf 16309182611) (lf 16309182611)) (node (lf 112434528969722038816768052) (lf 1071957875511640072) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 864791194952532022) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 810743596075876398) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1130537656016338952) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 936849887629803542) (lf 1040507) (lf 1040507))) (node (node (lf 1843359) (lf 136352529055822) (lf 1843359) (lf 1843359)) (node (lf 97926681115943860034904130) (lf 9298023803242437673012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9076870048736472842308) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 130304812884109) (lf 864777995108745246) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 1135012667535769664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 1130533262801600592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 819749695819005996) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 1135043453861691470) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440148023) (lf 9076734907762302648328) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966046916740) (lf 105558351306816) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107757) (lf 8265006131814288850990) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1062934733606715404) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544902529086) (lf 8707755005684329529380) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348927598900822020) (lf 138546787287107) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 1008905279020580916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 1071946881670430756) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 9003083092232709718120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 131404458746023) (lf 8265060166213724373022) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 9372081002112122585152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017663206) (lf 1130534364192292972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13758734477) (lf 1116999921515298860) (lf 13758734477) (lf 13758734477)) (node (lf 135801968320663) (lf 900814489111822380) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 9372062999808240975958) (lf 794711) (lf 794711)) (node (lf 136905775440055) (lf 7674593210272011567118) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532423) (lf 918844280247222307) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 95663149400110) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 936833944174329870) (lf 15101321425) (lf 15101321425)) (node (lf 16980385985) (lf 8560226090190170095654) (lf 16980385985) (lf 16980385985))) (node (node (lf 10847144907794593103878) (lf 1144037459110920259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 864791189650931766) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463)) (lf 3391803))) (node (node (node (lf 1543626759) (lf 774708756708950046) (lf 1543626759) (lf 1543626759)) (node (lf 12148170899) (lf 9298122870339612098590) (lf 12148170899) (lf 12148170899)) (node (lf 6510223439) (lf 9298167929425630068808) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 7674512142180183867400) (lf 7852679251) (lf 7852679251))) (node (node (lf 96217938911367) (lf 1135002774548742190) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711688377) (lf 1144008871808450604) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 1071957876316946452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 1581247) (lf 9371954891426951331886) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 891797948303196180) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1108013064030961768) (lf 3514795) (lf 3514795))) (node (node (lf 15637733513) (lf 9297933719155262193694) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 1008906378532208694) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 138004682702958) (lf 136904835899593) (lf 136904835899593)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (node (lf 8633859947400709554314) (lf 9371756724247253647390) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 9298059838636526469184) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 1044943975603830854) (lf 8389501005) (lf 8389501005))) (node (node (lf 13490004103) (lf 1116982328389730334) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 7379508371979579588652) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 117653516222542) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028021) (lf 8707745983091911983112) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 698139315498287116) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 7674737329858134196246) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 139651063988302) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 8265042163909842763828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 747687708499165220) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9002947965552190685254) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674252) (lf 9150449838557864919070) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886871693) (lf 1116998268757901376) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1130537660848177232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 9297978762848117375020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 1117010363385823316) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975031351) (lf 7674584201973245181964) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175955) (lf 105558753960000) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 1098963530625744908) (lf 6376054815) (lf 6376054815)) (node (lf 17114783983) (lf 8781587017975575740452) (lf 17114783983) (lf 17114783983))) (node (node (lf 12148056197) (lf 139646433132611) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497927) (lf 1008905279020630068) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 138001058676774) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 1071952929991475342) (lf 86867056377886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806735) (lf 9371864833728054919240) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017630382) (lf 1108015258960576620) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 25840603750411) (lf 900815587817930787) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076626847213796245654) (lf 9371846803936382615596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967253) (lf 9372081019704308629600) (lf 8120967253) (lf 8120967253)) (node (lf 135805995245751) (lf 8707745986390446866446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963857191810515078) (lf 109962102210632) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 1135002771931119662) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 1071941932995690510) (lf 1843409) (lf 1843409)) (node (lf 139654889996480) (lf 891820490707484740) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 15503581351) (lf 1144050655733727352) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 9298023804341949300790) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527)) (lf 3408193))) (node (node (node (lf 4764917767) (lf 819744752982736926) (lf 4764917767) (lf 4764917767)) (node (lf 16308920467) (lf 9371954882630858309662) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 112155823816780) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 7674521149379438624776) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026924173) (lf 98966985932852) (lf 14026924173) (lf 14026924173)) (node (lf 516147) (lf 1135001672419541036) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130511267736879112) (lf 1827027) (lf 1827027)) (node (lf 16712130805) (lf 7674728321559367811092) (lf 16712130805) (lf 16712130805))) (node (node (lf 156136825651212) (lf 1135019267223158860) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581241) (lf 7379517383576880857140) (lf 1581241) (lf 1581241)) (node (lf 1876131) (lf 1062934734143586324) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 7674737355146901635140) (lf 3211529) (lf 3211529))) (node (node (lf 15637880969) (lf 783713201815928862) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 1008906378532257846) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 138005219573878) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490125)))) (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 819741998834958366) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 1071965573368102982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 1135014319085289502) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 7896017206044386557996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839151175) (lf 139646433132622) (lf 5839151175) (lf 5839151175)) (node (lf 9298276040563618513076) (lf 7674737322161552801800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 434197) (lf 1135007172595253302) (lf 434197) (lf 434197)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 1024093) (lf 747682759690207244) (lf 1024093) (lf 1024093)) (node (lf 14020088513050675216444) (lf 9076734915458884042774) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351843) (lf 117660831105108) (lf 1351843) (lf 1351843)) (node (lf 1026932878649893058) (lf 918833285265195060) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564517) (lf 891802896575283236) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 9076870049835984470086) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 3154436111) (lf 900806792530427934) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323533) (lf 9150548936441364922432) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 1130533264412213352) (lf 8523735087) (lf 8523735087))) (node (node (lf 5167489029) (lf 94568939421740) (lf 5167489029) (lf 5167489029)) (node (lf 101717107859607) (lf 864785691690139692) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 1135030259721961556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213253971785714155574) (lf 8707754992490189996044) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 30238650327059) (lf 1008913531800387648) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564735) (lf 9150485876150976970798) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 698140415144149006) (lf 15101321431) (lf 15101321431)) (node (lf 17114833145) (lf 9076861023945032040484) (lf 17114833145) (lf 17114833145))) (node (node (lf 125906229502117) (lf 1117010366271782998) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 385069) (lf 1144001175227056158) (lf 385069) (lf 385069)) (node (lf 61028197523471) (lf 963880277192114248) (lf 61028197523471) (lf 61028197523471)) (node (lf 909417) (lf 1108016360619688046) (lf 909417) (lf 909417))) (node (node (lf 9961448981879698046982) (lf 918829992434565166) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12416639157) (lf 8265060173910305767468) (lf 12416639157) (lf 12416639157)) (node (lf 794697) (lf 698134917183275016) (lf 794697) (lf 794697)) (node (lf 135805189939383) (lf 9076861011850404134926) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 1117002671837872200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 1116988373153251374) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 698140415546802196) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1071964475802632260) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 6641602572536254922782) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028805) (lf 9150485880549023481910) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 138001998348358) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 900809546275553310) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 6641611587432091074604) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 1144026463994495052) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 7674584199774221926408) (lf 2007157) (lf 2007157))) (node (node (lf 1155209) (lf 1008905283517022260) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 9298122878036193493036) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 1130517864806744072) (lf 1728715) (lf 1728715)) (node (lf 16712130745) (lf 8781695095570539806740) (lf 16712130745) (lf 16712130745))) (node (node (lf 1288081172555022350) (lf 10939433038) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 747682760361295894) (lf 1892515) (lf 1892515)) (node (lf 3457291) (lf 9002902928456405270596) (lf 3457291) (lf 3457291))) (node (node (lf 127555698213000) (lf 9150368773764572102686) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107132035209) (lf 9150548930943806783542) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 9297978755151535980574) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 105558754050112) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1107994370387132486) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2885787659) (lf 783720896249823267) (lf 2885787659) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 9371756731943835041836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986667543) (lf 1144031961552699470) (lf 7986667543) (lf 7986667543)) (node (lf 1135043461982748852) (lf 8560226073697495678984) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5704687637) (lf 900825483422728227) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 138553499295948) (lf 891797947766325260) (lf 138553499295948) (lf 138553499295948)) (node (lf 16980549821) (lf 936849888569327652) (lf 16980549821) (lf 16980549821))) (node (node (lf 1351717) (lf 136350381572180) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 9298077846437966217268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 1044925283906158628) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 8781713142954398154832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 9371846796239801221150) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132676) (lf 9298167925027583557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291535) (lf 1130537662458789992) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758472331) (lf 1008900885470511148) (lf 13758472331) (lf 13758472331)) (node (lf 135801968418983) (lf 9150449846254446313516) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510272597) (lf 1144052852273938516) (lf 6510272597) (lf 6510272597)) (node (lf 140204444672231) (lf 9076861010750892507148) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100615985488019) (lf 1135012667535679552) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 918829987132964910) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 138001058480142) (lf 17114587295) (lf 17114587295)) (node (lf 17114800321) (lf 8560172046994641551398) (lf 17114800321) (lf 17114800321))) (node (node (lf 30239724199943) (lf 1117015865977405536) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899528773) (lf 9298276004821570879540) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 1134993975838146590) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1144024264971288648) (lf 53331750412365) (lf 53331750412365)) (node (lf 860241) (lf 7231763262812585050120) (lf 860241) (lf 860241))) (node (node (lf 10671480967) (lf 1008901984982138926) (lf 10671480967) (lf 10671480967)) (node (lf 16711622839) (lf 963864884029276204) (lf 16711622839) (lf 16711622839)) (node (lf 761931) (lf 698140414741495816) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 7674584206371291693076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 172041) (lf 112161125417036) (lf 172041) (lf 172041)) (node (lf 17114325151) (lf 9298122879135705120814) (lf 17114325151) (lf 17114325151)) (node (lf 876611) (lf 101165472841748) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 1062963873617641552) (lf 3293443) (lf 3293443))) (node (node (lf 11208532105) (lf 774706002963824670) (lf 11208532105) (lf 11208532105)) (node (lf 5436416009) (lf 8265060179407863906358) (lf 5436416009) (lf 5436416009)) (node (lf 8121032777) (lf 138004280049768) (lf 8121032777) (lf 8121032777)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 89620801503262) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 783720898397323308) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 1135019264605585484) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 882806691161735176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 1135006073083625524) (lf 1543675923) (lf 1543675923)) (node (lf 1564851) (lf 9298276000423524368428) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130533257969762312) (lf 1663131) (lf 1663131)) (node (lf 136905641238713) (lf 7674584207470803320854) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671546511) (lf 117660831105102) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 864790090139303988) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 891797948437413910) (lf 1990851) (lf 1990851)) (node (lf 3162383) (lf 9002947964452679057476) (lf 3162383) (lf 3162383))) (node (node (lf 3154468875) (lf 7379508364282998194206) (lf 3154468875) (lf 3154468875)) (node (lf 1044945627757707400) (lf 9371954895824997842998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1071964473856475204) (lf 16040943787) (lf 16040943787)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 8264952079822667284510) (lf 11745452171) (lf 11745452171)) (node (lf 7181279307) (lf 900825484228100160) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 1130538759554515012) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 134702859493557) (lf 9371729710346070769708) (lf 134702859493557) (lf 134702859493557)) (node (lf 7852433491) (lf 9298276018015710412876) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 7305793433487435923464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 100066497560630) (lf 12013723795) (lf 12013723795)) (node (lf 1466523) (lf 7896017207143898185774) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 1107970729612066824) (lf 8389402717) (lf 8389402717)) (node (lf 1007731) (lf 1062950677196406806) (lf 1007731) (lf 1007731))) (node (node (lf 1843393) (lf 138549404860494) (lf 1843393) (lf 1843393)) (node (lf 97926090784102505085681668) (lf 9371810779537410097204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1062934734277804054) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 8560226107782356140102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 846771849111306380) (lf 864777995511398430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1144019866924728384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 1071971070926241872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476787339) (lf 864785697394393132) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164807) (lf 1144050653250650190) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 9076861008551869251592) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 98966046916740) (lf 107215269249088) (lf 98966046916740) (lf 98966046916740)) (node (lf 1024061) (lf 9298023799943902789678) (lf 1024061) (lf 1024061)) (node (lf 6510338079) (lf 1130533258238197772) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902398014) (lf 8781541981979301953572) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12148121765) (lf 138551552344148) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 1116991671688085556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1098968479434702884) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 9076870070726705397868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 131403384938639) (lf 9150503881753393463326) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 918844280381472840) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 1099008061853302892) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 1135014320024813612) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 8265042159511796252716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712777) (lf 9372081014206750490710) (lf 712777) (lf 712777)) (node (lf 136905775308983) (lf 7305793436785970806798) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 918844288233209928) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 963865983540903982) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1044920335231418382) (lf 1843423) (lf 1843423)) (node (lf 139654890193120) (lf 8781587019075087368230) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 10847144912192639614982) (lf 1144037463741677664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 7896071254737473241142) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1098969578946330662) (lf 16577798375) (lf 16577798375)) (lf 3473723))) (node (node (node (lf 2617368583) (lf 878296495940796446) (lf 2617368583) (lf 2617368583)) (node (lf 16308936883) (lf 9371909846634584522782) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 9371954905720602493000) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896979) (lf 8781316786604770230280) (lf 7986896979) (lf 7986896979))) (node (node (lf 783713206178758790) (lf 1135014320159031342) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1116998273120780468) (lf 963864884029325356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1810635) (lf 101165472743432) (lf 1810635) (lf 1810635)) (node (lf 8121147509) (lf 1098979474081218580) (lf 8121147509) (lf 8121147509))) (node (node (lf 156134677839884) (lf 1008918477656555596) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559225) (lf 9372062977818008420398) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 936833944576983060) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1071986466035187820) (lf 3547567) (lf 3547567))) (node (node (lf 12416491657) (lf 9371720695450234617886) (lf 12416491657) (lf 12416491657)) (node (lf 110514274869385) (lf 1135007169977630774) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016101) (lf 134152767889524) (lf 16712016101) (lf 16712016101)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 9371846814931498893376) (lf 15772246155) (lf 15772246155)) (node (lf 8389500973) (lf 1130531063107223622) (lf 8389500973) (lf 8389500973))) (node (node (lf 13490004103) (lf 1116979577060089886) (lf 13490004103) (lf 13490004103)) (node (lf 103915996881045) (lf 7527082324569524437036) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433429) (lf 123151745450062) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205941) (lf 8781532959386884407304) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 172051) (lf 1008906378532118582) (lf 172051) (lf 172051)) (node (lf 2056347) (lf 7379517380278345973806) (lf 2056347) (lf 2056347)) (node (lf 761941) (lf 698140415009931276) (lf 761941) (lf 761941)) (node (lf 2056435) (lf 8560226081394077073430) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 117653516222499) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 9150485879449511854132) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 101166076878884) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 8707908146763358076998) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 1062952877763625100) (lf 9298023791147809767454) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 1135012667535818816) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 1107999867945271376) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3020005387) (lf 918841537910636588) (lf 3020005387) (lf 3020005387)) (node (lf 11437512780695877238806) (lf 9371765739143089799212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 1135024762163740756) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213253971786519593046) (lf 7674728317161321299980) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 3691241495) (lf 107215269298240) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 900815588623450158) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1130537656284774412) (lf 8523604047) (lf 8523604047)) (node (lf 17114718431) (lf 9002947946860493013028) (lf 17114718431) (lf 17114718431))) (node (node (lf 15369412773) (lf 139651063988308) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 1135006070466052148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260750) (lf 963857187447881758) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 43435743043599) (lf 1008916274136858696) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696983726) (lf 1130538762238869612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 900815593925050414) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651826838) (lf 918828887218683948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794709) (lf 90170356359204) (lf 794709) (lf 794709)) (node (lf 140204310323415) (lf 7674737325460087685134) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870386419851410) (lf 109964249694280) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 1144009971320078382) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 1130534357884059662) (lf 843877) (lf 843877)) (node (lf 139654621561024) (lf 936856486981271620) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 12282290311) (lf 1144052854756982908) (lf 12282290311) (lf 12282290311)) (node (lf 5436416069) (lf 9371810780636921724982) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 107764488822852) (lf 16040911047) (lf 16040911047)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 864780749256523806) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 9298275992726942973982) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632502292552) (lf 1008918473160114252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 8781325793804024987656) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171593) (lf 98961684193332) (lf 1171593) (lf 1171593)) (node (lf 1007679) (lf 1144008871808499756) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 891797947497889800) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 7674737328758622568468) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1279072875734794252) (lf 1135019269370642508) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1597507) (lf 7527091336166825705524) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1071941933398343700) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 8560181070686570725444) (lf 3227913) (lf 3227913))) (node (node (lf 101166211170440) (lf 783713202218582046) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035269) (lf 1116992771199762486) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 891820488761327684) (lf 1925227) (lf 1925227)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 7896026205547059920926) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710733) (lf 9150503900445091135552) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 1130534361642156102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1646729) (lf 1144003926154002462) (lf 1646729) (lf 1646729)) (node (lf 9002857885867424759972) (lf 8264952087519248678956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667603) (lf 1008923970718318670) (lf 7986667603) (lf 7986667603)) (node (lf 1135043461982863540) (lf 8560181037701221892104) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 696341) (lf 1144014371850010678) (lf 696341) (lf 696341)) (node (lf 4362575917) (lf 9150404811357684154414) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1130494775330652172) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 9076861016248450646038) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368227) (lf 123156241842260) (lf 1368227) (lf 1368227)) (node (lf 918844288368394372) (lf 918833285667848244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6778560549) (lf 1130512369127571492) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8707908152260916215888) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 8265042151815214858270) (lf 7449468967) (lf 7449468967)) (node (lf 130306960629957) (lf 9298122889031309770816) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 1071984265065775208) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167751181) (lf 107213927120940) (lf 5167751181) (lf 5167751181)) (node (lf 135802102669479) (lf 864785692092792876) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 1144037459110920276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672243) (lf 8560226075896518934540) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47830836371475) (lf 1116998271643877440) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 9298059828740921819182) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 738675560569667598) (lf 17114603743) (lf 17114603743)) (node (lf 17114833121) (lf 882806693175001126) (lf 17114833121) (lf 17114833121))) (node (node (lf 125905692565637) (lf 1135024764781297750) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 9150593965840568942644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 936839992360697894) (lf 7047274535) (lf 7047274535)) (lf 3309875))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 532527) (lf 963857187447930910) (lf 532527) (lf 532527)) (node (lf 100949364644900102929465414) (lf 1008916274136907848) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909393) (lf 1130538762373087342) (lf 909393) (lf 909393))) (node (node (lf 9961593105863866925062) (lf 918841538044854318) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136901614297269) (lf 9150503889449974857772) (lf 136901614297269) (lf 136901614297269)) (node (lf 991329) (lf 698136016694919176) (lf 991329) (lf 991329)) (node (lf 9372063017957968363734) (lf 828744804740546580) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1543675913) (lf 1135017070347386952) (lf 1543675913) (lf 1543675913)) (node (lf 17114325175) (lf 1135002771931168814) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 738675560972320788) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 936857586492899398) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 7084324430306089467934) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 9371846809433940754486) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 114361558589520) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 11363464594523139899412) (lf 7084333445201925619756) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15101206729) (lf 963882476215369804) (lf 15101206729) (lf 15101206729)) (node (lf 68727597867123) (lf 7231871349203642138632) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1712269) (lf 1008905279020490804) (lf 1712269) (lf 1712269)) (node (lf 1548459) (lf 9150593961442522431532) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1044920334828765192) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 9076861015148939018260) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1288081174635470870) (lf 5637783619) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 138001058545686) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))) (node (node (lf 127555698196616) (lf 9297942726354516951070) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044949476249747652) (lf 9298122883533751631926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 1044942876092203076) (lf 15906726091) (lf 15906726091)) (lf 3293523)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9371765731446508404766) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 963875879145553984) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1044949473161969744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9814001136676590682123) (lf 783720904101576748) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 9002857885867424645268) (lf 7084369473998944649260) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1117015860944044110) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 8707800026287440527368) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 900827140743299136) (lf 98966046916740) (lf 98966046916740)) (node (lf 499765) (lf 864786791201767470) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 936833944040112140) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1107986674409717796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773132750418740527108) (lf 136347495596099) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 9371864822732938641460) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1130531060825522212) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 9076861048134287851600) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 918821190637289502) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117504253868195217548) (lf 9371954901322555981888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 1108013062084804712) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552835723) (lf 1008900880973979692) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418967) (lf 9371810775139363586092) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120885333) (lf 9150593984532266614870) (lf 8120885333) (lf 8120885333)) (node (lf 140204444672215) (lf 8707529813608332689422) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118208171532435) (lf 1135014321366990912) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 882790748645785614) (lf 1843297) (lf 1843297)) (node (lf 17114603713) (lf 8781532975879558823974) (lf 17114603713) (lf 17114603713))) (node (node (lf 56628540203047) (lf 1135030262339436640) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 1144001175227105310) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 8265105225299742343240) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 828743704423596040) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11745222791) (lf 1008901980485607470) (lf 11745222791) (lf 11745222791)) (node (lf 12953526453) (lf 1008900880974069804) (lf 12953526453) (lf 12953526453)) (node (lf 778315) (lf 1130485978969063432) (lf 778315) (lf 778315)) (node (lf 9372063017957162926262) (lf 8781388850795878055956) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 153933104447496) (lf 112163272900684) (lf 153933104447496) (lf 153933104447496)) (node (lf 9371810785588483047582) (lf 9371909855430677545006) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942147) (lf 138001058529300) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 1071971072872398928) (lf 3326211) (lf 3326211))) (node (node (lf 15637733541) (lf 7895981169550786134046) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 9150503894947532996662) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 129754721378412) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 107212987547678) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 783720898799976492) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 1144026463994544204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 891813890416492552) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 1144013272338382900) (lf 5570207763) (lf 5570207763)) (node (lf 1564843) (lf 9372080991117006307372) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1071941932593037320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712016057) (lf 8781388851895389683734) (lf 16712016057) (lf 16712016057))) (node (node (lf 12819095703) (lf 123151745400899) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 7896071253637961613364) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 936833944711200790) (lf 1990819) (lf 1990819)) (node (lf 3244303) (lf 9076734940747651481668) (lf 3244303) (lf 3244303))) (node (node (lf 90068884478223274941366282) (lf 7527082316872943042590) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 9298276005921082507318) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 1130534361507938372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 15772016811) (lf 9150395795362336374814) (lf 15772016811) (lf 15772016811)) (node (lf 5302214667) (lf 8265042170506912530496) (lf 5302214667) (lf 5302214667)) (node (lf 8389501029) (lf 936857584546742342) (lf 8389501029) (lf 8389501029))) (node (node (lf 1188989884648439812) (lf 1008893184392585246) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 6715425585324827770924) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 9372062994310682837068) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320629) (lf 7674728314962298044424) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 100061195821110) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 1130538755527983112) (lf 794717) (lf 794717)) (node (lf 1007723) (lf 7674728322658879438870) (lf 1007723) (lf 1007723))) (node (node (lf 15033958558) (lf 138551552344142) (lf 15033958558) (lf 15033958558)) (node (lf 97926681079912863791333380) (lf 7527172400960118521908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1071941933532561430) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 8707800060372300988486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 1062952877763674276) (lf 7896071241543333707806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 963875879145603136) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 1130534362313244752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 900814488306286627) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 8264961094718503436332) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1144052852273938510) (lf 118211661586583) (lf 118211661586583)) (node (lf 65428660084791) (lf 7231790286609372577804) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12080816260) (lf 105558753935395) (lf 12080816260) (lf 12080816260)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1071941932861472780) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544365527102) (lf 8560226089090658467876) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11611185285) (lf 139646433132579) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 1135006070466002996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1107975678689460260) (lf 16443547813) (lf 16443547813)) (node (lf 3260711) (lf 9076897092324469669996) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 855780147877691534) (lf 9298077834343338311710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028331806791) (lf 8265060189303468556360) (lf 61028331806791) (lf 61028331806791)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 878300895061114926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651925158) (lf 9150485875051465343020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 991319) (lf 9298276029010826690656) (lf 991319) (lf 991319)) (node (lf 140204310421719) (lf 7674728318260832927758) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782145159) (lf 109962102161480) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 1008901980485697582) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 1130531059349127182) (lf 15101305041) (lf 15101305041)) (node (lf 139654890193088) (lf 9076734924254977064998) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 12282355879) (lf 1135043456478969976) (lf 12282355879) (lf 12282355879)) (node (lf 7047028807) (lf 8265006136212335362102) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 4764852231) (lf 878297595452440606) (lf 4764852231) (lf 4764852231)) (node (lf 12282388627) (lf 9150593953745941037086) (lf 12282388627) (lf 12282388627)) (node (lf 5436448841) (lf 9372062992111659581512) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 828744803935240200) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722761) (lf 1144021519413788718) (lf 9597722761) (lf 9597722761)) (node (lf 516157) (lf 1008900880974118956) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 138001058430984) (lf 2056413) (lf 2056413)) (node (lf 8121147497) (lf 1107986673335975956) (lf 8121147497) (lf 8121147497))) (node (node (lf 156136825323532) (lf 1008918479804039244) (lf 156136825323532) (lf 156136825323532)) (node (lf 12953559225) (lf 9372080992216517935150) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1044920335634071572) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1108015263054217324) (lf 3383707) (lf 3383707))) (node (node (lf 15637880997) (lf 7379481342685233922078) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035271) (lf 1144014369366589494) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241481) (lf 138005085356148) (lf 15638241481) (lf 15638241481)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251173) (lf 7379517371482252951582) (lf 3020251173) (lf 3020251173)) (node (lf 1053954476615417994) (lf 918839882334961728) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315497005) (lf 1062958374113345606) (lf 7315497005) (lf 7315497005))) (node (node (lf 1122437) (lf 1134996726899245086) (lf 1122437) (lf 1122437)) (node (lf 134702859460773) (lf 810742496161595436) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135043605) (lf 136347495596110) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 9002893888271801679880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 1008913531129298998) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150015983770) (lf 819750795330633774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 738675560435449868) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 8781587010278994346006) (lf 2056427) (lf 2056427))) (node (node (lf 352291) (lf 117658683621460) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 9298059832039456702516) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 138001058660388) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 9076861042636729712710) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9371810767442782191646) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1144019866924777536) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1130538760359821392) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 94568939372588) (lf 5167489035) (lf 5167489035)) (node (lf 11437512784544503480342) (lf 7379562415175108132908) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951430) (lf 1144031961552699476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113039213253971786519461942) (lf 8560172032700990390284) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 5838725143) (lf 1008911880586788928) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 7896107279136445759534) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1107970729880502284) (lf 6375989279) (lf 6375989279)) (node (lf 17114718399) (lf 9076734923155465437220) (lf 17114718399) (lf 17114718399))) (node (node (lf 15369281669) (lf 1008923970718318659) (lf 15369281669) (lf 15369281669)) (node (lf 963880284776317062) (lf 1144013269855010868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167)) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664227982) (lf 1008893184392675358) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197556239) (lf 1135017065582280776) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449976913) (lf 1099009161364930670) (lf 7449976913) (lf 7449976913))) (node (node (lf 43432789794823) (lf 900815587818102830) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 918828887621337132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696393) (lf 129752774959212) (lf 696393) (lf 696393)) (node (lf 140204310323383) (lf 8560226076996030562318) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870385950048390) (lf 1008916274136809507) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 963865983540953134) (lf 17114341567) (lf 17114341567)) (node (lf 942181) (lf 1098963530759962638) (lf 942181) (lf 942181)) (node (lf 138555109933248) (lf 1044942878038360132) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 15503646887) (lf 1144052852273938499) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874309) (lf 900819986669961270) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 138001864130628) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 864777994370547742) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9372062969021915398174) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1117004865827618892) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 9076473698983914684424) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026924169) (lf 963869287243235380) (lf 14026924169) (lf 14026924169)) (node (lf 11585104751533025017898) (lf 8265105209906579554348) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056415) (lf 1130512367248523272) (lf 2056415) (lf 2056415)) (node (lf 136905775554745) (lf 8707754996888236507156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 1144026466477916236) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 819754093462863924) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1107970730417373204) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707755023276515573828) (lf 3293449) (lf 3293449))) (node (node (lf 127555698213028) (lf 7895990176750040891422) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455598217) (lf 1135007169977679926) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1130512371275055172) (lf 7449976939) (lf 7449976939)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 8264961087021922041886) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 9298077853035035983936) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1098987171132375110) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 1144001175226966046) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 9150395803058917769260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667591) (lf 1117010363385823310) (lf 7986667591) (lf 7986667591)) (node (lf 1117027414004498612) (lf 8707754990291166740488) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5704687637) (lf 1144014369366499382) (lf 5704687637) (lf 5704687637)) (node (lf 532541) (lf 9371765740242601426990) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 101165472776204) (lf 16980386013) (lf 16980386013)) (node (lf 114852565098911132447113276) (lf 7674593222366639472676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 123151745450051) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 936838892849070116) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 8781695128555888640080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 7449468943) (lf 9150485867354883948574) (lf 7449468943) (lf 7449468943)) (node (lf 121509793800333) (lf 9371909865326282195008) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324303) (lf 1130534363923857512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887797121270128132100) (lf 963864889196724268) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 7896071249239915102252) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553853078) (lf 1135043453861691476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538391) (lf 8707800028486463782924) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832446984211) (lf 1116998268757762112) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 747682759824424974) (lf 17114587351) (lf 17114587351)) (node (lf 17114833089) (lf 936849888703545382) (lf 17114833089) (lf 17114833089))) (node (node (lf 8412526040113556504708) (lf 1144031964036055126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751)) (lf 3424565))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 532525) (lf 1008893184392724510) (lf 532525) (lf 532525)) (node (lf 100949364644900102929465358) (lf 1117002666804412488) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893033) (lf 1108019659154571380) (lf 893033) (lf 893033))) (node (node (lf 10671480971) (lf 95668451000366) (lf 10671480971) (lf 10671480971)) (node (lf 12953526455) (lf 9298077842039919706156) (lf 12953526455) (lf 12953526455)) (node (lf 991305) (lf 1130481580922486792) (lf 991305) (lf 991305)) (node (lf 9372063017957968363702) (lf 7674521155976508391444) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 188437) (lf 1144024267454660680) (lf 188437) (lf 188437)) (node (lf 12819226783) (lf 1144009971320127534) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 747682760227078164) (lf 843843) (lf 843843)) (node (lf 3219847) (lf 1062958376059502662) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707295297670) (lf 7379472335485979164702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 918834384776822838) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 138002669437008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 918823944785068062) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764785700) (lf 7379481350381815316524) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123159329734856) (lf 1008918473160163404) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528306159701) (lf 7674593206973476683784) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1712265) (lf 1008913530995081268) (lf 1712265) (lf 1712265)) (node (lf 1548443) (lf 9298167914032467279916) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1130531058946473992) (lf 1728667) (lf 1728667)) (node (lf 16712114409) (lf 6125057705276382412822) (lf 16712114409) (lf 16712114409))) (node (node (lf 1288081174635470862) (lf 13086916686) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 9371765743541136310324) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 882790749182656534) (lf 1925315) (lf 1925315)) (node (lf 3195149) (lf 8707800059272789360708) (lf 3195149) (lf 3195149))) (node (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 9150593966940080570422) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059)) (lf 3342675)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 130304812884133) (lf 7379562407478526738462) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1008911876090347584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1130531063778312272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 878297596391964716) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1135030259721961550) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 8781587002582412951560) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10000416900) (lf 918839888039215168) (lf 10000416900) (lf 10000416900)) (node (lf 8389107765) (lf 864786791604420654) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1044920335097200652) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 7674728330355460833316) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927599370608674) (lf 136352529055828) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 47834058006599) (lf 98961684283444) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 8781713156148537688168) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 918821191039942686) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 9298276011418640646208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1130538761970434152) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 7527172396562072010796) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 9371954913417183887446) (lf 712789) (lf 712789)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145171) (lf 1144019869408149568) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 9150503890549486485550) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 1130511268139532302) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16980582625) (lf 7674737338654227218470) (lf 16980582625) (lf 16980582625))) (node (node (lf 10846928735012479320070) (lf 1135030259721961539) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 13086916643) (lf 2617319431) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 8265105202209998159902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 9150548940839411433544) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 7231790284410349322248) (lf 1990771) (lf 1990771))) (node (node (lf 11745353871) (lf 1008913530592428078) (lf 11745353871) (lf 11745353871)) (node (lf 136902151184565) (lf 1116987273641574444) (lf 136902151184565) (lf 136902151184565)) (node (lf 12765696389844770111562) (lf 738675560167014408) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372058511608756486326) (lf 936849887495585812) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 112161125466188) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9150593962542034059310) (lf 1581121) (lf 1581121)) (node (lf 548899) (lf 882790749048438804) (lf 548899) (lf 548899)) (node (lf 3350935) (lf 1071984267011932264) (lf 3350935) (lf 3350935))) (node (node (lf 12416508041) (lf 8264916051025648255006) (lf 12416508041) (lf 12416508041)) (node (lf 7047028745) (lf 9371864823832450269238) (lf 7047028745) (lf 7047028745)) (node (lf 16712016103) (lf 138004548485228) (lf 16712016103) (lf 16712016103)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 89620801552414) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 7895990184446622285868) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 9150593979034708475980) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 936849886690279432) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 7084360467899201519662) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 9076536757075279380502) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140077751713934) (lf 123158389325902) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 8265006135112823734324) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 936831194120192022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 8781695121958818873412) (lf 3408153) (lf 3408153))) (node (node (lf 11745468587) (lf 810734799580200990) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 9372062982216054931510) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 1098986071620747332) (lf 1941613) (lf 1941613)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p31101 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166436e5101831a16f415381c4a1df43bc79350ff831a16fc0e250fd9e5643ee2e18646a1f308cc0e150f786e206342df81c5074e0a7c24886daa1df3ca478d90eb1e4243b478b90ef21e543d611780e4a1df0adc37a85c50b7e018487790d7010d43be2df818d06e21dac3b8876f10821f1c40188130fce1ea41d381c3092208bc87786daa1e73c842df818d00c23cbc87387e50fbe200c41f87a90ed2071404382a702b600b477d906b1db543c63f290db038543be2ba865f0c8e15842f78f2aa1db078478d50eb82b23bea874c04b20d5439e1b885bb092e0e9a872c011003a047a871c15b1db5438609883a6a1bf40643f050dd8516048a86dc8030f514366276843a906f160c2ee46df8b961b7c2ba864c800b01f478b807f1e4216fc03b8ec1000600040028007046620dc0e1816f0f561f1c3f383a70922125c0a682b71e5d435e0188edb01fe000c78d81e1056e3c5c0a4816f02f620dc76050d5846a070a869c62521a315d434850cf86de16442448388a10b3b04275c17b029912de1bc83e5210912d625a84eb096d40c60409030a19b199c2d2857ea197122c1c447d186ee1f42864c2a72181431e019802f1d5543162dd84a3074d09f60258023014209f418742cd90061dba165c2cb05f60b32861c69104ca18b2860c18d217520de0c682330386034c3d2c7a50efb20dc3be50bf802a00440a450bd8022052a85dc5b500d2071285cc6670dde1b6a1d6c37907590a7603d83b085330a7417982988d373eec0ba469587da166c2f5415182a22e0c1918a8882a30c641898315153105360a8801d029918b634d85670d2918a631685650c5142de2d985dca16b16a40db50b386a20b12858c0ff0295086624184fc8343062c01c8219034142be07f8122a15b03fc04f802aa1571c2c38487488dbb199c34b46d98db215bc36e41d78ba6075a854c34b204d429e1bb851507354296155885790ae1ef641e87bca147172c39586d6a1431b5c36a82c3096109f613e811ca13f065c100802aa11b0184846509d803e15fa84dc5bf074b0dc41d24f698dd23da284cc37100da0e9a419c8251065425e130830ea12b014c08f5093832a173c2bf50918c961da2840c3c52101423e04387998f324226420876a8f6720dc3d95081a102422404347f3a0f21fca846c371074a422e04387df211320fc3b4508783fe091a842c0490731420e2bf870d0cd613f2840c371031a1e843ef81c50d460e9a83fc33706c141f618b8360a0f70dbc1c34ea7807201047535079907e1f7a83bc4e909f610f283ac18b034141ce1238646a0df1c34837507186de161c1e783868cd31cb427e86690d2141be33484fca0db161c1e985dca0d703fc08f5069867e04b40ba4757868603440bb44258646184c38a4421901620343e741278842136c2124121824200540934755801e1d5c3aa43b580fe0ed2833c53f0e4e41967dc8804876b0de425685d10769418e1ac8730a0c3166c1c9505f8b120682809c71b061d002e005800120254176134830ea0b70de41f385c70765416613082c6a0af03fc0a747318e161cc282ac37703260154015505387c6410a828c1ff0449413e6a68d4b09f94136824881ca09716a402a83968fb7200c3ed504990821e62823c26f05c941161f390438b8e40fa820c101061d1e7e028829102451d7e3af879e8153058c05450138b0e177480283888f1b404c3c643af86f20eba81fc379076140f62e6903b8baa0922818c379206140e60d3802aa06f14942978adca05340a43c64fc58c5e09323c9c7610f251d9e3b3878c8fe33f143f850358be6190a819c70b03ae173c2e98730a06317541d8502f832a075a816c105029140ae07f81488fdb1fb4814c8531009409e0ff824ca04b0de41da5023a02a14fa810c3790baa0ed280fc1950baa075a80ec7390e761ccc61d47d98fb21de641b8778990b1cdc39d8c84a037214c3f6501990821f5a80bc783100d1d863b087f08ecf1d9c402853ea02b2114403501390a6210a808c7db10061e72807c519088540361948fe8a01717a41ff50098f6e20f43c2500783fe3f6a802c7d710822072801c67d063e1c4a800c5f30c493ffe3db883d10913ff62e586429ff707fc1244ff98b8a17aa7fbc56f0aea190a7fac5630aca190a7f9c76310993fc605585ff1fd121462e586d6904f2144429882690571d844154fd386423f4a7f7cfb910853fb6381852d0c621c827f0c31d1fc13fae0cb8199061d3f9e381852d067618c47f383609fd307fc1154fe79f661c9a7f2c40b09f93f8e384832f0c421c727e3c7011f8d3f8638085130cfa1c4a7efcfcb06c13f763e58783908e1e0a3d6c32b03fe06947ed8433044d1d4e3a987ad03f93f6e0d28fd9865608927ebc37b06fa13f27eac07f07613f4e289860d0e293f461308fcf83fe0cac1874fcd8a2605a27e5c8450f953f2612e82aa9f8f144c38947d18b4a0e62325c83f0f411926324856d0c951d963b287d090231d4c40885609f8b20b442c4845908e21127dfc7031f7d3f0e3e48fc190a61e327dfc52f0c620d1c3938fbd82ee3eee42d8795901a1e527dcc85310a13ede055822a9f6b0cac1134fb390a2214c3e447898a42149452847638ec61e2275cceb70ca23ae27d8c4630a4214fa7d7c507062e05a27d6c525067205d27d5c40908753ea6231846918dd) (ReplayFast.packedGroup 6 0xa7c1538f2f0ba24214760823303861eac3e38821207e025c00283e5225e41b478f4d99a19e43747964d9787a6431a41bd03f0d5b448c002466980ea40fa2f6c03f218d07162e6903e8247071409186e1000a3c6c37386e91e5e3cb415b86671fa909f62f98622838b3c8400283c71df6449c78b8f21000a43f48888f2e8247001479083c70b6636646cb86531e56048c76d90051e3e3c6c0e2883f1036177441b912b0b023ca4796871906d617cc37c86230e8e10d42138668838b44d400281c51df63c841e3818d0b660dc43564123812e44d400281c51df601c479085b3078e194c795804501fe43bc41f881b0bba20dc836912b0b023ca478f8f2d0e3217cc1bb8625024609f489c41c5800a3c841e3913502ae071487e8edb1e3616142c38f2f1e5a17b478f47df8b4243b20e2c18d0b660dc485b881b107e1e843ef90e103893f461a88fd0a24f449c78d51398656427c112513784de048a89ac0971e2e44ce0ef8f1aa24f077c04b51118ca63cac2e58f26a21b1f1c3d550f18e561b62877c18d06e21e843ef81c5221a0e9a871c04520d5432e20584409fab3f54002508581da025a141c5cb05051ab63d087df038a070c1d3829f04661244842454f8a9e1ab2802c03f20da401486345ed8dde17b2863c36f0b0e432a739c371224d0e261b78388907706340e2427d809e09f23bdc18d223608e487842838e561b520ebc07d032a0b0c0eb427d86ee00142d990b7106e16048888f2882fb167c87740979e3639cc871849110763c841bc800507be17646cc8d9703e2065404081591df612b41598f2f203e16c4373822f02b63b6c07f902b02de05f40bd8ec100b6025c043802d218e00ac13e8283215d025e00287710ed21f1c41f88210ef641b40698f1f012e44c6029802aa25f001437086e91e5a199c7ead0a31fa920ee00283df06e216cc03083a70fca1f7c401883f103e1da4895883b1e5944ae2c286e9216d438e0028e730bb23c6c0f890e302b23bec03e82b320ad449e24c83a6a1ab063486a51238b9a3f52890c5b521f1408603d90248bdb199c2d285ec9fab194c7954f27800a195c3298f291e5620e62f9872b0c852096029906a8edf200c3b780868f4f020481046b18be61c643114005a24200141db8f270b8e0de47ea8f1b1e4e449c37d8f2d0dea3cbc33091230b7a1b840c6806909360a9c3588839104a1e9c0e251279e4e44842e38379000a0edc89591271ce5129625484a4a2573c9c895859b1e3e0f54002512d8b8e44961bc91249fab3f5477d512b800a0edc79391210b8e17aa894c37900fe12b41d951239e4e44842e38379000a0edc8918f16a24f01d41d85125876e0ec2891c0810761419e2919066a2433c840028f271e360f240f58e72a1d720fc3bd47c1804603921c3c8530f820bba002c387000a01d4739807f21d5447e2f2857e8c73171c31c40059e4e3c6c0f583871e42447c78b85bf1ce63c6c89080771d82016487c87a1107e1da40028086a1f3063487c5121a1d639ca88fce7300fa3bec008801d02aa047c76d511d8b2e422288dc5b708a60e9288cc0d121190fae1bc85c707d60ec241ac6b1106a1eaa1c3c3871ce63c9c0f58f1a87330ddc1cc5117874a1f8e06a877d0fc544562b28646a22713cc27684aea22310e41cd50ed86ee013c876510f85160482885c4910db144262b88573005543f61b882a7218a43fc86dd0db0fc943de1bc8597009e0f8c876c439072d435e21b842909f918e62cd90d6894b129427e43879e4e0e1c88586388db71ad42bf46b380c2439a31cc5530a9a1acc31c90ed0db543ce38c87468db73c5c02f910885830aec160830e8c7343dc31c90f321da3c5a31ccf210d6643b478b80610a9a1b6c31c80868db7154c2a6876f10061ea40e1822f21f91ace794858d1e3e0ddc36d85c70d651b6e79086db21ef17242e290f31e2d1b6e0308f290b163cb441d87710f8e1f9c8738f2f0cce1b6a41dc08702b2056c0168f1b1df63b6c14590ae8db715442a687710ede1f1c40187e70f520e9c87b849109321b6c78b48358f8e20ea409c8411026158236ec83f106917b61458696870f3c9c1c385ed0dba442e37e8f1a8dbb1b747978f1b03c23c5c0c6805f0b7a4426885876f10061ea40e1822f0b8e43f611a865f1e5542262f986268dbb171c1bc90ed1e2e017c885876b10821f5c78d86dd2111435e1f185ea8d4f0dbc01a83888bdb3c9c8848f170bda1bc4879465f8be6191a2f6cf210b7e01842f690f30c73056486b8efa8bdb16fc0c6806106e2021c846876b0ee21dbc42087c71006204c3f387a9074e43fc0e1822f0cbe3cbc35385610bda18e487e465f8b7e06340e1822f06e2197a886c491053e053a884d0ed1e4d197e2e290f70aea197c2b086390c8e3caa868d0d10c4543be33387190d211b6e36d82c31df50e1e7938f2921de43b478b805f1e36442c37e876b10821f5c884904307c63c7c1b7803507120e1c867848b0dba10747968edb1e5e3aac14582a7009642bc77d46dd86de1b72885c379010e00b401a8f1f07c6166c1cc510980be06343b5876f1082200c3eb87a9038a155c2de8f2f20860f8c78f86dd806a0e24867848b0dba3cb41458edaa20f1cac32451058f061e3a844cf1f0d670f8c1d846afa1121f5a2aac6b30aaa1aba881c035219d1b7601a90cf1e5a)) (q (ReplayFast.packedGroup 6 0x194c7d0513ba1e23a940aa913aa2c307647b3412387c2048a8afc0ff22b70a1c08e514f82b63bd2862c59b07da048a06ac0d521e23a948a78f8f218a45661e29158a18b3e948a78f8f0b6e43c4752806122b63e042cd90e11e9208d486281c31f3a1ea41f682cd0246021c0178ebaa2bb014c3e84123809e048a8adcfa5229e3e3c2db90f11d4a035401a908d088e45660788f9ca2af0e2483d850908f6108c3f487c4a29f43c4752914f22ab017c876514f81aa44ac7ce807b21e23a948a9914f006a414c7c05153a1e20f6c752514f9f4a03548958f9d00f643c475280870ed61da480c864b21aa3d248a9914f1d75454e82183e31f023c9c0ee8f32a1ab16e486a514f81d203567d290f11d4a3b4c02d8237229e192c875914d1e92454c06a80991d7603d432a8f9ca2a7112c2298f9d1f1e0204822514f9ece45448788ea500b61da43ba8087229e3aec04c9137229e3aec1db90f11d4a454c1ea8f80a2a745442cd805303ce0e5c7998411042602da8a7c3b721e23a948948ef50096454c7c083db0b36453a8a9d0f11d4a0f4407a8f9ca2a343c4752803303ce3cca8a7c1231f3945362dc8800a297166437b85eaa29301fc8215147882245162ca907aa257171c8954f278b2a3c9a8a1c6fb1f4d44be2db802f225d450620485fca27f098416447dd8fba1dc4043513d8b360e6289dc17b1e2944e603d9042a26f44a477a5135810e44ce84881c2a25f111c846512b87ce0a72894d0f102b63a92893c3e3072d448e3a88775016d448601c821320e9446e13083510591444627084b2a1ff0cac7f450fd818610fa878c0f71f3a3d9c0f5865b1f411d7e3ee875f034543be2458388a1db3d24870c1e11ecd139632984e4a1bb12641e083a6a1a7170c2f550cd8b2a41d480883888f77196c7ce43eb80ea0faa272c1c51f4911160209137034507e60fc833d0eb21eec155443f887e139422250c78e5620b2862c5bf00da08d42238822a10300fc84050bb848a173c81750b986a60b2285ac26f024139ce0358e72a14305bc0c347e380ce3aac11b87e2a1370984149420b840e15fa050c5fb0142082a3ecc58d013200ec10b80b70fb241ea842c53d030d42062458384a0e31bdc76d506186aa0c3a82fc5a10735412e03890b0907b019441e50338de643c280fc6670dd60a0a802c5150875400e38c86248fff17cc3ff48478076211a7f1c59107113f5609883a6801f003c06a4fd38092166c1cb4fc784661e923bec54d20f5003e3be800e9e63437c1d34f2f80ea0eba796c53b02fd3cae20580a89b2b364c6ca84fc9e530c0c1674f1d9df20a9c78e4f27883241ea790c7c906c13c7e03291209e3716d40e14f178cb619547984853a1b63a9a423c41920e121062df82331047208c410483f8b420e5a41ecebf0b7e08cc411482d9fee0a0a3d2c0d50f4a070a411c7e7221a070a40cc29f02990ece2ea83b2902f16f484048158ba642823bdc5b70ef520360ca903282470ddc091480b878e44aa401c05b2241200602f90f88fff0ddc86647fd80da43f23fdc37121891fe60c5905e884b1c0421247178e021c5a0cfc18b033d06760c5819c8347062c0d1438386de0e0a1c2c36f07090e2e1b7838a837f06340df43a786e20e9a0e1c18d038507060c681c08e471c0c39147298e061ca2392c7030e491c8638187208fef1c047e947d38e02400a389c7010e250e8e1b883a28e2b1c0438a47278e061c9a2f6c3d30bd905f6375817c8f171f4c3c547b5901a1ed23f5c80d10151f1e40687ea8ebb1f1c3ae47718f8e1dc23b9c8030ee51d6e401875a8fcb200c3f2409d905a02723f4c82d0fd11ede41e87b68be3211c2f847af908e1eba3acc8470eb11f0e42987c28f73214c3dc477790821dda3a8c83f0ea117c641185f08b8320642e04561902e15823fac8150ac1137e40084de8f8b1ff426f47c38ff2137a3dac7ff09bd1ebe3fd84de88fb1fdc23e47738fea11f2177c7c505dd1d663e182ee84bf1ed412f41fd8f5e07f204ec7730139003e3ac800e8ea31d44007475b8eb6003a3aec75d001d3b6e38c859f21a53b062ba86249d7f16fc036844907493aae033911a9d4f01b487f46b387921aca14ec379053936660c990b48343163c0d0482180da426a01ec03d1d4d1d5e29787568faf0ddc830410982c20422338c70d0ce1082e0cb820a881f0dec20741b7832606da1cac37707290e6e1bb839a8bfb1c3c2fe43b386f20eca136c19904d905fe0af817e8e3b1c2438e47ab864a3f1a1cbc377072d0e4e1bb83928f43174489446ad8102407a25bc37720950ec628c8fe2845b019c0368ebe824710bc1cb400586060bf4163400180023c8409180670f5500066cc80972266001404b83b107ca3c7c1db8f170b6a0634802906d1db6207440d8841107e1f5c3d08f1b045a000401d81c31d5608cc0738ec087633c5c1bc80970d5a01c41d885630b9a3cac25b87aba10a3b0225bc097000a16d40c680650472070c3d587c7104241b425b8f1e9df70f4c8024d998d5a001437386e91e363cbc79684ad0ba20adc85c422d8d5a03fc04b80451b3108a611482f504591ab689386ac906f0f9481f46ad9df6025c0028f17031a01a409180751e5242ec3d587c7104220dc00281230b6a025c1f28f1f20da1b9c79786ad1e4d3ca6002809700d2048c03a85b5031a) (ReplayFast.packedGroup 6 0x143c2124e4b8d02392a211c4030845463e0e990b28eb71d6c2b050c58a5243128c6c33b0e4943b629690eca317213c3bf5189863e1a043895161817e45828c3c1ff06b209328c2c52f068e43b28c1c1a5052545963198726a2c302e40155159834a07b28aac4ed088145462d0839882db14c40b6514389e6110289dc60b0806107e38a8407880e107a42bc8570e49209e413865c9c970c7c7258712a26f1ef43c8512983a643c606e8246a1db18c439350c58d3e1c920bcc52f01a205e27ffc3250a2617fc38a4fa5834a3e747d0c719044d3e760d282949f1f19cc14b4f678806115a7a4c10b05313cce03c802a9e2b030c1154ef58f26115a769c3471f7a1c9275dc63d0e4d3a9608981689c973ffc13c47f18e4e1fc422b47c78606089a3e0c50b0cf61c4a3dac4dd08451e7e296816c8eff19ec3d5472f8f6a216a093c0b5024d15061a5824c86371aac392416d86821a843924127870205b4272812682db0c6c28480b5023605b21b3c0df049905761b3815c89cb1fa43c344078f8e21321d7c40f09f90d9e3c1877e85df0894152c2030c450a86094869d059108460e38246841f01fc1d740d58b2a448204ec0d50a820d9c3e08fe31f1e02742df90ec813b3e847ce872f1da603542a087c11fc63e3c2728367019243c47528e4b0f3e3c547268f6703c23d24043818b06e21dac3b490490c9641e483a8ea7074a0e9c108820f054a0a8409b82ef0eaa101c04e479f8f823ccc3b5904922523bd407f8fa11f3a1cbc76984e506ce43c47528e4d1d76012c3cf804b22793cce7ce8ed31e653e867b3872f0f8203541b385c30b02164c8a185ea9f3b03542a087c11fc63e3c87891591d491cbe39783668f830edc27290f11d4a1f040438ed386ce45447b347c186ce3b4c1f18f8f0ed2192c7d0907907da3e741db84e50a823d9c0f08f490b7e3a9c86e87c09f4313942a080d5045e09147a48f818b7e070a3e0c3a70f823c52799c4e51f493b4e8788ea509ca0edc7c080351da63ccc2ca8e4d218a3aea726d08f2241365e11787c1853e1eee24887c08e5f3ccc0f38f6689cb0d9c87891551d490d9e8788ea50f763ccc1b3805f22750d9e89b8d971f1e03542e6854100f644948788ea50e5e3aec0178367059a3e921b3cfa109ca3e042c38d971f1e0d9c06a85cd0a8201ec89287bb1e66207c8b044e59b2e3e3c7d0854100f61392397c7bb1e6601442a0807b06f2064c8788ea5013e00ac07f916486cf1b847b38fa11b2e3e3c06a85cd0a8201ec89290f11d4a0d9c16684e51f0200d404343679f421eec79981d91e9216d41438d971f1e1ea478d883b045e0a7c17280d50b9a393472486490c8e1cbc2ba85fb06ce0c3c080826ca2c317742da913ba2c23d226cbd0f11d4a44ec0188ef50f76365c799513ba1e23a947d083cb0b663e943b4864b20f244ec1d3518180f242ea3e0c17b02a701dc3e08152a27712443dd8f332302460c78a91610a823d24753829f029a415c89d518382623d9c75381d91e9146062a0807900ee3d2478a917982623a9a89dd13b1de91eee7d091791f1e1eec75d90f11d4a01841e5917f8066423c8b747bb9f42150407587baa2f315048bc80e91d7545f685d8245028a03928bccfa101aa17342a0807b224a43c47528033033645bc0fa81f10f3a42ec16682b3010e017478a517380be021a0fcc31b04ba07e2862c0e90a813f8e03d81c49da744a477a8d979ece0a1c09047d1891e3f8a3b7c76f0f511f1680c805f031a00d42c38755071241ec203850908ae1d843e24541a18a43c47528ed300b61f447c08035010e1da432585411e92365c87c516b84de068a6cbcf67218a43c47528ed300b61f447c08035010e1dac82491370a823d242a685b51f42079c6cb8f32a2bf02640df915381a604cc3aa50c58fa23e0487883d51d493e9e3b4864b10051f463e88ebb22be3e848628f9d22a63e9a8afd0f11d4a0f7c7d3cfa7226e014c8788ea51da6016c043815900663c547b3915f1e653e9e2a08f4921e23a9476987690c963e9c4018fa09f4f1da483c87d11d7615047a48ed321e23a948628f9d22a63afc7c783e322d51f468b98fa1226e014c8bc87d11f4e16142a08f490b6a43c47528ed3073216a4799917d0f4620028bed0f11d4a00bc8bdd0491b2d45e61db85411e9243c47528ed322e63e842da9175a2ce1da43258800a2e73b4c8788ea5005e15047a491731f1e16fc1e4917507da3e748bbc449211945d689b859b00a60e628b9c3e321e23a948b5d04300fe45960ac8f14a29f00c41ea90eea08f411c0d150e18b52459285ac7a9076e1dba2a0c54121c23e826cbd0b503451e7e7c084458b2a11122a0d0f11d4a3b4c06a85cf00b63934724914f1f1e0204892916b1f0200d4043876b203241248b990251b2e433c77a8fa70f3e03fc081810109661cb42a08649048608fc187871b06d21d2a3cfc5870f3e3ccc8b7844500963aea8b9d0f122d603542e7914f1f1e02042ec83ff207d45ae8a78f8f01021396272865b07c23e728a7d0f11d4a0f2c2d98ed300b645ac3b490791ce63c5403e83a709223d9c1599057229d45c62559024a2d743c47528087006645aa8b7c589224145b62d48055073545ae8b08f32a2d315d42b28696a2cf00bc02d8086a2cb01541cc5163882241ea7d2d0f1010e3a9206acfa501aa))) (q (q (ReplayFast.packedGroup 6 0x1c746d291ed082210748f58d910bd21f5a8f6c5c309f613a48f691ef08861bf434a51ef95ae1bf456a867b159d1f762cc86fb23d61f748f6c65900011f762e186950bd636441db858d0fba41ea8f5c5c3083a106c6c88695000147a60b1815f23cf091407251df83ba477a3ecc41d0fb1182624782731521104e1f284130ca218228f0d1e100aa012466f51e199d2011c6c84609811e33f2209c30905fe182412683e5005a104c8f0858f0cae194432c8e351a4e38948958e1300c20f2472651e59abe05546bb8dcd23c70acc85f51e18ca2368a6b8c16102be05546c68d7105660522304c3e505ee0c2411584130ca218228efc1e11b1947760788cd48c13472c6d1858f1a4e06843cd879d0ef21f6c304804900a633f40ad8d6c8c13349c01684fb09d2057c2218dfb083a29e44ec907b0716182467e8045022a35b2304c4fb09e213a427b83bf07a20f5c05b8e131c4a38d4065912b209d104e1f282f7061208ac27d816109d2058c82a8051088619446fd8d271ada107410b81ab02262a321f2c16102c60f94209819320aa00ac30491dd042e194469351dd89d213ec221830905fe348c72091dd049236f411a80b511a947760ee91d18ca638c2304c2f7061208ac209816302c213a427d905508860f9417f87ef0c12348c7208df9083238848e891cd23b303c412651d1846e227e0788d488c130bdc184822b09d213ec0b181610826415422181930056066c1f282ff23a20924304441387ca0bdc184822b02c20bfc0b1841323961fbc8ee824d049206540158377113e472c6918d9f016647628eed1cb02c2058c8e691dd0c1239046cf8235007236f40ca91d9005518268e6816302be03940b0816323ae065401583770c1147768e6816302be349c11b80e51a11472e8ee91cb1a45104e1f282f7061208ac27d816105fe13a40b1844306ee00ac0ca824923aa475c8e691dd0826348a8eec213042e367a8ebd1d7046e08cc6e051d789f613c427484f71a6e08d482751d582c6057c07250f59b5a08cc69e44139a2634246878233042a47321f2c41305ee0c2411591d702c2058c1f28215042e343c0c9802b21ea44d632c8d1ca1eb085c1bc8d1b02c6058410a8d0f20aa346468990f500da16fc0778cd3006a0efc23d50f58aee15c4455c30905fe41ca23dc16302be0394117913487cb0bdc184822b23ae104c1f284e909f6110c23d87ef113f03c420b486586720d823f7c16102c622ac456802a882f1fbc20d84171a311fbe68e841d1be111ee184816105fe058c0af8247239a182401588af10c611ec455460982be22c4456886508f7034469e841d1a110f9620982f7061208ac8eb84fb02c213a40b1837720aa00ac2b988af08f6227c22088ab07ca02541db860908ba347467880011c0e02cc8ea447b85ee0c24115816302c20ddc015856b23ae13ec27483970882058c0b08377005615e42b9845786120bfc32380f1048d104e17b83090456475c0b081631a4636f4209802b032615ac2b98d9f042611ec6fc83e51c1e22bc3f784570f4641248b791211c62164c2f586f71c891fbe0c982f7061208ac27d84e90fde22ac220889f87da0fbc0f847ef832602540f883ed08ba38821f2d03f07ca0f8c0f8447b85ee0c241158dbd0326367c69182130ae613ec274837f01aa110c3cb88ab0c96106471084571c1e40fc822809503e1115e0b1815f0b7e01b422b441385ee0c2411591d71b7a348c317816302be0ddc1bc8df91c1e00ec2df806d0826367c109859520ea11ec3cb44139b7a0de4707806d0b7e0ddc6fc803b0ad2058c0af81b7082638c40f48cf9077e021c3b4847b8c96115e87c81c321ea3522209cdbd06f2383c03685bf06ee37e401d8ccf06120bfc1de858723ba477c3ed87e5071241ec42383a5074e1424209847b0a4e1ebc3f78457019208cc12380b5113d477e3d48f1f0cb635240778e20a3bb0ddc6fc83791c1e0ef42ec8dbd00da00ec67c81f3050e0a240438d6b1c8a1dac80c87d0a3af05840b181950056475c69191dd1b3e07646ee51dd86ee37e401d821323b3476471883771bf2165401d83791c1e078c67c83bf23a947661bc8e0f06ee37e41de87f911521e7404a82cd19f2018404351d789d213ec1bb844323a2085445691d723b2476e32b8d1ea3b313a427d83770886085445691d703c2345a8ebc2150b1e0de41bb85cf05ee13a401c841d1bda195c6fa860b118a1c748a581e3076e33a48eac0611c9947461bb91d1042e22b420e8d9103ba474e32b8df4a3a3343c0ec8d16a39f194c69351cd82c2058c44f889d0055472e10a8d0ea39302d40b551c788b6140c05a816b09ca46ca8e2c5051fbe1c528e1c33505520d843de87cca383065c0ca8246a37f141c75251bd827a050c01551bb8a461c0c28387aea3730a4412751b7840a09328dac37706f610ea8d9c503084546c6344868f0afd46be2b785630d2d46b61ff83f70b8e40928d5d0170a7d13b627984ed09650d361a6835b0e9946a67ba8e9b077e3e128d3cfb9230943c617a82f1039243c2127c5a7036d092e12782fd049546960e382caa3470d448d0c1c7233f0014124519d8b3a06da8cdc481021146663199197868e14c43934f8f82163e3a8cac50f0e29464e159807d20553f160648fc48f631e543d847238c661c8a13bc25d04ed46467dc90ec884b) (ReplayFast.packedGroup 6 0x20e432184911c061c7c2d8854f23a5369e2d986b3101616bc7018dff0922407a6d2c15b23de357a6a8d16701e234f2695c02f103a207c82482cd22de021c6c8805f1b9a07646d6400981de0c240b082f702c6415411280091a1e16240198d2b103a41240d1826f02b2056c6868d0b00a642ba695c16302c2415468785890ca642dc32d8d271a3634741dac3e1038900262d08d2b076a0022695c16302c241542d086530cb6368c00086b1885a42221dac58922de41348e94009805e084c8b7917f0ca61e6c3ce800900c2017c3bc82cd016e104431383b50be6384a1bfc0ef02c2058c37486e706fe4154358817d1a5637946d2917f0ca6017c02d8e4f1b8a353c15a90ba8d6334bc6d3917f0ca6017c02d8e531b9247a46a845ed856e05221bfcdff02fa380a092c0ef024a1ba4373837f1a0205f4682437f81de049437386e90dc200d42f6837f0faa41e432986b122e60ed46f484c70b5d37a66f48e169caf395c2e785cb1b91395e72985d31b810ed61da85cd0ba2394a358c0ef024a17b432986e70dd216b42d985b50d6137a627884f71c26386c6d8872b0cce2052358c0ef076a479a2f6c0350dce1ba42c3876b20320e2432984bd0d6216b42f646b18ca637a43b490790b5e1ac48f34de99ca605f472746b18b9a194c3b590190bdb161c35845af80c20e9a092c1250ed60b3480c881f0b5e41b2092c1250b0e0dfc80c881d0ca641b48e990b70b5a16d42f683b51a36384c70d8db122ce0ad48c08d40876b13c427b8163204a0ed46e484b31ca634bc8be91671aa10ed61da88391b1305646c345ed9bc220e46f4437f806a0dfc2f690cf1b12345c8b388471a7203c46ea4d89810e362402f8dc5221e355a6c4c08700c205640b08163032a07646c48d6300ae395a6c4c15f232604841458d88a3df0584028811e824b334c67281250b6a33840ec8cdf22de1e743ed85ae824b00ec2c381610bba3bec40e8cd92032412486780d51a02337c14580510249395e1bc802a8b5f16c42d785ad0b0e1ac467e88391a091ac601a910320f610443588e4f1072395a358c59f02fa1ac472951ed8be6424a8f3ce1b02fa385a8f0c0f707e947761bb837907f5476e2d09108a3a716c437385dca3a310b41c951cb8362089289ac161023d442621683968faf10f4313441b87e20e6220bc16102c644221f2c24901c9068638c862881df0f9417b8309045613ec27481a11a46105c2218df9083633e402391cb0fae024470791351a9203bc710841907722afa89ac0f71c1e38841dc844915811f5e0d083e5083633e43eb809103891f5e0d08e4123a206841f2841b19f2011c6cf84171bf2348c016912d01aa1e743ed8f270b1b03dc710441b83420f9420b8df9005a348c20d8d9f08270144209441b81aa1e74166858d1c62106c7078061077e021a2c6c0d50f3a0b341eb9167010e194c6a4805f1c8247541228dbc883703543ce87db059a44b48b38f271a9244ac7104417809233e4029841382b635aa0d0c3e505ee0c2411584130836068404884e9009213ec221858d0092085c07b8417157e133c56741a185ee0c2411583e50826106c2c691350342107467487d723a5068620d841307ca0bdc184822b0b1a448489a81c519da085c01691db23c206843cd877923ba477e04c80b6a3b713ec274837f0776110c55f513587ca104c20d82f7061208ac2c6912109f613a48ed837f083a110c89a51db99d20fb48e9c65719e944d61db83e50826106c17b830904561634890821701e233543ec8ce900a6182466c51218cb233c2304c115159d163627d84e919a6012402380450886472c32b8d1f0b1a182420b8d0b1a32122c56746098b860fcc8a5458d9a16343c68c82f7060a34ac14d86088837106c8ed841b0b1a346c82291348b1b106c1f283c9005a0184043876b203241242c68d0f0b1e44822c6c16102c641540288d191a1616348a75121a39641d46874e2980c2058c0af80e5048a344c3eec5bf08f5106e20983e5005a106c3ee8e2900c2448432b8d4523aa08bc1228db90b7e070c23d87a3077e41246fa81a100aa366a890c06106e200b404c8657224237d402a80531b36359c0c581a123da1e5a890c3bf0fb138a671486571c1538a62e6903f076e0f8489080f11c5144863ec91d29c53195c6a24d65876e0f747f18e0a951b04546b147dd8836196432b8e1c8837085c20983e5005a0bdc184822b09f613a418287dd0336062c2c791210f2e477c8f3844108360dc40308e4d077e0f146f88e2900a60a6c6b28273151a02bc8f6c10d0ea1106e8ef8085005a106c1db80f91fc647b220dc58f22421e74166879b0ef2085c7269167001202dc20d84171a86381c1f18fe2a3cf1f742c791210f3a0b3420983e5005a058c0af904523de39348b3806100be35048f38db0a3df477c1e491ed85ee085c184822b1c2e066c17b830507aa37b4029829b1ac609cc2468a90a3bf163c890879b0ef2170c10b802d23be02dc0048e4d076e452a8f5c3c907b6381a8efc58f005a106c8ef87d7076e0fb41f18e4d00c2381a3ebc4110fad477e20e858f0b86105c8a583b707ce39340308dec8fbb104c10b83e505ee0c2411584fb02c213a40b191df0fba415402881ab03ce110c8f58a8d0226356a8f5c41d1b991f7610b8085005a0bdc184822b09d2362c0f6805f0fba)) (q (ReplayFast.packedGroup 6 0xfe455f8945005601440d88d6702262e1a357c6af07091dde1d98061078a00bc0b1815f225e021c7268e350ed615343bb91df1a8a11ec07282451b710ece03083c5005e05840b184191bea41546cd8e4d0a9a117484641278012049c1d98cf51aa2058c0b08379032a00ac0298ce49aa3002409283b319ea049c6fa816302c20de40ca802b005a347c70e88d11b3607646ec48d187a235421d9c16302c20de4093819500560494077830905ee0c1427b859711a217cc84981dd044a189c3129077071e18e41d986b70d0a19c2468c12703c22342729c3d507b637c2468c1251baa19546f0476d844a18a2093c125024e03bc2cb837909f60584274816311a217cc3b6819320aa00ac21e81a70c4d1db6077812711a217cc092859709f60c2417b84e9044a1db43eb48d191a204946a7ccf11a57195467e48d1824a049c077859706f213ec184816105ee13a40b188d11a26017c6a78d2b087a0e4c04387690c9643547298d269a57353c4688d1300be049c0b0816320aa0f8c69590031a4e3c9e043909121a9353e468812507b63472468c127225a2342695c1251a552346092812701de165c1bc84fb0612058417b84e902c6234421e8d4f1ca717cc3138225032640e26d3c6850de219c26a7c02f06f205840b18d4f032600ac0288da700be021c3b587692032192c86a8e251bf635b420c90809b4f353c0b1816106f2064c01580511b4b056c6ab4d4f805e353c6da8dad1b16354606a90111e4d353e017805f010e1dac3b490490c9643546d180d51bf5234682981268edb0f8c6954127873a0494004816102c6347c67a8e1d1b7200bc02f86551c6a049c6fa90551b3603e46b28e4d0a9a11ea093c05f005e10641e880870ed61da480c864b20f6153440081c31b4e3512092c009024a049c68f8e3519ea00bc3b68d4f11a236e402f90d50f461ea482482cd010e0edc7298d451aa2105c02980511bea03546cd48d186f205840b181950baa00ac02980511bea366c06a879d059a23446a8d12522cd353e004812719ea33960ad8d668edb0024093812506120bfc70591d90ed92cb60b0805122b52bfe8f18d808edb00240938cf5024a1db471a48d181e235123b6cd1f02c6057c1e4837f01ca3512093c1250612058417b82ff02c6049c11290550eda334c67e8ce915fe33b40ee824907760dfc8ea8cd48edb0c2417b8127044a2bfc3b648c79a2637046d8837f1a6d1db609280f1165a0c2417f824d02c6058417b8127044a41541c98193041a057c0d381a503ba079c844802b23ae1db443388c711b223443d9847108ea0c7412c88d511be0ce42888361166310847d84aff832605840b18afe965b058c0b082f70612049c11290550326153c57fc379207129e612491d4872700bc01a8d18824f049418482ff23b2049c8ea812501de11c42cb904514f2475c1c94a7982c213c417f830509ee057c2e481e1205e17ac378903a872703bc1c98ce5024e11c423990450a9e29de59881a1899a2cb2093c0ef0726165c0b081630c4e15dc2bc856d0056049c37e85eb03ce015c0d082dd024106860af8475030d049e07786290342058c0b085970c4e15dc2bc802b005a15b41c98ce5024a11642ff830905fe35440ee81ab0492353c2f5874101e2475c53b8a7914ea2c6c57f8127163d29e612b8a7914fa0e046e64a7794ee095c58c4d4f876e0f9c8ea90890ed61da480c90791a9e440c6d24d4f9c2e393c7558d4ea113021c0308dd09aa30bdc18281a1052a03bc1c9816302c2165c31385770af2354401541a1834203ba6a8c12100ad0e4e2cb842d07da0e4a672c12519fa334c18482ff0d62338412485b923aa335404c80651f8e114c8228cec8d630784672412581de17cc0928d510d61400e019802f1a1d35462cb90890c4a170c32184710e6617aa358c0ef024a1ac40048d1f19ea37d40178d511b3603542ca879d059a400c726916700be35148f48db8a0070edc1df81c51c15354667a8d510b464224801919300b647a46a251938b46422420885f30c4a1ac46fa80870ed6406483d85910e3238e28bec0512371400e6dc847100be07140438e0b0ed203c42df84578c9620046a2412581de002418482f7044a400c22b8d1f1aa200bc09285a3032617cc18284f71c7a443c70583790b9a07142bf86710e3211c4311510f80c2422c359504d8e6e061a22bc0ef05ee0c2411281dd0be6170c22b500380120bdc1848225200633d281dc4af02960b22801c1e719c935460b1816120aa0edc0e2854f19da0eec674454f87aa0f246f6400981de0c240b082f702c600242a78d512006415411286b0a0070edc0e283df19da0ef46744d518a9e00241db8d5119e20f0c6958cec9aa300242a783b707ba0f2c6958e068a9f400c004854f07ba3542801c009076e03bc2a783d70ca6400c6fd501f9bda400e2d091d09ca70c2417f816302be039481d829c9bd3194c7094de58a9611da358c5a10d61369e11791d49aa3194c7124d2b9fc603e22a7c65319f90ed60788cf086ff026422987e2824b172c41c400981de0c240b082f702c604940048cd319d2168482a822519be45bc329904919fa20742f9837f0dd2400c680437f82c6058482a8cdf0b1242dc32d8ced076a33c2004c0ef06fe002468c8d2b0ca6196c6fd8df10be635443b490790dba369c6f685cd204a) (ReplayFast.packedGroup 6 0x18261f68ce90cbe1f6467c455382c200c4801915b1a150f96020859507ca035220bc5a100920fbc8844009807203dc00443e5a02241ea01cc4fb001200e427481950fba10f417b830903b60894077808f02c2058c015822d8ad215dc31341278236068a01cc3e5007102b627d84f109d213dc68d82131b2900e611683090aa602b400480ef05fe091c304812723ae1fbc4578039042623548b7879b0f3a1de43ed8417108e43d220bc5a1009202541cb841123be35040248417106d23566a282331b7122be6c582331a691fbe2f990fa824f182417f8309048e08b417b8553044a00240938573113a084c05a8d9311a620dc83b41278012049c3eec16102c60ddc024802a824f02b4116800909f605842748163087a049c3ee4609845a002468d808f082e025481f422d815a0024184816105fe058c30483e5048e08b46898d09089208cc46b87dd811e00aa116c2ff06120f9412384fb0c120bdc2a98225015a002407784e90fba235421e88af08321fbc116821301222afa116cd8b045a34d42df8449013208cc88b47ef82c2058c01587ef1286256a46ac2ff0612091c3ee816102c6012420b802b0af2235432391d69287084c2248d3491ab025446647dd877222bc02487dc915f364469e8dad042611241198a7a8fbb0edc8a847d786120bfc53c46098aee0bdc1848553044a03bc2b484fb09d20ddc3eb4553815a002407784fb0612058417f84e902c6064c82a8047087a105c015812707ca091c2a986090cbe475a304c8d511b210642248d3c8aa7344c684848d889208cc46c43e581da0022093c3790012346c6f6841901da0de46d8830905fe091c6a0823311a902b6004816102c602b47038379024e0e160c980470055049e6da8d1d00120c2417b82ff044a000410980ed048e350c119808f239902b66da8009015a347400480ef0b7e01b40b1815f01ca350c04c90f91f8e1e8c22990491c4a17cc32385c3082e38740238125a2de0002056c30905fe03b4123400986120bfc0b1815f024a12341f28125015a049c004838503c23752246c48d01de17cc0048125024e0e142e18647015a33c470380610aa60c2417f8609048e1f746da460981de17cc0048125024e0e142e18647048a03e2246c125024e02b48f58cf0821f37b40308447089237ec69e85f30b86191c12287dd1b5902b6056810f0aa61174246455382c2058c8019055072512360878127091a346c1e28125211a16dc6938e2901f112360048125024e0e140568419091a104407785970612058417b81630caa11a46fd85f30b8644743218623044a1cd40c9897f20711236087802f024a02b42088009024e0e14077830902c20bdc0b19055044a447432a84671b46384c030908d0a9a3932087c0ad082200240928127070a03bc184816105ee058c669841919d24154112911d1a5502b60778009024a049c1c284fb02c213a40b180ad021e337c82a843d1a56170c0c98597091a17cc3218623060a13dc231871910721cd433889670afd1236676816302c2415467483b919c9043e17b8309033608940568cd3042603bc0048125024e0e140b0810f19b2123488e909520ed1236676816102c633f42238acd115e22c48989076821f0c240938009024a0e1417f816302be043c35883e587ca03e2087c2f70612066c1128cd3042603bc0048125024e0e142cb816102c617cc2e1911d0c4a41dc08783770aa60e3c01588b3091a1c6468045538bd61bf40f640ad824a049c8f581250012049c1c280ad1a3601840b081630aa6343c82a83931a32021c3b5901920f619542a68d27211a11247148d088aa70184077859706120bdc0cd8033044a021c3b58769203241e48a28d190caa349c2f9911d0c4a043c6898ebf0b7e11ec68440ad80120494093838501de13ec18482f709d200bc2a9819b11a20894056843d1bda44748978dfa815b0494056855305ee0c240cd8225024e2a343f780f900a62b3c30489431ac52a361bb82f70612066c112812501de002409383850b2e05840b18a8d005606542bc80f911661894561811f12852b0e0178db100be1c6472685931c2d2a3617b830903360894092812700a60e3c56180f912862a320cec7990339250e017816302be01848978e4d010e15343b59049033a039423d811b1aae35b40e390ba8aa704940048127070a03bc27d830905ee13c427484f7128608946ca8061005e165c89780871b461da42f9911d20f2189483b810f0aa5250e0928009024e0e144a18d5183ce37424a1c02f00c2422c4a14ce587ee31124a1c1250012049c1c2802f00c207740f38da91d7e16fc23d8d38815b00bc09280ef0012049c1c2821312861dac3b4907919ca079c6e880610159339627d84f109d213dc6ca8d8d03c2154e0308d8b1d7e16fc23d8d34821f0ddc2e18161060a13dc0b18195212600ac1c78da70bd502b689783712032083401784fb02c213a40b19055087a44746fd907b0aa61644727917d1ada02b40874943824a002409383850eee018402f8db103c237423bbc02f010d0ece6d181e71bc10e1627d816109d2058c68f8cf51c3a382c01783c506e201841d987770426366c0c99055087a0fe46fa8943128a02b401580511ace043c3b58086821f40643aa810f07091dde68f8cf51c3a382c1d983c509f6058427481630eee366c0c99055087a)))) (q (q (q (ReplayFast.packedGroup 6 0x21c0ad8d6b026a367c0998df90b2a01048bd876a81df056c6b5837900b2017c6de843b009603ba09ac135008e104c67c413591a204d467c81e51bb904d60c9816102c604d47078379005601fc66d413580c216cc0998df9006a161c09583b7026a02ac09b9167211a1da416684530c9641e440f8e410b5e177424886e1100236f4077807d1b0a431c3fd809c826f02ac095813300c216cc6fc803506de0edc0378ccf1a92021c84680090ed61da403b80790c9641e46c28dbd0b5e194c860849f0a4e04dc3e2413580de3884691813501d6352209ac1331bf204ac1db806f199e018401a8087211a1dac3b48451089a406483c91570b5d04ce0998d6b00a604d4099c06f1c4204ac1f7815b19f104ae09583850ab23614038807f026515660378e2101ee1e9209ad1351ad504ce70783c919f104ae1c2805900de38840af858d19f2211c03c808100fa35247078d8506e203d4691802f22ce02643b5876920f207340998871141e04ac3aa413386e201640e681c902661d542ac9119119504ce0998135161a03441d1484780de388444f8dbd0b1a33e41c288471b0a01fc70785bf00de388407a91751a45211e6de858d19f20e1402c806f1c4203d46918233005e459c04c884181a61da231cc76f10011636037858c870b01bc710815381ea0022037c15300de03cc691415399f20f6c6ee8153070a383a21dc16102c60654040802a870b10ec32d8e310dfa18e20a9c3851b3e00cc0a98d4900b6021c3b49079089221048468eab074636f42dd8e410922392415a903288770e146cf8df90b2a010422c84e909f610ec0a98d4900de348c0b1884719f20f4402d80870ea21dac1069019018e012c8a78d6a908f0c2417b81630086089c06347518b2a0104246d08f20e90e160378d2302c2058c0c9804d070a36f43a8884720aa00ac6fc83791c1e01b42df848d01ce33e401a847a891b01bc6918163009a0584423819300560de470783851b7a0c2417f8d49048e1232423c84719be3612423c8471c1e1d441c28dbd0252054c6698d4899bf211c7078751070a36f403b883d1a91334e18482ff019211241198083048e022c595484780fe361403a87a582b233e23a8c75107b633e23a8c75100ea383c1e181e91c611d460378d23009a064c0b0816320aa211c015438582c2058c3a887a519f201cc1c29055108f0de46fc83b91c1d1e963a8816102c60f141e88e0f1bf2020482a47518ea201e403980811a92211c7078e310b6633e4224908d006243946b5475180de348c026819308b205840b1905500560de470781531a9211244a481db03ba0fe20a9c06f01d2348a037c0ab19a635243a887a502a601bc468ce31108f079c6ee406f80de33e4017805f010e1da483c864b0ed640640a98cd31a9205840b185b5108e20ec6fc905500f601dc7078fd51b09054e0378cf91b3e054c71883dd11a236f402f917e91a3334c6a480ab00f203ba0a9ccd31a9202ac0a987a59b7a01e400441539b3e23446fc81530ea301bc67c80ab0f49054e0378cf900be166c0178cd31a92116427d84e90156110404387690c9641e40a98751072d054e0af83e31c1e16fc75390dd074e070c14f8d85092208bc0a948d180de33e401788d080df334c6a480ab00dd0e160b081630709334e0558cdf19f2334c2248e0f00ea03ba669cce51b7a032422c84fb09d202ac220830905ee0bfc11582470466334c59c4ce599be33e4055807301dd337e06484590156021407c4cdb82b236123d2c45909f613a422083c507ba0f447078e311bf2166c8938751802203ba11cc2390b72112c3d240d3831a43ac32581c3037e034c2ab81330ea1334e05a8a7a965f03740044b118a6205da037c06f01dd2b0e1e28d64951b389486a8db494ff144c192871494f33f0c1b0495b8972112c2248e129287144c38a44b989f613c427484f71a86413c2238d4089471e2c427871482db14c40b68fbb20d10e7e1cf8cd5094603c48908cf8894712e4004839f19aa01ec676807919c216fc03b8cdb00b20c2417f8597128633f412482350946171437885eb076e435486d8e72928712e4004839f19aa170c2f980dd0c8d12e61cf8cd519ea196c1da44a399b6338467684f105fe0c1427b8d05059e12e425188d7854e2c421cfc009073e33b404082ff01920c24123807f09e213dc46b85c7128633e407c83e70ca233f432483ad0e5612ca4a1c39f19da235c2e3800901020bfc0648309048e250c1f3865f1a9d250e46b8597073e33b42e3800900fe17ac2e384f109ee0eb437884b291af00241cf8ced01020bfc0648309048e33d432b8cf90ca633f446ac5cd0cbd1a5625b842d0455182606480f8873f032407c80090d2a338403e8cdb093213c427b839d0962334c18482f702be0e7c117823719fa18241158cf9042e27740688ada8c13173c32f439f8d2a33841cf81c900110e7e004807d19b6126427884f7073a12c41cf8cfd08a62d121cfc5cf073e33d432f865719f10e7e2e784f109ee0e74004807d0962336c24c8b4519b6126427884f7073a12c4669839f0c122cba34ac0c9001206e417f8309048e08cc2df8cd30132016487c8fc70f52112422987e519e233f41cf90e7220e34121cfc39d19a60c2417b84f109ee0f1c1dd839f19ea33a42e186490d2a197c1158cf9042e29fc3ecc6bd095d) (ReplayFast.packedGroup 6 0x31c2088433010e38743b5901920f603a42a691771a891c16030847b1bea16340258d670b2a018401a80870ed64064877458d88f637d424fc595006a058c04387510ed6083480c9163018d11ee037844d8b42013c3d243f3815a0214037816307e60de432d844d005a00d4019803108761dec2c680c70f32088404b444d8cb60fcc056806f093e11343ff847b06f21c12401c15b1abd1ffe05683f3093e0de43ff87058876013c02587048f331684091444d80de004402c808100f6200c22680871b5a3e9c69e449f8cb60fcc056806f06120bfc0b187991032004402c807b048e200c21988d5018e083411080870ea222bc24f4803900636d240cc7990cb60fcc056806f103211ee4208db500be11ea420c30905fe2354075824688f716d423d48039a861dbc401447b80de0c2417f88d508f6091a40cc7990fff196c056881923ae1ffc02d8087093f1da43258f1b093d206606487ff8ca61ffa3ccc0ad07e60de421d804d009617542c3806f0f32056c3298d6d23a620e46b747ff89f613c427484f7209e03ac71247998022057c40e881f203241241668389010e01740938d5323c6356a093c1271ae11c160af91e48b1b36446af85a3044206dc14381f287e702b41f9858d005a00d4019865b00de058c3bd80c704421ffa2c6c65b0e0a01bc3cc8061010e1dac80c858d08221bb43bd458d80c2021c3b59049203201bc0558163018e083411087f90b1a1ffe82f8d908f3301bc0b18e07086603ac0638d41041a088402d8d93010e1e643fc47c580b603a46a047a588720e6a382c06f0be602fc060804d0096013c055815f0e0a1dac043806100be01746d88d7b23c63742382c06f20921c146af8d910b12068c31382730b3e37fa382d0492032161c1c4858d1ac6049c6c9458d8b0e0dbc03085b3010e42343b49079074e1e943828707199a062c40843f3815a16346f480ab00de058c03085b3211a021c3b587692032412483c83a70ca633443e287a51bf60fcc21c87f9041a031a3d2c5270b0e196c3d2907a8f8b334429380ab009e01346fd8da30b0e451432d87a58806455a3bdc433087237c22c6c06f005a00d4019865307e7058c6fd83f31b45154e0b18d3d1a6a0fce21c83e98442031a0e8c05f002200b423d40ef88720fe2056c009015a01e4077849f001202b403c80ef00de0fcc2c681d107d200bc8e743e98012016404387690c963c6c11a800900ee36220e8c00900b2347c6dc8e35005e3c9a077c0ad01e201bc2f98009015a01dc03c83f307d22cbc0e88e0b1b7236043fe80ef1c7907461f980ad07d2002402c80110aa61ea416681d1010d154e1f980ad07d22cbc03785f3001201dc03c80ef0aa636c46bd90c91c35154e00480ad00ee01e432d8db51afa1ff471643e9958638741e58e0683a300bc2a98d16815b0fcc05681d107d2382a1bfc37f0eab0c1427b87190ce10fa66a08d1b00de0fa48b387690c963c7c6d880090f4a37a21f4c3dd1c0e0edc1eb81351bd907461f9800900b200440e883cb0b661d5403e83e9005e021c846876920f21f1403e877b1a651f16004807d00de114c3bd8d870f4b17cc2e785ec8ef716cc73943e98b660f2c6848d0d07d21da483c8e7287d30fa468b47558b660f2c004805900de0c2417f82470eaa00bc6848d1310061dec3d48d270fca17cc1d380ef092e34ba3aac0850012020c2d983cb00b2057c04387690c9641e41d384910eaa1e9469b47558796002402c80870ed241e432582ff0612091c75587548f4b20647534755879601bc78f88c70be6191c8878e568ddb161c83d41d18012016468f8d45005e0f2404387690c9607446c0807d1b7216fc40041d19a8a347c00483f3010a04a40e8808286ff17cc395864483a30f241bf8e350b9e01640e845ed8392191a0e8c06f005e021c3b490790ff620e471e40ad87e6002402c806f06120bfc801858d010e1dac82480ad03a2072412340ad9c1602b43fc8d9283a3002404281f103a20164801806f07e61634043876920f217b4376855922fe473a376c65f00dd17b6004808503e2074403e8059200601bc1f9858d010e1da483c876b2092007c6cd8d1f1a8a360406a8e4d06fe1fec6fa85931c6a38f43ff8e388b1b0f241db8e0b07ba0f5c80f8e068ab334d47558da2896f114c84643f3810a002404083f303e111361f091da87e70bfc004807b06120204123807f00b20044042806f03e6113446a83f3096e352c3298d44896f0fa43b4864b093e200c8a68e34893f36e43298dc088a30f8409a43f380de0edc09a83f307ae35dc59681551abd11360428009082701ec07c43f39b022cb40aa8d6687df350c6be8d1d1b6a0fa40178099046621021f4c08722ce154a1c2d0230e2904d621684b682671b44167412b82c2058c2bb8579005500e607b80f3007103be2e5864680df04ac0378e2101de33e41f48e0f07e638c42d981331bf204d46cf8595076e05840af83850faa406483c881d1ce6474c6c28e4900e217b46ee4385825603bc67c81331bf204d46cf859500820edc0b090ef1ad6011408f40ef826637e409a8d9f0b2a010409583b7070a1dac80c876920f241240778e0f010a0fec88186b31c8a39242cc86ed0cce45ac34b438581de383c03081331bf204d46cf8041025604de1db808681df04cc6fc81351b3e010409583b701de)) (q (ReplayFast.packedGroup 6 0x413c8af8d86800701bc02e802d012e043c05680030b2e37b409380090042007c02c80870ed61da480c864b025601e46d890d51c2617cc2e186430afe191c2f6822f0c461c140e1412b89e2000c27484fb09ee01bc02e802d012e02b46f681271a36043c0048059010e1dac82480d51b2a1da432584571c2643540ee8db0824f01bc0b1843301d6031c6a0822100b6127c6c94097800604ac70380970256000c037805d024e0e4c0ee8d930b92065401685970be60e946f68377087215fc1bf8622874b1f1424f4393800604ac02e8d510256000c6d8805f024e01bc02e8d930066021c3b4864b21aa384c2f985c301d222aa095c12701d20de4016843b0256017c02d8d3682570bfc1bc802d08760c24123816302c20e9401581930256049c02e806f21ee171c3238392874b049c02e806f21ee0de4016843b06120bfc0b1805900f6091c1d291d7072608840f380c70822373401a80870ed61da480c864b20e200d483d854d0b22070c6e243a58b8e197a1c9c3930caa37c454680350edd0e4e0b18da31bf600cc3a88087041a1dac0639019228d049e0428009082600b40018009074a049c02c801f004201bc02e8597010a346c01780870ed2192c07c80791b62435470985f30b860e4a1d2c0590042381c21d807f00f60fbc6ea41278012021409384130012000c02e806f07da025a093d07700120164001805d00de0f8c68d802f010e1da432580970b86115c03c80771b6235ec41c91011c35025e32a8e128007017404b802f0006400c0f38d16800701bc02e802d012e043c01980350006165c09380011b220ddc21c80e90aa620f422487e31b16368c0ca85c90be60e4e32186230bda15fa093c06f00ba00b404b803502c608840ee80c708721dec6d6883d01d234f2087c033006a058c05683931b2210cc1f4409780c200b402e806f02c60ecc04b810f015a10cc07580c7041a0884043876920f215643a88d3d1d5637ea087c097076601841ce802d00ba043c0ee80e9010e1da483c8559024e12e44ad8eab1c49049e03080870ed640640378163211a0e942db820d018e104421c91451bf5043e074847b073a423425c895b024e36d204bc3b300de01742cb85f3012e188c0618624812f01742e1806f0be60ecc030802d0b2e021418482ff02c60dfc35a80870ed6406432380e9048e424c3aa80c703ba1044219810f228a41ec69a80970a9a45da087c37700c2021c3b4907900de165c2f985c30d6a0e746f8810f211a0e8c4a485bb092217a41418e028eab01bc1d9820d044203d41bb839d00ba02143aa8d35012e11241fb89488eab0184043876b20920e7403790750ea215346f8810f21191ad6010909c86ff170c1bf45ed8e561d521d9c00900de01741d9845700ee01e42e185f300c2021c3b490790c96191c321822f1f0235cc3fd872b1b91115e2e185f306120bfc22b9072896f02648a944578b8617cc2f680088767018404387690c96002402e84b708ae01f435a854d0b6e349c72683b28d6b0184043876920f242341d386b50932361a35ac453093234ca25bc061010e1da483c864b001201e403b847b074e12dc86a84991ae512de03080870ed241e4004807908f60e9c03b864b1b8245e46c3447b8b6e16fc6e04457873a231c8eb8f8087db007c01085970be6170c2bf85eb0c860c1427b86b5229619c20e8d07b202241d2056c3ed23b500b6016805d015a115c0e8847b0efa07846e88de11a7216dc25b43a58ed61da48249079074a15342db90751b451df6008858d81d2002223dc0110012013c2a741d180ba115c2e480110012006403785970be60744849445788f602b40088009002e0064037805d0b2e115c0088009009e36b46d883bf005a37043eb85b7096e34da23dc0ad00220024027805d00de06e402f854f08f61f5c8eb858d0ed2192c86a81c30b7e384a2c6c02d010d11ee0088009002e00642cb84578be6170c2bf81d186fe07421f9c5bf10450dfe41c8754824f017c0dc80870ed2192c83c90d5151a3afc70940ad8022002402e808500de049c0dc80ad00be171c026804b009e00b40378e5310060dfc6aa80870ea21dac3b4820d2032192c8a290d5082244746b6437f809e394c02f802d010e1dac3b490190c9643548a7804d00de15342ca81c31b4608bc00b80190b2e17cc2bf837f03a3188c0628624824f056c02e80110012049c02581e11ab5049e008800900963692056c5c700220024026859702c213c427b815f07ce416c2f581ed0dea0b6c0a484b280bb01741ef805d015a01bc1db87df1bea0f4407a8e1c80bb02b41f9847b1bea00d402e8db9024e382c2c685bf00be021c0e884570ed116361f9805d1b72017c056847b1bea00d4042806f0b1a021c6cd876b0b4608840db901903e60a1c1448d670fa238e2093c3f300ba36e402f80ad08f637d401a806f02c6049c008807b0b1a35140438d9b0ed61da411090190c96031c87c870588221df2093c37907e602b40b08163024e366c0c9804d0055049e056805d07e636e402f847b1bea00d4043876b209240642ca858d0712068c02581171acd01761f980ad02be1c141bc843b024e376402e8afe824f0fcc056847b1bea1c141bc843b009a366c2ca804b1ace020401a80870ed64064824812707111c1623d8df5006a01bc0b18e0b00c21c146cd8221009a) (ReplayFast.packedGroup 6 0x120427e496786a635524b2c96512ce00aa150c531068e3f047dc82a09b930a4c2d382969b8b01fc0a7489f84c2227a38bc50f0c161c5a3adc1ef03ea01cc81741bd8b4640020ddc1bd03761d6a6e0d0ed15b936f629c817e9b731afc1644db59f961eaa6a9c2611aa536c608a8d6c9b5b14e40a2817e9b53174436b4da78ec6216a6bdc78b1af536961a1834514d5368e29d8fd69ae7170c6b94d9f9fba0d826ccc50d1b311fc629687f09b37143418b8d99822a05a2391c33d0e4536562b885770c85364e00c8029023d364631791969b1b0c947e64d8b8b9207d235bc47f0d6e1a1c66d4d898dee1d126c3c6f30e9d1a6e1a385310d36465a6c2c341232136061de8e929ab70d1c6ad4d1f864a347a6bec2610589348e19285131a45343e68784449af7213c38b4d778d220a526b9c5c50e6135c618182249adf171436b4d6d864a3f343c5918a9ad71e5442d85b69acf18d4650415d864a05747e6427f84fe0c3a6b2c84d0ec616426b1c2610d7e0b1a6adc1ff048e3fec064862f1ab62c4223dc1b308f5357e085829a9ab73eec8cb4cd186b233426abc5290fad35563628d53828a0b22155c12d0555354629890689a9f0cd41b04d4b8406089a03cc53b06b601e26a4c26301fe0a4a6a2c3190e25350e36887309a8343b452747238d421c8a69ec1a5045133c6320906299a3190431f8cd0835b1a340d6829880f301e467888329a731c6414c4d378a5a3aea69ac1c7058d34ce467885c854316dc15081749a5f438427184f3088534ae0cc8cd29a4f465c7e28b109a471c547f984449a3f21143c18513088a1c5405585ff21fd347627091549a371c3c101830e9a3317640f94d1782c2098c7e74d138a260c94687816899bf038c66f4d0f9fe61eaa686c51b09f9342e25f8cb09a131a4414b4d058a5e41a2680c33914f2142267ecfc302ed33e62f98226901b0cac181827f044901e60eb880d00f2104a67ac563222933c68c0880d00fa05fa2d5c61f0b55339618182f50612082a670c30305ea0a5266fc0e10055336e132867099b322ec45f857e99ab18345694cd384c600aa668c32b1f9e3fac132857e92b71b3c4ad4ccf809e0ffa105cfeb04160c3a666c339066a285a596c33716592cbe0d281f0965b0cd45894b0d84ca0c3a57fc30f1fd6080c2bf4ac394f241a213dc27b061d20ce29d835b0e611fd634188330fe92a36320857e92b71b242bf48d584064502468c3351fbd233e3b28360918f0ce40bb48af825a05c2455c63f2281227e1a9830e827304e4295817490e3182c8ca4847835a07d2420c1ff1f6916ae1c685aa907315fc36181d5058d1b0e35c86c30afd208e13090b8903306940fa48038e06419a157c3bd055d08e603282388fff0c648e247fb8642471a3f1c3c9221d1f5e1a2916483a316140e847d188b646ca3e3c5311da51f1618e8ea48f4b0cac7ce4799808243323b9c06521f11c1e1ba877288fb0dd423e425f8322097a2f8c7070be107f60c781fc8ea7063c3a946b186421ac22dbc5310b6d0c6e1a0831a888b0c94222477d808245123bdc06d1f01142e28591888edf0f54881403f807e1f423afc5cd22e11d563738f6887e7168c1f943e78b4a0f9a21dc37908750fc61f88fd28e4b01546cc46db868e3f047dc86da8e0b46148328fb08db714c42db81750d3a1aee09484b28d6b140c234853e8d6314448e445ed8a220d847ee91c88b6f0d1c39245af864a144c3c1884502d23e3c3d545918a16045419281688ab3071c859431b8a520c6a2a9c2fd05e2089a284c52b025e05d2278c5250e0614fc83388050c5e3f0485480c902ed08461a882108973100c28484de896f0c0c17981a5044d127e124824d013e3cca23dc32b0f8e0a5222bc3190f811116289816a88671aec36d441386b63cb21f9c04d044206da1f7c427086a13f2157c5b3006a161c15790b709a2131c7988388855f00d440e881b203241e41c484bf0b5d0ab615782eb05590fb602f8f1a87d3412422243e780a60e6a1d9c0410b2a0e221d2c4d709aa131c62e439f8b9a190a1c9c59f21a107462d886e30bb902b637485dc80df10b4311405d80ee0392001c06f06120bfc00181d100ba33540568cf107260e9467685c70766091c1cf844b0cbe33f21cfc00303a20e946768393073e01bc87b82ff00ba0c241d9824719aa338411983e9226a0f9c67443e999aa338411982ff0612091c1cf90f719d2012c1f3ccd909162d0a1d9c00303a21ac41c943a58726074400180ad19e2017466a83c1107a1ac4670439383a2000c0568cf10cb633d2056c1d10159017600181d100b90dfe1bf8e07079a37b21bfc3bb078237c20e8c0890071043e2ca810e812f165402080968257030c311412780da0fca087c04103a102b600180f5073d025e3e882730ebd0176074839e805b01042ca9074800701bc0168003012e01742a780ad23d5025e0428097001201ec07c805d000600b404b800900fe01bc05685970b8e0edc2f584f109ee043c37a84b30759043e1ea8dcc812f000c1db806f0fbe03d47294003805a01bc02e85970612058417f8163012e043c00183790b8e10ec1f3912b048e17ac46a91d7119a00ac02c807f01ea0bfc184824723ae232c4678305010e1dac3b4864b21d6049c86a8d131a6e35cc25b86fd058a2c32093c4fb09e213a427b8d271b82))) (q (q (ReplayFast.packedGroup 6 0x47363298e42882f472420b87090e16374c6e783bd0dc2196c6eb854b0e89105e387870d03260ddc2d4857f0b9637ac8e985830cb6105a8e4c6531bc5105e6ef84171bad049e11a81269d573aac3298d4c9d5741e43258f1f1b863aac6d951c79c1a37dc1df8cf6a38b161c2c28e00a3874384237916ca37f085483a51b988d246ce3058384877b161c1de90b6a33f16d42ee51958c66200a8c9c3230c1a0e12668c70b19a14646292850521b5106e024841aa31f00cc04350998b7e42628c5cf5507763d328c4c84514fd45fe3c18d8ca1eb148c87a918ca0cb149429f90650b6d45f6770917b82b63a028bcc0c30451392e4038783108a111453f80ab1c9544166c6910502e93afe12e8ebea2ef0c6419d88cf8a7e233c40751758d1644da8b8c5c70759450630a9140a2d70c4c1b04ef581a23bd28b3c31d02d1358e16a8d62855f018415748ab840e22aa69bc3451a6d120e18e91be84d709ac241475f80fe1d7a17bc309000617fc17b822a9beb00cc00044f1868e13c224fcdf5093d034e03180d29f4b0cac7d2481780da205a1c2c5050709459626984cd1809455618b91549fc305847f0447b8b3211ea8b1c34510cd314e26184d3099a314a58bc33b066e0cd458b515f86660c3a8adc2f10591455e3588a9ca2ab367c0b551538a46149428f8a64a29f1e0c2c844259fe610928a6c07d21613ede2d7844506063eda83ec33920f9451e403853e99fb33f429f51458baa15fa2fec2090bf944de196871ca1eb43d442d513585f60bc414a41038206047a895c193225544c68b683f8a25f0cec401489f82be227a2f6c3210bd944b618b816aa257065c11351278a06140459d4eb7842a084c75b51258b32167414a48578d421aac61942b190ae0ac2890c4cd0986309a88ec4cd098632b288cc34906961ab288bc32d23621c72884c19322111d9e292876702e54456060802a95ff0cac57f510f88fe1b1c2595109832a07b2883c7830d6140a61aa86c9203d33f6814817485030ce467e427b850209ea830c70b04c24182881c30305ea0a6a87dc4d5099a134c62b50f98a0a140c52350f78a0a140c60b4cd39fd6334c18750f58fd614fa877c56f0ac61a426bbc193033235da875c4d5099a29626bbc57d0ad635da86ec45706323f7a86dc53f205205da868c4d5099a30aa866c2970cce34266e48d08a183130c693c4d5099a32aa284cfb91f8207fc1a88d26857b0d0c284427582be0af40bf411b823609d472050bb868e04b485d4943864a1e0c4228445128602ac82a4e298cfe38a27f7c7d71fde21c285dcde11aa142e67f78714a14b165c800508f8b4e1a4a82dd08f20b62eda847c67d211d427616d81c7000a084284ac5a70d3142462d181b6857b0af418741ad85c206b215ec2bd2121052e0cc8027003e052c1675091820a09b6336826c9e3704b478d4ea586a23a92847c67b175542361898278a117142c646508984ce41ea841c3190e2917462e890828557354435087910f7a0aaa840c33f068e2fea155c25d055541ee16d85588c8b40042f9864499ab182c66a5077865e0c3a839c2db058d41c611285f30b46188a714c31d1c523902053c0a7081d419e88287c4a0bf1afc398505b8cfe32ca82ac5ff0451414e0cd825b209f0c74089904584ea1f1281dce310f9540ce179822a8cdf19bc240826c9caf0d2c1948e56a0470cec7e24e07868e381a80fc269058d40460e383511ab540260e383511ff534ce19d8d328907120c3384dd58682375435581312149400e12e91c29fe30d5c2b985790c8637d27f0c70d04d60c3a7eac5730af2190a7e9cfc11f72349a7e6c3131f0137562948dd4863f0c7c4384fc79c823fcc2854fc59b3e1f127e1c193032a07ba6b3cfa71ace2d8a714c11b1c5103160d380c504513e9e3198631168d19162b186449d7f04c475f4f9d84ce0b227c7c8550f061f127c0c33b06c13da619a833b17f5093e0f7824f03e53d2633386d69a870d546a14f338b8e15fa6d6c3531b593cc60e38211049637461818dd09e5b17a40f94ed386a2071c16b8ed30f2a216c2db91970d3a18bc8cf4ed385ae0d1c2988b1102ea03240948ed304213c6e19f87b91f820aa40b881b90192091a769c3030ab1093e023824e9c9339247224ebf86821aac852831a9d77099c1874ea59f823ee415083031a4d395e0ff8e3110aa1e3c6934e5382260572727c59d0451393632787149c9717fc21f4e498f16213c7f04e458a261f12720c31d0a1a046c0b44e3d8a26046c7254e398f96353a718c3250a261e0c4228e309a4f0d1c6934e358f021f1209cc33f027138c62228ff10e2938b61a090ec84eb1e143db82749af718346bd4e29a01209e2710c5131c3b21343b187c49af7144c1928d7b0889386e026804b0525385e19d90ec951b18fc54641418282104a707c29700a20a52705c531068e05d2588c3471621381e1b08fc31aa1380e1d483fc9bff19cc7a44dfb8c5e03241254df98b3e1892699cd330e4d37463958dd09beb065c0ca82489bdb074c8c78077049537a629b87309bc344dc1544ddda32e0d1c2988fbc9bb3168c3124dd58d561ca26e8c23f058d36462b6862485473ee46c88703067e3f047dc8b11054603241c381f7049904ee0a0813b0055373603e824685470d0429885b7054605d2586c70d161932a62688ca89aab) (ReplayFast.packedGroup 6 0x64c11884170afe33ac2d1836f091233ec4098cb70c0a0e0a118c29f077a341c18583010b9a092467f8231046a0ea459943bd8e1a1c2c6d443898e1601b41e390e72132442c683423186160c04385824919fe08d45b286ab16b107060e08ea7045e08d467791d119fd03ae1cf8127015a00fc37081350dd2340a037c39f015a00fc0758ceb0b5201ba09ac70d0e1210b2037c70f0e12196c32b8cf300de33ea075c39f024e02b401f85b50b0e03ac6818135077a177467783b70ca6471c67f41358dc21b8c683870d0e121c2c3298cff0e8e0b5c42840eb807e16d4093870d0e120a24836908e815b049c315803f01d6192c40d80ad079604d432b87a9059a017c3bb870f0e12471411881d11a5a0e247234231807e03ac325881b015a0f2c85b86e100be049c32986570f520b343bb87e521321244385823108a21b642e582d3239a0fcc69444518e1e1c2404e8d31071308846ec42318e1e1c2c3218f331ca904d6093803f01d61ea4166864b103602b41e584eb00be1ddc32b880b1a5a16e41f98e46815b03ac325881b0f46406401f8127015a04d42c18416815b02b409ac62b238a04d4118803507ae13441c442318dd2380209ac3df233d02b622c80ad09d608c2056c4eb0b6a17c422881351c320edc05645f1a1c20f8432b8e108b07196c70485cd080b194c71340eb807e0f7c07542318b0616147238e2b08a23862075c1270c56049c01f80eb0462207c166882100be00fc075881f059a206c83c90d51e3e16d441d829f07da08bc6fe8d3f080a43246bc807723a237bc84c849120ae021c0188d60880b37f4387870b239e3812118d1c500be43542da883b053e0fb411786570bba1b842f881d10c7200d41b783ed04aa08c402f90d50b6a20ec0c691730ed60b3480c86ed080a1a9a31cc70d0e1638144288dfc8be31c2c3248e50880b1c24385867f0cf619dc2b084050be221543918c4305ba2ef2315c70d0e120a2437c908e89d716a4386870905121a62075c05f007e435407584eb0cb6389a2dcc5a90e1e1c2414481a51c8e34b421c862a89d713ac01f442d8512423a075c03f1e3e017c86a842d103e0b343bb80eb09d70fb4117870b0c9103ae6a680eb1a5110b602f90d5082e16a41bb803f024e079c1cf870f09f21c3418684ef09ce1c240c9865709d6172c2e88e431c2a10b4315880b165e3944377908e89d7195c02f90d5082e16e42e684ea8b73105c2eb84511c8513ae20b83ed045e1c2c32485d6807f049c0f3839f032633dc6dd803f0dbe16e431c837700aa105c2d685cd0b96383471f87fd1b06378c3d488011a8e35a427546398b721b7c09381e7073e33dc6dd805f0e1e0c2c180870b1bee00d43b882471a8e19342d686388ee303c440b44eb80be1c3c3858d191c7e16f40e1883b045e19342e68e0d09d61f9c3b8917289d713ac84c4d198e1e1c3438585cb10a2193414f822f037d16e640b86df024e079c1cf8cf71b76017c71b90d50f520b342dc8df7104300d48b945b99b76017c71b90d50f520b343bb8d21009a1f942dc819306ee16a40918e0d1042114c7398d471b0635a47934817824e079c70f8817107b195471b4817824e079c1cf8e1f0dbe00fc6dd883d102e17347f1841707fd205e0f3839f1c1a346420b8f33102e38fa68cc1e71c1a16fc1cf8cf700be064c2b885cb1c7e1ff46c1881700aa35a48b98d190ed113ae248829f09d535a603b802f006234848568d68902f38342df8cf71c3e017c3858df707f200d48b988170ed2319c325907910761aac84c483d9b761c3c18583010e16091c6a3864d107a173470646df824e079c1cf8cf70dbe0f546fb51c78e1e0c2c180870b0b9a3f8c123864c8dbf0edc870403f824e079c01f8d8303ce0e7c0ac8cf6807f049c16d82e103ce36ec1cf8cf723aa37dc01a86df07aa45cc1bc839f19ee017c387870d03261dac3b490190c96435471b85cd0afe00fc0d790af1ad11b7e67b8df7006a36ec70691c71e4e16fc01a805f0e1645cc3b4864b20f2070c84c822f09221b7c3598e3e9e4f36ec02f8f271c6d475639286f31b7647547068e3f23b6348401787e2a3b74754706805506ee064c07a8e1f078a20f46a38077013e00ac07f8d6900621f8a8eac4170b9a38dc8ea8d210442194471951d5882e173471b830b05f202ac11584510caa387a799c70d0e161b5436b8491053e214c84c4d9786f2174268cc64b20f23a9c0e18d97074d049e1cf81271b9e105c68c8dd30b8e07ca68cc1271b9e105c1cf8ce7073a34646ed85c50b8637ac8ea87a91bc71f943594127873e07cc1cf8ce71e66374c1df8dab06160c0438581930b3a476c2f085c30492378c11a812723bf18c459b51db9b561c3c185870d06021c2c2bf91db0492378c11a81270c62239a8edc70b1b293cce387870d03260de468c8ddb0b3a3cca68cc39f1a3141b6370906ca3af475c67583c91bdd475e1dd83d519dd47566d58de323aa43526ebc3c71ba50e7e1cf81e523ae0f6407b8dd6a3b31b9c6f551d783ca07a46ed51d18e1e1c2c8e8439f83ca07a41cf8ddaa3ab374c0368daa873f03b40ed81e5073e192c6d58f1f1a7547462e6864c873f206c0f281e9073e376a01fc70f0e1a064c20b857f1bee169c01f8e3aa39f172c32644178e1e1c340c983770b5215fa1cfc4170e1e1c2c329839f1bc5)) (q (ReplayFast.packedGroup 6 0xddc2a5802e88a3151c2a184fc803303f41bc8377003200a4228846f079a0f647b6848783d63d2a237c02906f20ddc7b583d31f0a07ac7aa445181fa00a41bb83c107760f1c7ba83f383d63d32014c02906f20ddc1f9444387ae360220ac5ff0829109629c818687e70fcc74283c11d0d0fce1e683bb1d2500a61ea83f2803300640148998882f12346c6440784c20cac8c1436d884a1ac2014c4d301f900960c781910eb1006607e84c9082e3f1c22c87110aee15c42b48029004200642bd802511ee03d4004836d12ca146c4bf8403080e17fc3098cd9045243fc00588df1fae110c3c0859088873f047dc87571a6e222429d89c4880f144c2038a7e86db03dc07880f508b203f438885770ae215a41bc857b06ee25fc1b68cd90c4a18343fb8e8b1ede3b2c42583cb08a620ac32e436d92fe15c42bb845901fa0de41bb87ad034a34f446f8647128617fc31a8f71105219741e58e8c81fb03f41b6842d082e2662216c45108de03f4192841712c210b43e58185030624b44328882882b359453f43a1864e098416885ae86db17c4289836d082a0e842288377100e1e0c422844514fe02ac2ff843188e210fa20ac0fd082a201c216c783108a111420e8a7e882b17c4289836d8a7e1484341851d06d90e862f88513082a193429f851d0741105607e8807091625821d0c37906fa14fc28f852312c61f644b840fd81fa0e842f88639082a266207ec0fd08e211421d0c42d086217c428983a106da14fc8a78806885b17c4289851d074214fc40387830b220dec1bb851d0be2144c27083a10a7e201c4228a7f0bfe1e0c22280ab0886105626e8960874303f42f886390c56114207ec4310be218e4228837906ee0df47b580fd07ea1bc47be8497136212bc29b89c51b2a25fc3188f7881fb17c41bb84310a2603f421684e106da392c29f436d86f20df428f85210a4625ec3ec898a81fb0de42f883771ed637c46f986390a261c44380836d0a363f5c28e853f100a201c3c188451b1a11143d58a7f006e162c2c380af0c0a10543e180fd0cc6124c243870708fa25dc42f856107421d72218c5f10c720c9428985f7086211143c1878b100e213c29f852113061f044bb4431815610c42f886390bee1c442b4857b06ee19dc34a85f30d2216d44bb45f38be218e42fb8431015619dc34a8377064a144c290853f100e211453f87c10be51a56289837712d2260c21f85210bfe14fc80a8a7e8cef17c431c84dd0bed10c62f886390bee11442188695015611c426e87110a3619da34ac5f10c7217dc28984450f06201c29f85210d0713544c144dd864a144c8dc88710c16137420344318be2144c38885770ad217fc53f86230e8a2134218870b0fd614fc28e85250a423f5c0af887c8cef0dec1bb84430c9b25a426589608c73152c1bb8df31be216c22fbc5f108a217dc315c97f064a144c014802100320094238913b12c917de4dd87110ad215ec1bb89990d2216d633d8f7a88df11bc2da45f18be211422f9c5ff087e25822f8c4590ba30ddc1bc85b9812a0fda2dac515085916c62a285491fad161e2c889608b0b130c26689928b07133426a899e89d7118c234895c891f13544a9445188a22544266894c891b3fcc53f448b8f0621146c6848f0f5511464a68325030a060c48e88750672367c2c8442f8ce6042c689442d86f60ddc8da843d0bfe10660558d22882f12242458d1287e70de41bb83db07923daa021c043199d0f9e2f985f704990f9637885ea877b0184019848c873f0c8c30685050e290e2620c83e4870711a42318c44861b1b042574287900e3ec2118ce731ae907061928fdf14fd04d66d38d36824f196c71941238cb238ca075c70f06160c0438586430c92173c12340ad8e121c2c3a2406f8e1a1c2c2e982b50dad00fe384870b06d6152c3a540318c6a18cc628402f805e0f341dd8e08805f37bc1e08df2801b1a0c417883110221de400680b6801700bc00581d91ba6064c005803f0b461754387870b00de002c0ee803080df195c32986431c8500fe387870d06f24512017c00b03b20e7c673800b03ba00bc018c1d91bb500be005802f0e1e1c342d48377212607648e4402f801607641578dce80170e7c093803f0016338c0178daf00620abc6d9403186f21c3c27c830d09de139c0c980311b9617442d1806e80630f5c2c380350e1a1c242d886e723a63bec40e8d5920320a1c86790951b8d00be005803f082e00bc6d985cd015900be005803f005e196c6db402f801600fc1cf8ce307960e7420b80eb005e00c468a8d59085e0f9c6e3880b103641e43598dcb0b9603c475540eb801600fc1cf8ce3082e1f8c6e585cb015b194c6e1406f8cae36fa005c03f073e02b40058cef078e02b41cf803f00de206c325800b19de01b486a8cff0ef608bc07585cb1a0e432466e85b51e3e335c0e0829f20f21eec84c40eb8e1e1c2c326400b81d602b41cf803f00de206c32585b50e1e1c340c98379024604d42e691d1082e15fc1178ceb0b4e070c00584891a0504d6056839f19fe194c01f4123815a0e7c093803f026a0b841db830b05f20f4c1ec8ceb19e616a409186950e4904d61cf803f0b6a02b4093806f1036192c0e0829f01d641e440e81351a0616141c48cef04620edc1e990e119d508c6681829f077a341c330837920320634387870d0e12) (q (ReplayFast.packedGroup 6 0x39e07380ea824f15c409386570cb2387a037ce2f00de36da093c1271c45160e10b8d108aef15dc31a863116b915de64d8633168900c601891df165515c6384870b0dfa0dac3a345698e1a1c2c2e286d48a9f1c343858d6e8a8f00641158227013e40e2275c34f1bd1132e18182f50525121e00c80bb22290dde8908376810f00642d191ec806b00d43578086876b005485e438388d60e0a1bec01920522a321bcc0df030d0dde61484bf18610d9e2668aec85cf34dc7dd875685831f2443240fd88420082014c0df06ae409a00cc0fd0a8e00642438582803303f400c854700520df20a9c35706cd00a600c81870a8e141c0af81530e120b0429180290a323f5c29c8584858313344d6415386f2151a014c4eb225e14fc40387830c62366c4bb4021862e3e0200cc4cb0ae206142a3818102a616e429f88051f7200a401080190d82224c3eb84f10dd100862658571030a151c0c081530b7214fc402901b1f7200a401087090c720b0444c88790fae219c85480c90ad221f2160c4cb0ae206142a3818102a616e429f88051f723f04160854f0fae1d5c4c542c1899615c40c285470302054c2dc853f100e1e0c4028fc100520ca4010834b215207fc1bd84f101921d9c0bb9069090604a41738919120205a41bb82c102aa03b41da454f9f72239c2d8854e82a71cdc0c281528ae306142838546899700a40c2854709d618e426545698c623d9a158c25d0561123e1a4837688ef0b4482c44758a461f5a22fc34523290dee1a58ffa845b04b42234029830a151c116802906f60614266854686f722d44a6847112c21a9c4bb4379899a11d21bbc2d1227d08b6116837b08be0de41bb80f307ed117e01481850a8e00644aa84d50e82254a1bdc37b06ee10f4247843e85c70c846cc422d830a151c2e8845f0aee17442b88569045a0b8c2f5422d88ee08b47ad45778aee15a4313847700420fea23bc4770cae1b7a23bc5d10ae215a423b87410bd51b7e01086511f2d0fee7cd86531f290f7618583fa87870f0c1ee8e848b6318cc31888d88b0f037c6d6454fa32e458c393445f88be2574232894888bf116c22f89448a370d0440144dda172465a265c0190a9d123e2bb85690b62189a23bc4dd118a183c4b643fb8016089a010c5770ae2190c01080fd02a7151c24386de80430084247802902a611c431c83fa82a703f42a3848f01ea03dc07885770ae2191c1ac848708ee4774265848f01fa11dc0108153124a095c45844cb865e07fc11281dd048d054e24780f723ba176407e85470a0e11643178fb1100e20243c1882b0cba17fc28d81530995146e190821702d5132e07e85471186132c45a4153865e054a010c021091e00a400c86ef08e225520a9c48f0aee15c407a8586804303f42478d950dde146c38580210e5a054c7eb46ef8e6e3652360c01913a116e629185251131123e1bc83770b72365401480fd0a8e121c24746a78c1e1fea2d8c5190c4913fe2348802890f1bbc0c084ff0e66121a27fc6ef0d4e13fc39986c10b623ec23d4c31910e11de640787650eef0c5c6a747718626353a391c78309051bbe39d90848ddb46ac3e246e9803223921e5c3cb1d0d1b9e88388068dc7116c29f46a782be1a9a36fc4d50dbd16c640387830b623eba36fc01913911b0600c89868d67405c24146ab84ba413a353c70b1b45108e22e84228a8f1a9c2a38933062e364c35989c506760d8435587cb11ee1e0c72089988d67006439989c08d571aac2b485770a8e24cc12a825711be22fc0d2832b03fe0a641138fdb0d1604aa355c2e111ee0b6c487854712660cd418b8fc50a1a26622a3c5470d4f26ec26889988d2b3f2c432468386b23fea2fbc3270bed19de345832d052d193613083551b71151e3a085468c730dec1bb86210186403a315c4b70f49184e7ee81688bef098416882968be70c646a745f1862e41fa2dac2e1034a0a622d8c019022a26922c3cfe90c8d153e231898688eb00644d2442d86aa358a1bec4cd125903f607e873f06f90dfe18e902286fb0dfc2b8856906f20ddc2f584750b7103f607e870b00420df407e837f0ae215a41bc83770e7216e42f540fd81fa00a42a785770ae2190c216896d130e274422e86311c4e38942d840fd8052153c07e85690aee18941bb851506f6030c21e454f8aee15a42a784730c45153e010854f06fb054c1be454f80160c2c17c818508ea089c1fdc91d04ae22a21bfc37906ee0dfc8f083fa86ff00a41bf858706fa1c242a745878042054a2bdc533095d0dfe014837f12b21cd42a7c42d12a90dfe4a485770ae21c7c318864306fe16c4713865b1c6d0dfe1bc815f1c4a0dfc70944dd8c16183445644c98a6612c2243c019127911be1a59086805300a41bc837708de121c1e084c909ba07ac8c54487899211bc014837906ee121c26e446f87760f34264846e8a8f00644e045438b1e46fa26ec37906ee13747b683d91ed513761e383c11ee9132607b802889270d54798448d87920f7c1ea8f6c88a30eec1e38e888053133c01484d3133100a61bb837923ae00a422883bb079233a41be448b87a63a52228c02906ee0de48eb845119da0df2228c02906ee0de48eb854f06fb0dec1be8450888f149419f8cfc86ff25644a488750892111c6ee40fd8a2a46d200cc0fd00320de41bb848b0b62152c1bf448b86f2) (ReplayFast.packedGroup 6 0xe2091c88b0cfa21a201cc0390ede20a40c28027002e04742b5857d0e121a4c1b58123106323e426a88f290530dac01c8fc30bd200ba3b7c03905f21dbc414482f852a10bc149482985f21c241b58d768edf005c013819903260b7c3b748218ad615f434b403990420da40cb801f033200e4187482186d6442240dc67b138e23ec33f89a08cf7206c475867b11f1207e06f8246903719f4340899a902f144c40ace1d14fd204e310832f225520364a18e3890130ce419d8894900314343fec3350fad1fee0ca819906a6051436282ce8fab1f5428547e58fca04543f287f9822623aa3f2c18503061f9439f88eb1252060c3fc888f0b661ce444a47f993420ce42d847e58e7e1ce428687e511d2174447e47e5863a39047e387831272223c3e588648fbf1f7c3f28eed07a23ba23f2c3bf078a3baa3efce611cbe0ee473147d99a02263a3ebc31d1f891f56427876522d51eee39c81868f5b005c013819903261dbe08f82928edb1494298852f19411d9e22e8f668e5b171c81046df838e4162182c16102c600ac2c691c0821f0c9c36f810f060a460a21ec24d087a091a087d0070dbe1cb408782211a71043e1a5810f096e3f3a396c34b021e3f3c25b900701861b7c80382210532167c1a5862301d20f9a377c32508c60e1236fc1ff021e0c9c1a586df101a0bdc18746df821e012c1a58d17023d0c1e2288e84821f0c9c0c286df060e002c14a870f06161c3438486910dee043c1ee812b0449043e183800b0526042c14a870f0e1237e4377810f01e607d2377c6730e12344c374caf7099a2baa36fc30700160a54384870b0d1a1d12361ca7902e91b063c18d9a8d5f081c8a04699890204f4259466d8d9a1b1c0934645867618e686286279f6600822eec1ff0bb9184e0ff90270bbb091c7f480870449174618b8613004116e6085917e8b670cec2d8c3130a263f122cacfc10ead162677a87568b0b0c5c6cf8d988adf086c10f830e8adb17143368126880b15b416a82610ade158c2024583809e11341cd85a50e39006600c8afe8aff006488b4571803234aa2b4c01919a504ee00c813a8a9f006454644f98032337a277c01919a1082e00c820a89cf0064672449f8032256a24dc019093d10ce00c8432887b00648f64405803220e21f8c0190d850fa600c91bc872b00648d842b180324582157c019213d08c600c9092824f00642bf402b803200aa07fc075106d01be824916e806b01241ca402f80de40c401a8127006a1c3407f802f0b4a1c24005830705f245741498698805f00640178589006a01bc1f480ff07e206540dc85d900161c3c38682f909de1c2c18384f5052a08c42d0857f0b5a174c2ee84af0dfe206c62f8c67171a41e429481cf1ba639cc5e9849706820ac2118c0351bbe002c18382f9006a0a54017858900de0fa407f83f10462374c09185b3216e014c40d90791ce642bc6ba423180160c1c17c8035052a0fc411883dd151508c61f887090c1a2e3a07fc3f100de00bc01a8405024e373c1f48dd30b66162415790b71df6339c40e881b1aba03fc83c823087d31c34277870b09ea1b8440a91d881ff03fc02283e8880b40c403743f1806a00bc03790311bad0fb618c88d11a890e2618c88d10f550c064268763090507463b28d4e824f002c6c7406f805e176401a800b03dd00be037802f0e1a00d438781d10032442409341d18e121c2c3a381850e89048e0058d8f1bce09cc6ae40eb8b2e1892017c06f03c600ba073cc6917223f1c62d402f806a048c17c83010e121c2c18380e7058e1a7437887a10ad205140e8854b0712434c075859b224a032401783d70f8e31a46338db118b50f5e51c89fb1f8e28ca1c4c1d10a96048c01a80e7060e0c0416386f10ad204fc0a287a10b8a01c418582f9001603cc112870f09f2139c384870b049203b41c4856b0c4a11041f8802f10e6255c46682e7128d0e2600c830b09f202a417c800b044a00d4387870d0e120c1c015857f0092165c892802f021e2a2c5648e49158d0746091803501ce0c1c18082c70de202b2073c4ef09ea039c0e8838921564524257818102990e260e887090e1606143a341d1803201c4387870d0712177c2f2818303a215fa1c4c70f0e1a1c24385801900e2177c2f2874b0afe06040e8c0270291048e01a84ef06020c1c27a81230de2039c2b482c5206212c2091c1e301da13bc27a84b3006a048a093c5df223d048e1808307058a35d41858301048e37ac69d8dab093608cc46b40e78de2153a037c0351bb500fe02f918e806b00fc2b8803500de039c0918e1e81cf01bc32d80e6821f002c08785831b41043e10a82131a49039e32b8e2280df01bc38787090b421892037c00b06160be411287df07b900d62b8800b00de367470f8df70b2a00d410680e719ee0f443a883bd00be38348188dba81cf0c2c17c800b00b703cc11240358ae201bc6fb8e1f079a15c40378df71c3e049c41e8e1f001636741c48d210e1e1c2438586450c5237e42088e3b01ce122467b81f1006a091402d8d4680df049c32d84051be6002c000870f0e121c2c21e8cf307ae043c10686290c8a37e4208822f1c561df43ea90190c9620741f681d11c5e1bcc037410f87ae002c00080410e1e1c2408787f908221e7431187db0b3e1dbc715443d81ce002c18584f905f2139c384843d0ed9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f444c24027832e064c1948225015644ac2ff8d22802f007c0cb8193002e44ac7da832f004e064c895832f1272065c7da81331f8e24a200bc139003e065c0c985ff032a0c541788333044a02ac00b881304aa14a446943158bfe000c0cb8199002e04ae3849076802f04ac195813304aa005c47188db060229fa111c5ff038106562ff8139003e065405582231a4624e2111c2230bfe000c0cb81990e12204c187891f066614442b9886d03060c54497831b09fe24fa2b9c19703321c241878333119205bc0c385790e6a15ca2bcc8c901a224820cac5ff003e065c0c98225065e0cac49c881711d104e609c801f032a065c0c985790652162e2c5846e8af3064c41e8645127215e431c878b123e213c061905514fd1916436819703321c24197912b0bfe000c187835106b2240c49f818702da1cfc49a4639864a15e43c5884f10e115e62898197032611143e280ab1fb223a209cc01f0326065418b8639067215e443287c90f963f043c189430c8a04e47d681571f5d19160cb819903261c241978813225608942ff80ab000614a4187835912dd18e641e81970332064c31c8709065e204c895822510ee17fc05585110006457c8aa4639832620f400b888f110a250c28988071f6221ea2dcc359061d162e07482248afb0c5c40645798e3621922b5c3171a0104ae2bc856b032e064c112812b225515ce436893f0a623ef48cc45298a224552260c8070d690a2e14582e489770d44167431b919218cc49f4189862e14440b4414b8c661a6a09cc017137904ce01388e8824706640c9832b0525009e00b81231062048c00b8133004e26f2099c81b062e141c0c481331c520bac7e24133862e2684349838910fe0cec19a89a9120a1304099898e82470c5c09185070272268447d84bb136a19ec7e241398272133447541399f8e141c3eb8339066a21fc48284c30ff6263a091c017137a23cc013cfc71329005e0918017004e191409c857d032a06640c9814b0a5215cc17882c70da20c6a2b9c1930ae6095c4514573862e0cd46a78573071115f632280270c7104e632280270c72191400b8138804f1f9400b87ad06560bc41af87390b15005e00b82e10fc9005e32286390c8a15ac00b80270afa06640c9811f0d2216e414d46458246191433dc33906760cd444789cd0266244a322c585134116e61958257118236c44594189938e23e47e3899a82730cac29441238b7204e40c181890a260c5c322884f0e26048c19c8d011f8a23ba322c3170eca1e2c4328d8d022621a20c4c1970326191422280ab1fb20622322c78b109e29fc2ff819703263ed40c4c189067220e20c4c31706c21f2c42281891a0220e231cc67b0ff2344a09cc739027116e64da83171a0216e22f7c2d30dbd16e60c1888e8b1706540cb876f1faa09222b9c6730f9616e414c45298332064c41741898fee22da0a5c33b062e144c0a5413982721f9417081390fca1eb4195801e82970e246ff85d082730c5c0c481390efe0cec0a58861138e26cc29485850b6600840e083890f92162c7dc8727231a17bc35486a50fe9052e3bf833b029618e44da414b8efe0cec2be85730daa0c5c0ca81990326144c32283890ba219cc33e810b11de0a6c178818302951dfe4e6831b93960c5c18d87cb10ca1e7a18dc8450efe26a209cc31b136e24543bb87c91f8204e43cfc18311290c6e19d80210f923ee418d90c512121e7c4bc431b93660c6c488471b8f923f047dc887c8d2b0c6443246938a0a0c6434a87d286231f541758e3c80731494834401f862220a401c801f107624d441082d31222266c27bc3350b090e266da8360803f0c443398829007215ac2be86e1003e1a4c169838909ee24e43d5890310863f04834852f124113de18b833906c21f243e58fc1108a19cc3d5891320d214bc4c243898712219c4364389862e0e240c184f68713223c1c4886a89ef21e46a787cb108a1eac26a89bc862b057c41b401f8dc20c44414856b0afa007c1698696803f007c439885f10c60c5c2c287d910fd007e01c885f10520c4437081870a6621cc3848573032a007c013857d0e361cd4404887505a6052436b84b309ee3fac1ae831706c21f243e58fc11f721e0c441887d0629220e6cd89a890fb2c446fd919690eb0c44370882090e700e4439485f8072060c42f8311030621d40af8709032e066443c8353202521e626a890a90eb1ddc3e587831b3613544ca4311862221e443a8183107a22ec12888da82670d4c0ca8199028a04ca43cc4d5062221d441d88c1107a0944470486386720cd44354311862221d441cc25710c50c566cd887e862321d441d831104ae2302188c87510520c541698017004e06640c9811f05360c4443287c90f963f043c18d9b120a41a42978972862b00e40c3887510760c543fc84d709a220e44a5809510ca1f2c3c187c91f820ce42f68165015605a426c850d12be11cc304817690eb20ec01c893510e7134449448678306217e26a892e907b06540cb8357103d20ee41d882905c21f9401c8186862b0c4c18a88a0907720ec399883c90a303b40f8483d80723fc43b7483b90520b840af87e500720cc441b874a9073230426888b2906f1c2c1ad8fea8ff304543fc4829a21200e40ca81970ede03b4123824b06b23f523b7c76f113a095c464476f84a60954452403986c6) (ReplayFast.packedGroup 6 0x4172007c33b06722992003c007001d0636003818c8ebb001c3ae4561800e1582408c0071021206e19c833713dd204e2978721867e04b408a91048c770cf47e445bb8c761c842dd8454901b206459782d300f11fb668b8fd1029d1eb620f8ba08e5f135464b46e785ba20622fbc52f1929157e2668a548abb04a434e848f1609156e247914d0615155e297863501a21d5c3c987668aa310bc14a450f83fe4024108862f01921d9a26fc10500fa053a25ec2df021d116e22d863d225d107e2318631225d0dd623191928197018c065816b8f0621140b543738686118c068919082d7001c19285131b1a05ac43880fb006e448a1b8c6e70d690b063c788550b6e382c34e8129091d001e160881b000d0b061b88373058226aa1b8c375000e141c20f86bd106618bc160837112e9107e410800686eb17dc0c38373000e1fb440d4373800e206c0038507099a107c3c587c506e60dd41a38341110220844768907028a1b142474375800e141c266872f12e90dce0038827000e0dd41b991bb0a1d107e003850706ea0dcc381852309bd0b0626680078bee001c4e18997102617dc1608931062e001c4e1870306ea0dcc28687ac87db0b4408742c18bee265c2fb850d05821e0426889b90b221d044df42c18bee001c4e1841f1019001e2fb8007137e0b0439989b8858317dc4cb82c1097a26ba1b7c33922a90b062fb83ed110e001c4df873712620dbc46e82c1066a161c48643ed8bee001c4df873712620c5c19c88650f961e0c4cb850d1c82455447a80ab07d9149e23f8cda87db17dc12b8255117a401c46e436f866e0b062fb8585132d003612e8e28800f17dc41885f7137225f416088390a4e26bc003890d028a0bf447a8fc7132d001e2fb88371262144c388855f0aba001c2ab85510ab60cd41b787d704ae16141f6800d22a920e62fb85130e020dd41b987c30f0216444cb42c18bee221c4be85f7106e24c419285130e020dd41b9852f058120de2fb88370e7626e241bc5f7106313444cb480d8302221a1b7c5f7126226fc406836e883f0dd41b98703083d20be29c83e902fd20a61018201075d0dc62318370904f13344954821899a130c4c8481b899a13544ce47ed899a1cec4d543719f621fb41b84421884217ca409c52d12f9203622e897c90130d6c3688d5286e30dc41b9852108a91fee06d80d70055112e8cb844b16211fe66b985ea8fbb14443eb47ad8f861e046cc441f8a621f0a1b7c36f06e6107a397c70306ea0dcc296872e8d831b0483e45f78fba1eb42fb8183112e0cec3fc47dd8bee060c39a88910fba1ce444647f98b0a2202287c7cb0041107e18c850f083d1b0636087ca8feb09844b3441f8c16107a3eecdb111011ebe22e87f08f5b06142fb818310dd17de3d787ad0bee1cd43ee47af8bee1cd419c87ad0b0a26aa3d6c5f70e861ebc49191850a621c0c42a87ad0a1a24aa3d7c7e5068e1eba3f2c62723091d863b084548f5f16144ba45f78bee1ebc0c2893a8f5f17dc3f289cf068e1eba3f2c5f70e7a24ec19c87af8b0a268a2fbc7f50fca1fd42fb47138f921a522fbc70106ea0dcc28983250f861ebc3c087c910861e3c6c68d990f8a1c4c83486730bee219449545f78216055c70588ff0bee245a3fac70106ea0dcc39c8513064a1fd4160852f12ea36c44c047f58e721cf449b8db112550b063e182c08e5f1cbc87647e58a5e14c44c447dd830a25023ecc60b14fd1f5619390968fa7135461047d1996a332c7e38bb88f5b0dcc1ba87ae8f3f0c4c089877f9b3e05921c2c32507091dbe30a81268e37145c38e46dfa0b62ed46588681198d0ece03683bb21ce437c1d946a986a20b5c8d045c581be092a1f2c45d1c2e18c441341bf846601940df40e18b8a0f9200bc01701c111ee00b847a8adf005c2b74133802e04ca336c0170cd9101600b84048a8f005c2a34487802e121a1bec01706f915fe00b857e8d4b005c6cb413b802e04ea2a7c0170a9d13e600b84f8893f005c24f4433802e10ca1f8c01707e11a6600b87dc87d3005c1f44395802e0e52158c0170561049e00b81268057005c015406980d24402349c533204919ee35e88328ce3182c0e0464d86564182322c3570255038e0d8857081c3038c070802b0276422231cc1f3008e07ba309c2bf05720c3a007c0630132003a2cac2672335034e06987968af319cc6874573802a00440a7456f82c20ac417b456d8a4634ca27fc6b31f61139e0ff821084633fd4118447b86a207fc12381d30e120cbc23d82b102c23aea23dc32f0e120d440ff82f720ba184a23bc3170f921f2c7e087831f5a055c0b4445186a20c0c134843c88870d546e843dd801615ba1e7c3c908a10cce1e784428637017c86a4199833215b218ac5390d310c2e1a4847685fb0b54326413985fa04e2155c2f907b906ee30c88d4831b06340dd427b8626400a0cbc33f055506562cb847a8327002c13d41398616139a099c53720c61abc336412384d219c2013c5951009007e19786211e29005e00f81970332005c194912b0bfe000c01383630255009e0138329225617fc0cb8193044a02ac691819703260ca411280ab018625ac288813302ce042c16e8122804f009c47d831d032e064c19482250156030c4b5851102d604ce3c387e9032e064c1948225018625ac055912b0bfe04cc0c289bc8267)) (q (ReplayFast.packedGroup 6 0x237629284d511b900c605788ed121202bc87d88ed0e7600c42698b368063140c292853f100a3ee40189196921f1f645b349098302134c4f348ed815e43ec39d850311da117c48748ed8a060d0c44480d111da2422487c181121b134c51d490989a6314218fca71063e282a481c7d914e122a603e8148846b03b44548237046a3b0a47fc60b0c1e278a0d0c4d3034123b61a288030063134c01841b5856219fc115822904060abc0da8126896312c4257489b88d2226a451c39519b5226e05787411146226c471c4d50a061e2429f88051f72238c47689f3232e2d92476c50308be29bc2ab8ca491c7238c45e8b490e0a2d92471c45f0c6a3292467c5210dc522f64f5863113ed22a67a282331da1228e39b80ae9137060405744778a0e11da371c5030dc50a3632c88bc84f30c7413c427f851a09fa1bac52106e91f561a487d48d870ce445445ef86a217ba202c35108090e2618b8388860b0ce436142ff85fe0c12441c4d514891c1e8b58b8f0be62daa31bc33706760ce44fb45f1862e34ca057c6370be202bc59c83370b0a31aa057c463015d198e3eb8ba88c6f11a40574605822644122f8c0af08c611a460745e38d622af22ddc60b210516561738c6a8ac303ec003445ba37214844f5425f834a250a057c0af210907f613180bf023d02be05788ff099a2cea0a2c4cd18d502be47685e30922228c057814511c6140c29086e3100e21143c1880520363ee420186b11f5e366c5428a831136043489790f5237616ec84186370cca1c1c2b04145828a09442668ad8828b140c22d825106cd02be45185030be2243428185210dc6203c3b28807108a1e0c4028403041a124418b8faf225a366c3e2810b021a02bc4678701210635142f987c30c0a198c38381fd04be0e1c0108b17161205146d6859501b6220a467c02116cd17c62f883370a060c5c3388ca70a46233a480c32b106d238e53d836d1695228e4518255114b13345a148a38a06148437188052036238c4078765100e1e0c2f889008bc7240c47688a30bc62ce429085070a7e203c3b288a48bc70cdc283890f0a0e148429f8805100e3ee43c18d370bc63eba451c503120623b448488a3121d24462668b9e921f243c29185851925243e18b88ce921b2d3407ec52301fa14fa484c503120623b429086e3100e203c3c187650be22422485cd9b0f8a2c0a2f8c5030a421b8c40787650be124260108d9b16ad241e26a8c6e9207240c39988ed04aa13545a4490392061ccc4768255120b135459f490391da23fc28185210dc6201480d88e3101e1d94403878312031ddc6cd8b0e91ff0954476c8ed11f5220e4228a7f0bfe250c158832b0362220a47dc4cd183523b647688fb11fb133460848fba1ee23e626685210dc6201c42287d9185923de6108c231b62306a47acc17182a36c460848f386b602fc05c80e9105d238e29c8d431b5a18bc47148ef8a7a1d3a476c8ed0a0e2c6c22f8c190e66135460a48eda1a21ccc4768b27163a140c32486310a3623cc58548eda1a21ccc28188ed11dd23ce0a28dad01e203b478781591d3d23be22f8c2491db434439985210a061b8c4028fb91a6e23ae2668c2e8c2304545bd45618c221582471c0c911c523a63fd887a8bfb10342fe46f38de6444a473c6310a3520de422883691cb0c948dc48379ffe20da464c6c51191237e46f864691c714847b348e189aa133463c48df840633e246ed069162901de03b902c91b7064c11248d98da20c2a46bc4cd17d923562cb8e4e89c3138486c48d38606042415748d1881a02a2446c65f1119233629b8d4291931b443a248c5840202a2446c88d0c8d230e3658126824711fc09144b183ae12c2460c1a510d9020e1d5808289eb08ac45a862284eb09d427a84ae917f04fc2ca41238d96048a449c1f3112607b22a3c2af0a8d1e661ea879884db0c3c27a826d09650c3627184e106190fee1fd88bd8ca2195c7cb48bb82c24102177c2ef045122de0d28ce11fb522d611585a30449186641086188cdf3f8430c44f589ea19bc187427984ba044c13c48b187be0f4c7434027804e3ec233bc68b116219da1fac3f500920ff2459c2610d8a0d4416a913f052e22c6707906a915b14dc30b861d09de19b4831489d8e562272454c33b066a2872452c0211681228e19d83371699178e08a8c7c8b5706cc34685e30b55228628c857e913b06ec33648998a9e04ca44bc6d1059522566978228912716742f5464583fe1912448c1611aa9223e23f8618911b080c11545b98e1607fc2dc488b8a421d9a444c52521b5221e277849a814f17e40534885828e04fc0154883855e08aa3fac2d50fe9220627191108c3f098416746198c3e1864093487f875217841fa487d8dd61bcc14b427f801609fa1e5d1a906660f2c7b5487b82860fa415780a8875f008c24083ae90f313542668cb890ef13542668c8e90eb099c09548738a02140c51f42a5844a08a42cb82a490df120c5d8486d89963e8414c486b834a3f6c114871919c121a626a8a6090cf13346574863a18232a465e44bb83aa12ea430c58515c9137e26f824690bf041c6e2467f8c3a185c09341178cfe045c846483d8c6a1d9a41dcc3710ae2f1241cc5671d8107ee1c7843e831b07ec0c648318a4a20c241bc7831f6d20c62908a4c80af0e3c02b48278c16183456848218e1a) (ReplayFast.packedGroup 6 0x8b62928805100e3f043c1906909062f7c5ce874105b20c9c13085af191105160578507006203f40a28383147a3ec431888070a361e0c50882a10e8208b20a2c50701fa1c140a240af92060e8407e888301fa00c429285070a7e20144038fc120d202bc26a8bdc815f21143c184d50a0e02bc13a839f07da2b521d0c0fd1106135463785070e090c0644d880485431f144fe42758f8a2e62116c807100a0b4475283a1148d03f623480fd045a140c01880df1b5a0a8413a873306020c5c21083351a9e1f3c3f5853f0a4217b445687ff15c1108621086a70e0d10865558aa10a4246ca180c0df082604a46d6835703fe23cc1238fdb03720c0413d87770a061f2c3e788450fd614fc29085bb174d0c0628183010a421b8c4038783108a120c2dd8b748603140c5f28b6f060216ea13ac2a1045a00c413a825701be36b426a8adf155214843bc86e284eb08b407e803101be104c09e81810e160d5c29e81ff11e6461c3178fdb0e9e0cbc11281a710f6100443b8dad0a72057c29086e3100a406c22a839d04e90a86116818108420a8435387d2884308b40c080fd11f61ccc28188f8854303f411680310a06108426a81810e160d5c0af8abb03fe23cc150832f02562e0482982248843060447742ed88f21f0a0d5c1ab03e903f62348031045a0bb421080df1b5a198c28180fc88430d5c06f8dbd028604f46d6850303fe409c15882470c5e3f6c2f184650841178e2e78dbd027a050c42e442181be36b40ff83571b7a04f40a182b11fb6091c0dc812908410bb62348031045a23fc0c0850312122af42f1860f06e202d41768786921300c411688ff0a06148c29f88070f061ac4281818101be36b4291853f100e1e0c8ab88051f7238b455948ff86ae037c6de8143027a06040ff9027056218bc7ed84691b5a140c47f88ea90bb0cbc7fb81b48e0f0db45f2466384ae198a359c4cd17e1198e55684f715d91196291833b225e1c9c22c846510ba03e43b280950e0d108628186b3066a09ec3318bbd0a42108437146b397ce2ddc29086b30dc5241e04a80f8920b201c46748ff8a46146c29f86b316d1238e0e382110496081c00286d30c8522b63058ae091370dac752488786a2425a3dace2d1445165606c80dd005513060e38f29042111de16d81c7012a3cb2116c22d2109116e16a911a863f0c5c23b886485430cbc1ac81ff1a2e0a84274800305ee17fc05f8fb50e3a126c0d986890a9d0a861ac81ff115a43fc7da80bf0366221a116c22d0e760c7c01882a108b61d04538445b85420e16291874108b61ad425e88070e462822150c73b054214943a0850306e21ad457e8807097a1e0c3e28bbc85431d04292834b070a3f047e99069060607fc1508594870b149440286b4845b0c7c018822d070a1ed426a873714dd0e161c284d50a062864234851b0c6229421c2c523070a13541b889e088b70dc44f143858696140c19481ff07da1ed423d80dd0ade04ac12d8267056208940cd84d5209e281a116c31f00620e1411684c10d62116a2cac371155508b60188595045a1354281889b025a3ea4223489b8e6e2ffa260c525098108b601885950a0613547d4822d17f9222e26a8bba89831e0c260459583fe0ca41a5850307da165439b847b019203742b7812b1042096c13381b5056207541128249033618bc8278ba911163ec22cac52509aa2eec35986b4870b14941a58503070a20144038fc11f723f4c3c190691c1616dc0ff87c50d6204a434e8595091e1c1455045958a061c1454743858a4a1ad218fc59500621cec388836d0fd20c7c4f2852308d223fc1c2431f8fd21cec38884bd11ca148c18f830114150a8616c82a090e704b419f86048b2b00c426a85948fd30c9429291b88b2b16541b688e50a4a27822cac50306521e247d4853f1c62201a2c4c8910055140604781f089b71e0c1714237a02e0b8a057cc85190d00c601880af046e136c5a0873b1209136e11b8031015e14040c0850509b2136c3f484630c6a1624524873721f1140611b8031015e140439d8c731f6220147e08757113514060578031046e14040c088828a030d0c28087e901a2240c444450186e6241a11bc031015e08dc59c91270e0a238a11bc031015e08dc2808595030221ca11bc0310c660d140578237100606041c1c463147908de484871f0c9200c405782e708ea18cc22f885b0d360e0c3ca812d02b22c4411b8bd6921300c44828507068a241c31e8803120713547d448e3830227a244dc18114911fa6639873718e100c62348030861b0ea418647b589aa29b222dc4d5099a2ba2176c7e90f6900c61768031113602bc0c0845a91bb133426a8b5288b727d4192845a85db02bc176873b0062226c0c0850311ba14fc290852314a523762818807108a117c48142ed8062226c057818105d9222e402901b11150bb626a8a6d0c161e241c2403185da00c428185250a7e201c057873b108a226c48485030e0a243a176c0310a06149429f88051f82226c46e85030a4a14fc4038845100a238c29b88cd0da218bc484901b1f82100c22a839d095e12d423c81290f860bb40ba48e382de238a484c7d9169500c628185250a7e20147e08031015e0d0c3ab888902ea242439d864920d2056411b845f17cd08de16c8095046e3a0a484c5030a4a14fc4028fc10eae21da476c4cd14b9))) (q (q (ReplayFast.packedGroup 6 0x1f7458347ff84aa2d7a3f8ce2916a11fb65cb86b517451fae3b690688fd3131c68547cf825204c46de8cbe8e4f03648db400d97f6003465a44db9122121a24dc49b09b61c9c0c08ab88e4f136c0c0849b0f9e30f41908727178e307c6148d991b4e38b23e7c49b0e6618fa393c4db0e4e1f3c39987168f9f126c1298b228e4f126c31fcc3909a230a2277c00d1851136e24d84db15721d0457a84d115cd136e82684ef14d618fc50b8a4f09b638b231fc4ef209a29ac31f87270bde1a745278fed09b7295c26d88548e4f061c3a084ef14ce41345358a4f0c62281439382eb1c52295a393ca6b149e14b4502872710aa1e0c7208a568c7f13bc12989f089df061c3a0904d09de420431f87cf17ee35443ca885b21da32723e7c16d17c6461442a878305c62faa31fd04d1992134465a44ef830e13bc7698187209a32d43a084d1199113be0c384ef0f9e0b043c182e30c7d1f3e82687ce89df061c82684ef1da62ee43a08cc9098e32fc65a876d05c638a43c082eb1f8205dc06482d711c51f4e0898ee289df061c82687cf06d6048427781130c923e9c77147cf84a62d8a3d7c6c5038e0b6c84e80ed03d91e1e23889068e2f037c0e38211213a17141038ffc8bef13142638c608a4f45d43a641338266185430d88990cda1a2429341338a3244dc45588a10d1e1904099452b8a5617da31fc25316a113be1298b068983186c450449b8936095c39984ee8937126c12b8aa7066a1302277caf906761302274c9f1110e281224dc49b04ae2bd44ef84e91502037c6d684c715dd13a619b84c18b0a2b9a24dc35f214110f61a884c085f70bec07dc30304ca10f2059c531062e0cec38180211a661f2c31880250a620c5c288833b0042455418285d10f9202cc07d8fc1000e05da0d9c32f03fe089c7f483590e16345c0d9849b0c8218fc27784e90afd1a0e1aa905e8cff034441e458d83fe0d64197847b01d203742c68fe9116a208433f854f03aa1a0a340c3250d0239047f987168aa306cc2a88dc8832319b4293418f831e06441c3472f8c621372383c4030c621eba371c63309b91ad6319840308ba03443f842ed8a621c0c17686da8d4f40ec34a44cb9c1e040a217c1a51fb622dc21784ca89cb1e9c12544238a22183c05a86b109ca108a34fc54b1eb1198e197861d0b321c7231dcf7507aa3a6a2f9c1ff06a221d2183c48d060d16ee1ff85c707ed157e00880e48abb04c40978a10870b044c08a8b94828b130c0a2803107090fb629187810f061e2c7dc8807109e465c726853e870b133463a42a1826204bc506422d85a635f20a2c145045a1ccc1c2803109860a843588783100e233c39742a189aa2bc20a2c385028a00c426182a10a421b8c40387830d620c5c8dc8af2870b00c4116814507da130c1c241cf865e073a287c35b09be104a281c8070f06242a1c2c7330a060954287838509aa2d621c2c35b02be1c2c1c241cf84c2346c0e7450f9062157435a8805101e406c3b28831062e0c7c6a78a4d0a1e2852281c503066e0cd419c886909aa2d645f980df08f5140e18b836109aa1f2c3c1886e87db0514116803109860fb223cc32b113d108619b916a87db1c2c281855f02be0d6c23c81ff01be104c123807d0fda0fb440388cf193210847f985ba87db140c3c188450b760fb223cc5f30a4211e437145f384aa2d1223cc807108a095423c455f9062157c18c91b88abf0c7c531455d863e27ba278c1310c7511a6168909a88bf0dac7814145828a00c422f84c3156e11a4358445f8302130c0a2822d0e6e00c441886b5100e1e0c22f86b10fd22bca22fc6b113b90a8656d836d193105160a282a108bd0e160ff80df070a104a150c4c3030208b401887370abe14941504145828a117e0189120839f09841aa82d30f4a0e5436781cf20b10516261822d00621cec39b8181028a117c2928868828b00c440384d5028911e63ec8b5a88d31e0c4828c1c88cb03a4209445f8dc61cbc39d8c1c88431f145d043ed8f8a2eca116c22d00620e86261886687070c0c17a8296845b08b401884c30a4600843e787eb0dc61334645437b83aa0dea1b8c22b04520c0c10081a7050f04ec164422d80620a1c11684c3186d0c0608a8c2e845b00c40c084c322a61ad440388450fb233143a084d504590a1e018853d050e061c26185230a0611a435a845f06e2201c5908ab7108a0d5c06f87d9204e30d4317847b0a362f12143c4c30302148c2818287099a135423486b508be0dc440288071f8221145a787d9070613c48348aa4850f0604291850307421ad41b88807060227743c183ed050d0e86291850308d21ad422f8805100e27bc7e0878320ca382c3e2855c870b37343f642a18a060a840968469088d0e0e1c28a60854323945fa42878f8a280a13ac8570d3e2f22116c4c3198505163c1886f18663304168890081fb18c434d40af86722b0a018c031028a037c6d680af045a03f41c182870e6609d2143c0df1b5a0a1c15085071f62203c12b876515ae17cc54f42878a0e0d5c06f8dbd028604f40948dad03fe0ac412381b91fb60e84241827b0f060a1c5eb43a197362db45c98b310be50e0e057850701fa133420f8c6a8543095c56640af815e03f447e427597be0cd42c28c7c845b03f44704145a10a02be0c080fd015e1cec0a28a490e76141c1168fb118e5) (ReplayFast.packedGroup 6 0xb8c571446589d2133423244e98e8221dc173887881a31cec1a185070972034443b44b99112118c43b44b78c6a18cc529447586f20a240d084b70e761d0425c82df11da11d442a8845073e0c9c41b83f48973133452d44b7834243aa11bc3751f6208dc52d449b8d5a12c2232cc9105ce32ea22ac2e315650fd626689da861b183419186e2852318848bc4289861a068446e83790e760e9426682df0e820a441938b57051220dc3c782c100722c3a144c741099a0a22148cb670a0e0a421d2c4cd13d90de60d0908485231c145a541a183420a440c08361899a2c7a19ec4d517010c562668b7a862707bc31c909085230c540d0833d030214f41bb8733028a0604189852122ca13341488c2d0bfe1bba1a9c27510750d3631a8c24867b06048684315862a0684283818111d60d1431e846310050c560d08313830223ea0d0c1a104aa141c58085031f610c362668b02853713345d741a189aa06820a0c0db02810a2614d8b428343051412a81a105110a6e5aa837514f90a2626184cd169d068612a829b0512141c0d08b49162a1de47d841a18cf61af439981a1062a11c414881970cbe1fbc06183a907ea12d488988e885370a6c28387f516ca107c5a4429b962e229418b83610a0e2cc2148c67b0d7a11c418a81fb0826050c243843f071e0fa42058f2b04121104186864683f711c406d87fb090e07ea144c2d3101109e67d88c92841f080479541fd899a32ea0edcfb908e9073e12b8a8e820b071c1a882db0d7e40a484e91a5234641cc2a780d901ba04142f28639005505e61a18178832f197c2b19000831305d40bb8063819a018c0b5417f90661bc43a7412b825622c431d412b879a0f641ed8e8881233a6c1e38e928117004c2af40478122022c015400d89360cbc00680c30c420ec47f480470e6e45e4095828902fe03dc6b386491eca19647ae417f808e126c197800d076218848bc812b05120a440618fe90e6e359c32481528257011c0c0849b001a011c19780c30c423fa439b8d670c920dac09087d317462c1c50282e71771011e0068519093618840958527093600341d880c30c4208a42d3801f0402080c0958187065e3fa40bf86f90d0a1bdc37586491ace04840a98127008e025404481db112a234c2eb83e9041d05fe095874c82a73b8c0ad8e828257126c00680c30c4234f424d832f001a030c1d886211fd2061c39982290b4e04aa098c5f7074a32f2095d1af0d2e22343338832801b126c1978709001a06240af812b03fe054c06f8357161a17741238d1703920ac2095c189030204aa084c1090ff605fa095c49b001a0694095868b05c233840cb412b8936062400681cf026207f419e82790e9a14ec1a681a502be0cbc0958d3d096e02fc68d831305360e546b980f310190c4e835846482571c6409542799872161465841fd96462d4459685848257126c00681a5065e0cf42688c2918ee1ddc29487cb01561e0c0954131978e2cb409841cf82be0d4c0e7874c8313126c0c3800d065e069416e886b10da02fc0c482dd10d606943d28fa50d121a3c101812701e6362c8ac41979fb60b842da81fd0f490626131811e826316145f5412b9fb606241818d5e801b04c40c08741026204ac0068b73176a28140b687371771003613c812b02620c4c1a5849b03fe00341bc825d032e31fc53385111e3638d20cbc341032e290c527851110090de65ed8a170a223f4c71a412b82620c4c1a5849b03fe08bc197870908f6163406e856f0be620840da81d5025613a46ad8bb88257126c09883130b1a0d2c0ff847b01ba15bc095825b065e17cc15882250336115441081b503aa356c1bc8a4288ab320c1bcc511209d00360068cc8862704c40c0827906262c1c5dc8a051b4a1fb2189c2790626320c59e8a4305ce31b2189c2790a221f143c08fb9062627c45358da51a810c4e13c8511062609e43f843138f8a1e047dc8d67232d09e639b8131893609e40ff813116fe304c28883130e6630f41bc847b178e097422a815306ae18bc1238dd50bc630c222aca2920ce35421bcc0c901be28a48338b10862730e45bf849b03fe0de45e38313187a061c75f815301be0d5c61885e3048d0c4e12e849b03fe0cbc1ac87c5209e131c3c0819b18623c6c11288f3145104c613c84550e660de47b484ef093609e422a873306f212e47b481ff030e054c06f8357048e06e42f1835706260d8413d87c902621f3c7dc8e2d192912e67b484b888ab11543a644b996e61f745ed445584f20de422a8335097213be2c28baa897309e41ac849b03fe061c06f8413048e04a4242c1b904f5115624d81ff065e2dcc5ed85110fba0bac666904f02be037c322819b0a1e23cc112437989360de423d42798ffe11545e38c1309de1ccc61e8b7f0e061444089831d02d21e143c587b704f230a460f852d090a12e2277c4550ffe2f1c61c84ef16fd18fe3f48862893b02540f944558c7e1ad43ff8b2316fe304c5148511022618cc1a2870322ce1e047dc901b183e14b4201845d0ece115439487c3019212746d68c308fff18fc19d82550ffd20167c790ec8fff201459e46b58c7e1ffc6098b23068e1ad460f47ff8a623e9c12a8d3306262c1a31fc63f0ffe1ccc12a8b628fff1ccc61e47f196c632842ab8c828c7f18fc3ff87f104aa2cf23f8c255160e1f7417587f0900b)) (q (ReplayFast.packedGroup 6 0x57401983bd20ea1e5c3ce86dd10220b342aa91730b8112860828a12866f120c26683950a0e1f5c19b8783100e3ec45a1448d89061e0c3e583950ee2201c283822b1f621234399810517c9123628383950fae08ac19b873316950e5601c84cd09061e0c403837b8a0e3ec460d422b89aa141c1ca8145045609bc246837b09061e0c12b88071f622b7a246c395063e43aa1cac03921a10dee19780c30c420ec47f49169235e191c41986670d2e169c11440dd867203721b3c339072908ae29e874f00730d9c0a2818109420ca406180290e6e0d3c39d822b0a0e222c718878f100e3ec44ff803916dd08ae2508367028a030c0ff8329045617fc39b8507063a120c251848c869f0d3c1b9864106f5128639b84a08953002454983751741128639d84a1095213540048a9706ea2e92254c4a10012222a250c4a1091a13342318e49191d12860c0848d0a0a13543c486ec860f0c1c4e9437383fe0ca480682f70c310d9e39b80d106ce0684144873b094213545038373174912862838a09004e2e9a1b3c73b091a120c3c5884f0f06201c724850501a23ec41b3448d8e76120c3c188070a0e3ec426a8ca28917288c21189d488fb0bcc8ad41798cfe1e4c0bc44758226184213ac27518821a8c5e6444f8c4243f2225c0c30c420cbc7f44447899a28021a6c53b0d061d3a17dc6330699001e003844f019e03343e1875d0942199423e41b38e160d641fa8d17036616542ff861d05f6000c7e7442d86b2143a1a9c71f06a5046e18e811a84eb124413a435585b60d52202d0c10c7d06462b3819087eb02fc23a43ed8a4a14aa107c289160d034613780d0817b02f410743e78a0e45da1e7c32b11810ebe0b083ae87433adc00042778cfa09da1cfc4b711790e5619b89f486cf2e942858c8e86ab0d6435f8d34860f27fc1ba8a08859f310c6178fc717090b063c087830582451a0eac24d03aa04e2160cfc11f72112a11bc25713c9082e144802716f1009601289a6840b0d541674133842a3d6a07dcd851085037619a8a1a815b209c57940258e060092014c70b06b2345c19580c300520bdc2dc4029865607fc06180ef08ea08ac45a80ad005500260a2853d04de03440148009030e0cac0ff834b021e030c17b88da811b075430f4009828a00a429e8187011a1cec00480dd0986133457240dd80120e8400480fb01ba09bc068834b02660b04422839f223904ce261911d073e0c8c42182a3099a2fa2004c0fb00120d9c13780d11da6037409941fd8a0a0c941f641338a0e1c1410284cd154604b401c84470d361e3c32791888013023435b80fb04de034406e8133001207f41cf88431f8200e43594133811a1adc13780d10416002620286c50266049c3878008841703742838705040a0e7c4218fc1099a00e45f04205899a3242099c3270d1a22ca07dc02907ea03740148507046e133452540dd811a1d040149084811b02340a2405781de011c23880f901ba015c01540ef840a036420580bb015102b606e80fa811b0234860826f01a202b436885ee815b00a4875853d04de03443a68ed310f1023601490eb21f6430429e80ad04de034404a808d026621dc3a7832706d60f3c28380ef0bce0e5419f820b060609942a78541019212e2105d0c10a6e09bc0688359005243ac10583070d8e11fc35d439589aa235a183c50708c6111a046d0fb012a09bc0688471218200a4875853d015a1d343a28879064e0d2c1b5851901d6140c04683950d5e1a747a486d70cd622843e382650bfe032414a800304960774183439581d6146404685030d5e049c1ca82651146132c14b42ff8c1a348a105c691041634248f7829481df0c9c1ac80ef108e07cc0e482ff07ce09942b8854f0e4d0f9e1e7835904160c3c363823f09d50f3e32086cd09d50026130834b064e0c2c24781d503a604fc105848700110c1e1ff83fd09520fba046c0950a0611c47fb90350c8604e42048fab08820e3c07480bb011a0bfc2b440eb8ac61594260408d8392023407581f284d70c1c24683cf091506b607980a8805300a40a241aba07a40820a7c4e32285050e06f83571b7a050c09e882f090e1192077c08f035503ae12582470b8604e2018c68d0d0e1bac2774029806209bc06880290e2e071c2164029829e09bc06880df01de104c018873300520d5c1f3862501d606b20a7c26f01a203bc45580df082600c417084e90de21bdc2ef85e504d6049c13286b719b615cc0a7810321e20a5a274c2e101be104c0d684331066153c34386fe835b0b840d690e3108d03be13780d10a7a06043a585190b6a13a429380ef006109ae37885df04d6049a077c0df18a611c42f4809501de1e1a2dac26f01a20d5c29e81810e960cb428c85270c36037c07d80311b7a0b8433b458d983618c4617455f840e0932296c5e10bce049a018c03109224302287c30304ca153c1244503839617840f944df8606137a018c181006113be2a7883289d3037c1ab87a70b8a091c7fb8ff50b9a04e2014c0df06ae057c0ff832b0052030c58685dc88eb07fc19591ca806323bc693826f01a214f401881330e9911961028f2a86f3296c1cf89da81a30de423a828901a211941b984e9099a0c9c43b82df192620dc42a919889d30dcc28283430a4a13342748c9302ea0c940ab83ed87da05a2274c79510b61e3c3c191991926) (ReplayFast.packedGroup 6 0x14960048c7e8a470024589452180122dca28fc00917b5146e0048bd08a1f00245e3450780122fda282c00917f1140e0048bfa8a03002462a44ff801231da277c00914ad13a60048bea89c7002461444d580122d42269c009196113360048cb28997002457744c380123172260c009186112e60048cbe896f002451a44a98012290a251c009142d12860048a04893b0024533448d801230ea241c009182511ae0048c0688c7002461c445b801223c2223c009152910860048b96883f00245d543e780122dfa1f2c009176d0f5e0048bb8874b002455343958012277a1c4c00915b90e160048ad286ff002455c437b80122b9a1bcc00915e90dde0048c9e86eb0024646436180122f8a1aac009183d0d160048b3c866f00245a3431f80122c8a18ac00916bd0c1e0048a4e85f300245d142f780123272174c00914d10b360048c6285830024535429b8012332a13cc00916c509c60048af88433002463241ab801231320d4c009129d04660048c4681cf002463040a780122e2a049c009158900e62988339025a381c83482e91bc1005e27380f1002e025401c81c7201209e400b809303fe3f6c273835104e2079c2ca91310356048445f4093834e024c1384039802e071c01c81a7012607b201cc351038e09e4804801305e60b1c859801708ee139c01c88d506fa0364442882c8073071c24e401784f24024009832905e607fc7ed84e706a23f8c16082cd014e17642e188d5023217ac1cb822906aa0b6c00b907b007207a485780e7060e0e143ef40e783fe3f6c0d48219098a039a10ccc8b195e309c656860b07c906a626780e6814f09e4804801309ce071c053821f10a1029e13c82290352402400982cd06520be417b84e7014e037c14d8187062a08642a74315838e07cc16d8746860f312c6008b870b663122166d00904f2069c11481c704fa165c280427184e208a2160c0f109cd0a6e07684e681cf0f5c80880e6843315242a282190b2909e607484e684e309f42cb81f0802707fc8388fe88023004c00883f501c908ae368814282f314bc0bc41fd8d9a33c20d0cc2d04e2308c0048c3b03fa060c51681a1025a2f2c1158c430e8e0b9c8c286c5164a215422d87831c822e0a115c009045630ea0d0c0091876060c0d08a2c84e3002461d8183145a30b409481a18342310c115c73909a230fa0fecc2d097e30d20e0c12f01f904662cb827c816f1c3438781268137144c18c870120fa45541c481c10f921f2c300860b0f06363408c8271070e026c05b877504aa1d4a031c06302e9076e0048a5f14d6355c4f841d18012370457c41cf80123504535416980123f1c62a415d9ad6382a0a2c009193e422c5d14135826a1d547b041358ce61b943aa8f6281a3002465040398d8a34d2013c6330269002600481cf030205a42918039064a073c01384c3028a161c0ae850701a22de45b4846311cd051628380d1028900e60e781810072073c28380d1004e13340e88587173e118c318841f0a362da20e8c0390a0e034426181458f5a2df201cc027039e05140688039177a112c54d825703022e120e7c0d1088e05a4283870501a224420b4c0d100720a6a0aec3e70caa15b2068c15d0a0e3f1c2418783100e05a42d9878b109e29fc2ff8113028a0344013837b0302082c0fe837882d300e413c415d8a0e034424187830f96133401c8cbb0a463f346488c2d0582060452d40d181a21d040688507007221e4291818121d6057443b40d181a2076c0e780d1063a141c23a81690f023ee42668bc31c5a306a0e7c0d10a0e0dfc013853d03a20dda068c0270072051422581cf090613343c180d10f961dc412b8aac839f009c28384c3090613343c1880701a20c7c11582cd0b0e073a166c027007211dc486428984ae2bb2115c03910f1001e7dc8fc10e060d1c5888e0b232e16dc0c780068417030c80641d18b0e061a0d0c69b0c62308a0a8c58d0d35034601c8c2e804f074401381a102a203440edcfcd0e461f2a068c0d106c105460688150826b18c458e40d1804e06040688027034213341a285070fae04d460d41d18302009a0e7c0391f62326a068c027030200e401381a109061e0c3e5842111d5009e01380d1074904d609a848281a3073c01380d1088e120c0ed8780839f009c01c88ec82bb0b043e2402782ba009c14485250a0e120c16088a482bb009c0a8c03905122d3428384fe804f009c06882e71222120c3c08fb92331009e2838027007213346494143910a12ca01cc009059a08ac0ae80390a0e050c0a883150416073c7d88375101e0744543420b841608ac166815d02860c5418380df1b5a130c254431582ba095c54c4307863e0c1a0a1c1450416057416685070456030c18a80df066e050c231846b0f0e2e220a1c15d028a0cf41ca851f0a422dbc5d08143034e15f21cac15d06320cf4266853f101e1d946a78b70867b037c27343378a0e2e9c7d88317101e1d946a784e716e90c560ae822b063e111a166c20b04560514399844b02ba095c26a8a968457057401c831484170574144825502ba068401c822b01a227e43998b830a0a082a115c15d0072034419e415d872a123419b85070fae0bac82784830f16213c53f821502261e143db908d0cf2164c0c587830f961dc418f8807098608ac370871f1f62194432b860109a6128406f84130252)))) (q (q (q (ReplayFast.packedGroup 6 0x5435440f1872a1a6c13840158422021c1b48014810f0d44894401584220a4c00a80870302071c0c2800d049e0d441618211048e03c407681f303da170c3928051035e0df43a28f2d053a044c3ef8168842308fc002418184220a4c00a8487010e0614006824f01e203b412281ed0e4a07cc852843e810f061400681810c5e0d4412781ff0ade0ac44108fe9044a22d42ee85ff010e0df413e80c904163774199829a85270a4c18182670b2a0842161c3e5088e0db4210429386a234d2127c5ef049e0b0c149424f849e0614006818105a20d446be82f30e560bec82587450de207ca17dc72b001a1b143a242f384c20b440c0824f030a00346f688c92161093e19382610bde21f41688185001a093a149c26105a21562127c2612199086e16e829284133be40ac8e7082ff039c10c86a10a3505ee08a841e81b7186c3b740c587ce138c7e3848c817b02f47a683d91e9d02f61e983cd1eb100c601882fb030202f205fc7830b220dea018c181001a1d2c05f803105f60bcc06d8255068902fe01882fb05e6060400684830c1603140bd817f069a09f42cf84170216044c05f83e682ff0034287817f0436168c13e88330e9e1a7435e84c114fe210c3dc8fdb063e13c41f3417f80f214ec1ad800d0412093c0bf81ee84130034104417b830205ea062c181018a05ee17980310906182c20c40c585e6060401884830c1605ea018c181006203148bc81a507ce0bcc0c0830882f7105c0898d3d07cd03160c082f3006217fc1aa403185f60bcc062817b067a060400680310e9d0cf628985710fae0d5a0bdc2f305f6030c06d81098bfe34f206dc51306321c5420b833d109e042c3b282550eee148c06bc2d3080d031630882fb01860bcc238835b0a76035c19e85ff018a1e1c090817b029e036c2c98108867b105c0898255041d035e061878705f614ec1ad870b08e20604006815f01ae036c07680e304061d3c2d584330e62191c2e185cd07f90cce40b83d685f7184406f82fb067a0ccc1b884df074a0cd42c2837a86e30bcc2898333067a0bec1b883a50a42044c3eb841705d617fc305904f0a3e066c8bc437185e6144c17d83350ffa0d5e2c2841e867b0cf42c38333099612fc1bd433384ae0bee179818105f6120c199837f0c1a0d5620b811509c50cce01483e706133f1c27142fb83020bcc1aa80df02be182c211841706fe044c0ff83e70c9a137a179c00d05e60bec06f841302520d5c2b08181091a186412b85050dd207fc26f881f090a0f9217dc181001a123414d83770c4e385a179c00d030216ca143c5910f16213c1928db110e230520bbc325050e05da0aacefd02aa3b72059c2550165032e31991990d3637740658854800f14c400341778a621c0c288860b064a1cbc0bb42ef9e06056473f409181220f6c1ec83c11d29024604883df07923e1209dc13b07960ccc1e142db948a30543608c78850f14c47f7426b8aba04b4520424f9b0e1cc2104ccf504f906b62d2871a828305045a0863518e505063198631167104ee1e5813b07a20ee474a413b9d120f147b64027804e0bec5934105861220a2054c201017202a420684f4817f1c2c0d2910308f100c601886110dfa0d6c29d8d730d7e00341a681410276077408287ef017a237c11482f3017202fc143413b858e00141798267103e02f4158888c817b0bbc1bf82550aa900c616d86110d7e1bfc006834d06b61c2c13d815f017a037c22180310826091c30984e7066102f635f86ff028200341a681c506b609ac047813b041206b42fc86470ac6173c82c80bc8413082400285cf0c8d04ee09d8f9d005506b606b81ac817b0b1c165824f05e6099c09d82b10ff602f413e837084d709ac87081f48c33003408285b289bf104c1ad870b02be07fc7e78fdb11e6137a308c18106a516ce24682550a7d0d4e006874a85df094c12b831e84eb0d4c13a8c3684f7060c0c9c15f001a0b343088a7706ae037c177809303fe091c0dc818108d6064c10c8413025209ec273851a84f71ddc13d87cb1a3e029a0c9c1ff005e003416686190a361ddc2d987cb1286029c0c989008c3300341668fd10b66029a177c25705dd03ee07d87f68c23060412a846a85df060423541b183620bba2fbc46108ce31ba0bbc60b02ed17ce00686e88bc7369c8c240b18a2614c43fb8d23082e210c058810d022a001a2f0c5631b210d3e7828ee102aa3a0213bce6702b63b52105c00d04160ba42ff851304ee12f440a84a084ef07fc19480c3044a066c00682e9064a082c2ff849d14fe21243db874500520d3c25082770945176625082e91c9212722ebc0c3085d1716006874e8ac300340c0874e81c70cac187856901c602fc1de43fb8c16105a0bbc3250fb2105c6918843006e3f040c781750ac205da146c28d07f6195432d8f9e8b830ba43ec84a8868b182c1a24119859a046405386810a0105a61668169014d164e4699032877b0bcc6b841f9818610fc8709178826314bc0ba403f879200cc01f85930fc60ef43b587692092192c0d1877b03f23a9a046c3510da60232004c00902610036004800c8b6f002436f45b580121f422d3c009210115f60048cd48ae700246d2457180122cb22b6c0092039159600488b88aab0024540454f801227c229fc00916c111b6004846c8a7b0024663452b80123202293c00918d9) (ReplayFast.packedGroup 6 0x231401540e395761d0c57d40df8062061a067c5f304a614fa02fd17300be16f489940cd9c9214fa054c113022a2a42053c4c7097e30aa04dc1210c5a16dc06c8ee4812f025c75482151d65025e10982171e45024e72482f881230e941b6851e80fb0ff4048801480f30fe409d801480870e0400a403d86c60da4187401580f200542358043181a1ce403c8015007a005403c846b00861cd4606404380f2005423580430306287a021c07d0086037a03ec01500f23014298809300fa025c3908c0a812f005403c873f08d5010e0b78079002a024c3708042812701e400a8093007a005403c809b012e300204dc01500f209ec50f8347180643b4173885516321e0c2258aaf05c6301204bcc03002a01e413d8a1f068e155c38384231632032423d8aae8127005403c846b01261cfc605409384f6144c192801500f2287c48d8c03230a3efc3188855019e033434d84dd0c1a05aa00ac18504f612dc00a807d01261e3c083906881270034166809701be39240538783108a11143fb8a7f01560424049409784f612dc00a807d001a0b3439d82190a621c842804015835209ec25b800d059a005453b81b304321cec06f8e49014e0c9c16882610b5e1e3c3ab81aa810f22142764079810e01e439a8096810f095413d808713ce2cd44658b2b0d2a018e12b87c90f963f04031409781ce021c12a8b36810f095c07180e7010e2b2c51d81ff0672025c634844b1896026c5c8852901563f6a04dc33901ce025c634844b0fba312a04bc33901ce02a42d88b90810f01e439a80970f96026c18b807901c641f46a7808700f9026e04b87cb062e038c4328a38812f1e0c04b8ac900522e3c7208c58812f038c04b8029027a057419c809a82bb038c4228a7f0bfe025c01487a900f22e1c23981f8827b1e0c72289fa812f025c4eb40638a5e0ce403188c681cf095c09e80e702ba02cc55f415d81ce0c5c0ae8e0700f905760ae80e7062e0cec2848f2082bb039c12a813d01662ca209ec3171fce095c18b827b158228c4703825500fa2cac22585090e26313a073c07903060cec2c28a3281c7060c03cc00d059a0c6413d84b701ce140403c80e3043209ec00682cd0622029c09e82fd05aa04fc0a3825704d6024a09ec4b70672437406f407980fa0cd403c41078a5e06aa073cd010985038e19d807881bf039c06f81851811037e06f8c570d8228da06fc18301cd0366089817a81471cfc00640978d2a095c45383390f921f2c7e08ac10a5e0622043c02f04ae275c051885504aa279c1a881ff09ce021c06c8a3101c6385c0c080971475028e18c87831b3228ca04bc739146d01f603e8bbf0a36060c50783390b0a2f3a03ec1850a35010e5df8c0902da287a01ecc09180a36c4605403985f6077c0f0803907fe025c01e80b7071a0e442d082b300fa052401182ab018e03e48c0828c807b0acc0f081df00720ff4083830d094e12ac1ff807d012e0764817803d0086028c85f902d0292008c0c280df05ca04f407c8241047a15a41968746827b435c063844d1081037e0c2802303b20b8409e80f921ae031c226855301be409c4488ff5214d04f639f824101d208f4187833104520fbc2d08623214e17d444840a38306010e15981e103be00e41fe8107061a129c25583ff00fa025c8178043071e435c051813d07d213e423240a38566041c03e902f205a028c3c3410782be42fc21d40df881e17e42af404383c2077c01c83fd012e0acc03e902f008603e406f8077014708f40834043801a0c340f081df00720ff425384ab012e0acc03e902f008605741f480a31a190576159807d205a052401180c703fe041e0c3836522320c3a01cc1df03c2058481880390326060c01cc2b300fa00f418681b9025200e434e8107141e05745ea4107855a1efc3de87950f9a041c19f8e0b02ea14bc628410786d61ddc50f409783be00f418681e1056601f40dc8e030baa174c048803906d6060c28d8219068211ac03cc5850a0100e60948149020e12bc28e8533096e086428d85a720d21e443de82ad055205fc12e80a705be00e4235403d861a0acc03c81df007901e629b807d00f2126c0838148807b0c4c1708097007905868188090812f060c2b0403d86260acc03e830d0a6e07641ac82dd04de1c2c0f090bf205605240118161020e345c18f9181047a418c2b484ad065a0a140c380e90a9213f4146862907de17d4208866d0b02024401e8f170cb619547798f7f012e3e8a01ec001007a068c3ce90490fb620743be8f6b1ef6202c7ba431f8e160d6468b81610046061c29b870b01f2031c86b851507fe13f4818842b22261cac146431386d60acc17287bb0e7200c2186c2b30613053417dc18300610bce3ab836085af0c1c2a78d370581072619384688367144c18680ca81530cac353402987ea1c2c1ac8d170b2a07fc12381b300520cac05481c901c715bc07142c3a2da07c2149c4d1099909f619f838703ee3c6a135c2b1085d093e135855d17b108460c28014827319547af41198c1a0de200ac2d702720b5c0e3800d002a093c108874508ee1bc40f981ef062603cc07b8725017a10fc08c4139838e00541a590290d9e124c39580ed049207cc0f6859d0271084600a834b065207fc2378ffb01d2172c80688b506e609f20d7c1ff0b15060672489fa82d3145c006401586d6)) (q (ReplayFast.packedGroup 6 0x33410741a390a606a2033c067089206ac0d141fd86d61d3a034c069054e20d20d5c7f3035507ee0318c6a83f307e43e587831b362b3a0fcd07d05f627620efc3170efd07660ef81e100f905c606481710f6208ea0ebc1fb09de075c39c801114b607645008e4914b1075e52e81d709dd076627781f903b2297412b89db005209544f641fb93b607ec12b8a2483af075c0fc41fb830a13ba0fcc185144907660eb825713b5075e0088a5b0676095c4ed825513da07fc0eb8671147d075e0618fdb0b6228020e0c12301b506de129856504e2032c1ca41b589720b0415e8278835b00443a340978742057c04b41ab876e11b20d4c3b7074d068e1db83a2802b0f5400a419387a600520c8c4610029062626b801483030f4400a417f87b600520bdc4c5002905be1e4801482d70f1c00a4169878a00520afc3c1002905761df801482ab0eec00a4153877200520a4c3d9002904fe2ed8014827b0c7482241358a6e08aa08fc327043504262ba8190820b05a42bf40ff8b36106a073c53703f903960b49136803302dc00c40c795ca095c61340bd8bc63912052c3cd002902867e0903720d20e9204fc739011f1cec06f4081899e005202ac4d109dd008e1ca821104a6153a00ec5150452470c220400b80aa16a41cd800b00aa10ec81883e1003a175407f80f900461ab404081dd0186121c21c8725051a02843ea808f09024092047c5d50102435c0478425204900f609186cb20de13b42058884804716a402a903107c20074011839b0baa03fc21c80f8804740c400e83e10baa03fc07c8023001616a402a81dd087640c40ec803d048608fc2ea80ff020209fc0db821d11760472011c00b00aa077421d9031038e00f43af8023013e435c253885e813f40c400e83e10baa03fc07c402380aa077421d9031003a071c01e8243047e0f842ea80ff0102002c17d80f9205a05241878023043a031a01ec3e10519007681883e103ba0074122828d0baa40848b6801d047a09040058055087616a42ea81070b2a00f40db821f0cdd00f6131827f233500768b681d90016015421d85d50b521ab404f803d014a109c05e84a5003a14e441184fd111e06da00ec09f003a01540ec85d501fe047c08040bd8baa4082052c00b0b52015421d903122da027c01e83e10baa408435685d501d2053c68e844109661024461403d8d5a17540408515086a146481088810da21b2c15d86c5024e02942fd803d0e9102962fe803101c9027e35685d5013e04fc810409f80aa10ec35680bd0572075c8b6800b20620f840ec85d501020774015809f014a184c07387250faa0a3c37f8135020a432c8108107894e12ac1f741058a2a0de418a825108c5039e04f83dd0652432c28a81fb030d02f612082bf0d59023e2ea80810d250226047808900550046006854b001a1cd400880bd0c42113c22583b122f2169432481e50836042205ec00d0a8a004407680f302d20cbc384813d011e022404a80e7002a041c082822503d2079405e413d801a151439a801101e6060c0c280a302d20cbc384808f012a0054797810702a6135c09e85f7062e055408a8a591a0232aa0aaceed07763baa0a9c121020604147ed413d986628ac62081c1184104ee60e8c37230a289a080c27701af055c0ac8e5c803705643cc8f06802305a4008812b0cc6028c09d85c70bd604048d6807f21ca006c02fc15d02ae056c735401b801a151408080d7027605a4008812b0cc6003405185c70bd646b403f844f0e5a439407c805900361e9c1db8735041a196432a82550006054c0f3813d0aea3fdc207816f0d4a05543a880331f06017c79e415383da08841a7410182d200440958663001a028c09d85c70bd6057c0c18735089e0cbc38485330756054c080816b075e15d430b813d0e360f3c8b4416b8ade0ac40a480f902f61654157835d1fb609b2080c00d02d200440958663014604ec2e385eb0756060c227832f02420404158811f02f603e2080c00d0a6605a438483af020215d4101816a82a700340b48533002204ac33180a30276171c2f583ab089e1c240a983af117e099c2ba8203024205ae09e8fa482a700340c1832f056206d407c817b02461c642a340d782d200440958663001a028c09d85c70bd6057c1db81830e6a113c8d6872d00b201fc872815308f6035c324802708ea05860b781591db1054e10682750db205840d28153049e0a8422e8c1c82c311d41728ee6827700441fb8015001a1d0c051844f03061cd426b84cf027501e62ea85c900f1054e77f8f090ea239ba00fc73500190076011801d01c90046008816101f10046006801f02d2060c39a832f002204840b0817b02d6188422590cb02a505ae0b4839b22da198c0fa416182d20cbc0b04011801a060c00f801102d5054e324805d069e19440a9416b82d2069440c866305220e6a00fc169001a0cbc00f83b10e3a18740c1816b01f20e6c0bdc1a720a2022a0b7ce6502ae39b20b5c01f02d20cbc1d88582803f05a4197801f02c3030c2c1415f830a003209ec32f03ce14b430b8d4a803f0cbc09e8225003e45b20aeced702b2398a09ec00d01f2060c0ff820101ca01ec03e871903ce08a2095c12b07fe0052053c0a7186504ee65c8c2b05b602cc52c413988ce0052084c10902721a7a084c65b0ca63d72083c83f035a0e5a073c4f30902) (ReplayFast.packedGroup 6 0x4a41da88cd0126429407a817904a610c41c24119801a1d12088c00d0e8a00c406281110231054e295842306ed046600682930a7904461b581ed034a0bec08c8db10222075a08cc119082e04542694111864e0dac0f681a50036054c30686070c020e9481b833f064a1c0483491050f1e1e44088810d108a16bc3de87ab04b610b433a8759055206342aa41539b620dac0f681a5001a29fc691884301563f0410186290bc2224c3c380c902a613a2101c41706d645ea067c00d019d07f61d282530a4507e630288730686148a0e0c6b9203d06fe17d821b094505a616e862b0bfe05a20d5c75701a101460288388823b0d7c06f405185f60e5468283a4809722ec08e805100960ef20cec52b1c921492072c1ed03e601448ce402d81ca00b20c5cedb0381060e0bf815f014a3a120bbc01b1ff103960bf80a51d1d036e06d80e482df0d1c0bb416985ba06720aec01b0ff1054e19f88ae827309f43c040b5872a02d4254413384060fc400240f789461aac25040f58036434a034c5152195010e21b84da80673d3400a8e7e805b03d47bd401b827200cc2cd85e7005a40c40f1801b008500b609c80330036165c7ad85970b3604e400d80330b3a000401687970c96158c2f381ed0cd201a411a86511f121dec7a2406999ea08bc0348f3902aa3cfa034c77b1ea900b67a681330059010e7a68f5502ba39fa019c0f70036166c2cb85e700d240c40198e811eae05747a840338a96167400d859b0bca010c0068e7b1e321d3c01985430ca208541af879b1ea61ecc67a822f04b102b608c853c8087179c03490310036010a034c01b0bce17942b18892808700540aa8e7c808316f4034401b8036152c056401b8b3a04e40f5859b008200040f085970b32179c2c0801b01ea054c74e854309121e743ed80430715054e00a801b828e3ddc7438f390a8608543cb864b06363de47f18ec70ee616f40408f7d0f42006a0a3c1471d0e05bc7b54147802a055474940ad8bca02b207ac0151d41010e0a380f500860b7416985990b2e03942f3813902d2107430581a1030603742cc859701ca14a40d041478a9603d62f2804305ba16642cb80e50e9d010e2f28043015b00340fe40438b3a04e40a980010bce010c0f5859b0b2e166405680f50356182c307818b0242051a0c5cbad00222a420a3c23d04e6057473140ad815a04e40a985e7008607ac2cb85e502d2107430781471fc603a475c414781f2061409082e5117e017c0a382b103122ba20a9c5e708223792056c1e103d6165c2f385e50ac602b40a983ad03f105a60f580151d39054e2b18567001a1cd436a80430c1e180c0a9800d0e6a158c1d68ff50ca205547c941538b32003439a859d0ac619440a98169075a3fd40aa8f2482d316f42b18581031600b43cb88110cc20eb47fa83b31f21054e2b183ad1fea054a056c5970bce02b40f5917103f103d67c3815d1d3902b62f391710bca05a4172841d0c1e0a7c2f381e103d604e42ce81bf01ea183c3058411015a131c57d41bf800200b43cb864b044e03a40df815d1d4e39da0dfcecd037e3cfa113ce5902ba3ac20fcc01502aa3a5a0b4c5e70bca061400441539cf205747a041398b2e04e42cd81530cb2116420c843e827319642f285e7027205a40a9822703f22b52113c1390a4a061409c8257182905a60b485e7044e064409c824e844f19640a981f9883223520c0c1f9156105a60a985e7027216742cb8599030a05a42be8329044e392421082dd19c105a620b810b0226108416e829882a7054c2f38191030a05a20a9c5e70322054c0b4c00d06ed054e0b485e7032204e42ce859702a631c48bc825715c1054e22c859b0b2e16642f385630022039438d873505e20bd47fa81530cd240fc14e818321e203e431b80ab04ae09543cf8a7282a706440a9825704aa29ea0a9c24903c619640a941698bce064409c84590b36165c2cc81a1181e004438d843f15661cd417882f51fea03a412682531639054e0c0815302d23a2a0c0cf6f03023a5a131c15f014a3a1472f914902ae39a2128c52f14fe1e34834424f959a095c60742458bc60b8a120cc2109a2306a11eceed04e63e2a0d5c1ab1f163a840ae8f7a815b183c0564041800237d40208e86835706ac7b981691d1d06ae0c081aa84772ad425f8ab684570ddc173829a844b0cac2a84221850241f210fcdb109a903d607a88d4843b3ee40e740318062003410c8325043a03140eb81151b3235b420b8781093a17fc305860d1f72027c2548395018643fc16b421d825a087408a84e8843b04b4018800d043208742908e4906c2141c05e809f0a05087620b860d074a17fc305851f018636343c08fc121fe086e179852284330ba40968504833b106421741959032065408781a500620834137800d05d2141429f812d033a1cec0a5829a833b17ac77c8e670066067409b40d99a9222a2062c00d01b203140a2c36b0135036600680d9043205141f285210b221e040188fc10942354404f85b4828b036400682191f8e141418e8d990f021e2c04f8fb9109e0a6c716814484331334274841f0a26105c12e813d0bfe182c306819b09fe45e41bd40c5818a086426684e9083e0cd42d84219843213dc290421986222004282409385ee024c1bb42179d9e064c76341ff9d5a064c75a41ab9d32054c75040cd862a))) (q (q (ReplayFast.packedGroup 6 0x8c412640058046037c002801305f6003400c82e90942082c71085c08033037c0118211069600640028013001a00c41f2829b0a0a356c12e81b9217500c606f802304220d2c00c80050026395c1eb80f70a05008e00c800505f60034011854f04f201c429f402380460bec00682e9003208aa011c01905f615cc011800505f6128400c8e45043a1e02011c019000a004c1068023003239143c08fc11f72016a011c45b01960f5a00cc00d011e1d3c002808f001a0512002c0df00320014009800d00460b441308349227e1d1437587a480470dac00280308033001400c8013025201341b5890110aa1e3c02880310096008c009832b001a098444282251c3606c2028c2fb03b6382c0da40058e76012c0098005001a1b9c16e80f3116e0e4c69e404b80460064009832b000a003406181a51a7a037c37382dd011222dc6a485d702fa123c049875b0e7643ba018c01900260bec049890110aa1e3c16b87eb037d008e009820101723f6a00cc0130052003406f84bd0e89004e00680230526008c6d8837501be008c0098211003229fc4218fc1109620ac20b810b1a4602ac7248051009600c4002800d0a5e41a40b9852101920b743c3813f0322197431784530a82092c1038383206237e47c6405180460bec02a404b80320bec0288d23009602d2028c00d02a617ca025c01301be0844018801914fe0244421884d067e3f043b1817500a21ac429785268047004c06f82110046006417d800d0a7a127417b82510a0d008e00980df04221cec02582fb00460e52025c031003200343b685a702ea1e3c3ca884510b629fc1bb91850535008e17d800d05d2128c18380fb058100660068013023a0bec00c82e9034217cc1bb8211064214bc28290690f1e1e0c6cc84cc8033183417d8395206e004c08e837f04220e94390837a8027004c00c8315001a087c29f40138026027c1a9401380260bec00680190a9e14fc39d827906461834058401984a6004e2aa838905f60e5400686e90eae02fc3c74005800a0064062400581be006400281dd03c607842e482fb064e0364009810f205e01640ca842f02d202ac2bc40138026042c00c82fb0046105c6c6860d0f0202841ca4023800a077419381e1009644d4009810b05f6006406c800d0be6033c01183210032003428282fb05d200140ee81e303c21cec14d82090546084c3c081648097004c08586731a26003437b80238526008a009c00503ba0bec00c81e1064e03640f1801b001a047c14c80132185008e006853d015a105a00cc02301be00140ee81c9021609840f08327052a19cc68981c7019e003400281c70046037c0ee81c9021609840f08327052a19cc689853f05f60ba41a18d890b92452c1a481cd003602dc0dc856f0faa00640fb86c9227e156c09490e9119a0a9431781710f0d008e06f8023001a00140f0809a80470d2400281c70b92006c05b81e303c20034378873b0046013429f82530252035c374847d05920c0c025402385f6008c2508fc703ad008e39d8005038e008c13c8071841e02f419b4023800a0774011894310aa1e3c02dd1990355008e17d81b680271bf40804009803617aa002c2fb001203d4004801303d207ac00d8005010a008c06f832901e606bc0498031085e01c2011c2fb0266061c194805a801300343a2801b002602542f585c302ee0022002c013000a006c04a85eb02ee170c08c8009801213ac2e240058de2177c00981eb0036008c00280df06920b1c0e08267024e022407680f311a1008e00981eb0de207a437b802300ee0bec0068031019a034417480e507290346018800d01e217cc0678257034215b41a580d1053503c600981e903d61bc437b802300ee00c406680e501e2105c08581130532111a078c03105f6194407880f58e76061a072c60d0426348a066cf1d1ded01de17d84a3074a07f412b850f00621cec1a580d10a0501c672980e480470bec038902b05320312009c0df001a008c1b180cd042200c400980770e760a6a03bc02306c603341088031002603d417d873b0a060dac37b836901ee0f5c25e82710c1a105c0858383052e040403b824681ef0c94380825d0272391207ac2fb0e760b02009c21105f6003406884a301ea0e541948ffb08de082c074801281eb0bec00682e901f60c1a068c71f001a0d1c6ad8e0b01fa1e3c3ca884510b60ddc3fb81d0819b008c066873b05b21bc41658129009a0c2c0728363058e07b40cd825b01a1039617d84a107ae052c107404d85f6003402682e881a3044c289813c819b008c39d82fb01260dac06881b701990346049803101a203940cd81ec81a3024c17d89010f1e03442a78e0b04f1034604989010f1e215417d8573039e1d5c70580d081cb144c17d803101ee0394298814b03f2083a072c5030d560f5a066c54f04f2148c2aa8d510f1a1fda049c2fb001a0ba410c804d8536052c29f402386c604441b5804d045a04a40f682fb034a008c08c88d904220fb4049810b019e441420b83430c1a1552049c11106d60134185800d04c20c9c866404d82220dac0f681190422013419481a70126101446688850b8602e4446409386d601340888211001a033417d85d9023240a400d82c50596225c0cc82830376024c2ab819d084101360888211001a03341b581ed02321c948ce80e5009a040417d800d0bb2) (ReplayFast.packedGroup 6 0xce42c280710a6209542f88e070db62c448c2862f08fe03245a1804517c1003e18b802305f6003c52a8caf04aa381c0638b4f20222fa2006c3171a020062004c051000a012c7d590fd086202ac07980330b760024082800d235a439403f805f0026008c02082fb0cb2095c691803913c5004e01181a105fe08ea006c02300a2012c7d58005086203cc2dd8009020a402c3a3812b0a5a0304055808909f643f4270803d00d204240948673001a008c17d811503ae004c0d08d7b1569004e0168012801b008c17d8d13034203740ef40098096001421880f3025643f4060919d024203a404484fb09c201447d580230a5a402c004803d05ca45f400686591dbd00260258005201604ac00d852d024216ec019802305f646b43d3807f03da0b94006804d218e127c0188008809b09a417d8205087a3fdc004c00902c100fe18084168003000401f80050096025473f4039867234044304001800a012c000809500f900060028095009600fc02d80391cd61264035800503b239dc026829f000101362df81a2800300fc02580391cd6079c000805b093201ac00281d91cee16fc02c81a88073012c01f805b000a00e473b85bf00da01340f3800100b206a4248830880b31bf4036804b0fc21f9c824910d0ef643541178e9f0c921fbc02c8e9d05ca08542c7826f033d013602d804b007e00e473b806d0b7e001414f82b7009a068a01fc06502b2021402d804b00fa1bf402e8d7f00be01bc0f3845f00020a2c0ec8f11007e3c0202ec0650096021403e86fd00b60184002805d03ce00046fa81370ed61da48249079000a0bec0a684910352008c2a6904680bb012c01c829f056e01740f38df480bb012c02e87e31e8d01be14f804b03ce37d43f1805d1e260ad4780405d80c201740024065810a012c019804b02b23c0c025882502b63b7a02ed0b51d4d016e02580531d2600cc0ac815b1e1620947764053812a0012005c005012a17a4025812b001601f2027cbc9185628ac40981a0809b3a8c24b8e928093017407c404584960d440ea4041864a0c5c0d0403b80e2380c1d580b70b1100d643287c91f7214c47038d331c2e0504127850917ad00ce1fb805a801f003c2c2402f9842288c0b68bc0805b13641b7402b984a2af42118c18804f04ac03e800b0072041c1614019897e075a00ac2fb1431003623a825701510026011839f004e15ac2bb400580320014004804922a20034019400580320024024802d0056012c00c80f3000a3cbc00a8229012e05ec0c48af0805b002400c804922a100ae04f8ff50731004e18b8304801b002407f8018800b006400480ff0012003400290e103dd001600c8009006a03cc024805100960e648a885670ac6053c00284410cd21bcc009808f110a428c146400d801200640248073005a072c34c8071006a014407780ed005600bc240889107de102433480130732159c019823f04861cac006403380960a32016c0090032012c01a80f300e201241cc91510ac6053c33484b080330024025801901f2013c8708399227a158c056807c80330064004903100f6410c87081f080330024025807d0b360bec00c839900a60ed4025808102f6017c0c88c8a80330024025807d0b360bec1cc808b0012166c1cc90e105f6038400c84b50102062409490bf03ae1ebc64780fd197100568708009802a00b400485c700660a740224033809a0052004c02d0012012c02d80ed1d9a0554763402d802a002402580a502fe00b402d91391cb500b60af80a5002a002407683eb1d890056004804b02560054052814901da3b2200ac04b02560024076821680130054064804b007604ac07c8045014a05fc131817b009604ac02d85c700121b848748e6900661bd437d8e91005a19840204045809604ac02d85c7001203e402290e90dfa0bba022c04b0256016c8a4805e8077012c03a803b00ca01140f4800080cb012c1f9404580ea00ec00a823302aa019402580f300de16b42e381c3008a3ac2037c079007700ec03a804b012602c40ab80a103ca0004037819301321e84786406f802a012c7ba8f1f01e61e8c03781fe8133012c03a80a103ca000400a823300ca064c7cc85bd01e6070c0ff80458f46412406a403b808a41ac0258075009a005401d8f751e3e02843d180f303ca412409281fe8077012c03a804d002a08cc0c98f0d014203cc0f281ff0002026401d80d301a901d603a804d87d6012c0f5804c80eb052405280150096024c03a80f31d5e026411c81c51efd01e6004804b07d6026a00ac04b00f2005405a80a502923cec0f58f34816b012c00a8f3903263d0c0f58f36802b02d479c80151ced02d6052817f1ce901e6025807903c640c404940b19dd6064c7784079809604ac03c80090dfa00ca056d0310cd207c204dc6fd0099016e0c181468033016c04f80188127026c0a480928137026c0af80a51ed9026e04d8f7481433d340c98f58813705547c2409382d6064c7b5409180a2058c7f2400b83e6002c0fa4033806602940bf8e7a80d301c4887404d80d2057c02640699e9a05547aa400580d20012047c4c90009007600e800481134014002407781c60012038c5330009016e29a800480b31cf400240558a8a0012028c515000901360528f4a8097152c0024031a0421392011c185000900661ac815c802715ec002400d848e)) (q (ReplayFast.packedGroup 6 0x1f2c0058777001a002450d80070b09002617d800903ae000c6cd878b109e0c5c43884571489003617d80090016003c0eb400b8022007c17d81d71b361e0c3e58021046d002600580a30011002e17d81d71b361e2c427800a80130bec0018a4704ae278c004800d1411002e17d81d700061f64285800d13f9002600182fb0fba0374003c01706cd0016008848a8007008c17d800b000a289400580230006068420a8008800b002c011800303420c9428980090bfe001438f841709ba04542c64005800a002c0118003034200242ff8417007e045404f8c2a800b00140058023000606842638db1184d0016009800b0046000c0d080090bfe001453f884d0ec6210c7e08d23082e00dc23a810b01560c942898591021a306c297875720d22c7c0038bc3185e233445f8029037a015a009c00b0046000c0d080090bfe29fc426876305f6164451240038016008c17d8011003e005451289d5145e0b8c3c08fb900061ed450640038046002402580130146001400f90f30c2a004438485ff0006062c09183a90da6006a00ac019002a008c00f800b09a230ba00dc4b5012a14b40134019802a004c05180090c360044005802302da00643c0801b01fa0b9c7df8129019200745e18b1f0316114436984ba803b004c05180090022002c01182e31c822a7453a8a89011a062a00dc0110016008c22a8c1a80330d1c038802305f63f047dc86db162243b48cc919708fe03240178b1d0c5e011200ac01f01460044388800b00460bec03b8c2b145631041718781234e3082009c0110016008c00f8013156e309c17187811f72002c01182fb0275004e263800b004612fc0518c2a80030e742248000801700242ff800b0026005404f8d9b0f061f2c3c287b7022a0c5c17d8585082e2194175836704ae29b44f181170052282200ac013001600242ff81150a1a366c3c187cb062e0bec20b85d110ca29c2009c00b00220bec00f81150a1a16142e88339046d002e005831705f634040eb400b8016004c00a801b00320c5c6568009004600343a388650f923f0400e8bef04c21b4446682d30bde1e940cb401d9a0a3242005c013002a006c65680090b3e05f4029801d0d221be4005401d80aa00242ff800300460bec025870d08fe1adc41c8265012212cc3a380c3065616e402440138032004c3e4907c8027007400c801f00121c6400d80eb00aa3f0400980090c2a1c242ff8003000a012c01283ef08fe036c1d480950a5a01f2012c02502462fc46828c92804b0014025887f01b500760088023018d006e17d81d7002a008c00d8cad0022031a00dc339000a006c00f8bad0fae1e7c26c80ab044203243c3401b8036001418b81210672012c2978255015e1f945d78b5717e21e7c07788bf044202ac0238608803700246488c930c36004a00cc2fb03ad005617d81d70672088c004400f84ae006a006c2e100150026007800d0046002400a81a10146009200ac02305f616443c08fb9004a027c25f813a801300140258015029e0144865800f022a0034004838f00460bec00c809f003e04d40d08d6d009e308200cc0050096005468e8051088210040a790cb001e14340068009071e008c17d801905c61e043c58fb9109e1fdc0d080a3003a0bb45118e2d1fda283434e8142803b13446204019802a003c006802305f600747e08019157a28bc61280110eae0b3c87f8b2680330034007804b002a347400e8fb900a21104200850d00460bec1768a2313aa38b47f68a0d0d3a006200ec0230f0216440d080110146134403b4015801e143408a800d00460bec05580c302ce1e047dc8015003a275455e834721da2aca00ec009001a003c08a850d0156059c3c5884f085202ec0798005071a0e3c028802300961fdc0d080a3003a01f401d802589a2029a00ec00900a20014007811500aa1c2421480e9071e10441f180010cb2000c27e81031d7a3bbc25f8066802b143405581670f16213c0618023013e007c0d080410f82105c3068aba801f0034011800f003e068400a80ab0186348c3068ab4802b001400482fb03ae008c006800f183614bc025801f03420e3c1c6809f185639245bd80510882432c0a784010812005458f82531a7a2ad200ac023003e0684289870105f6075c87f8ab50fee18344218fc10f8641a45e1849f026a027424a8c26801f008c006892705f6075c617800f156a004406181a1183602f40d98b7b21fe2c7a007c00d000a00240118c2f05f6075c0078c270b1a306c34d8ddd232e0b9c094812d0192215458f8bc3108a1fdc0d087090f0e01c400280f30852010c0e98082801f0bec0eb800d004630bc0978150801b0c5c0028009071a0bec006800f003e00540eb88650f923f0400e802519220ce412a813116aa04a445580e700d2049a012c2fb002a0c5c0eb88650f961e0c3e483390e02391412b818f00c62b6412f8b9e803b0bec0eb898d195a018c6454015801e007c04f82fb001a161417583350672095c00d91790336046c00a881b0052280a00ac009000a0e3404f889d0032134400a401b85f627846d889e280330014004838f00a2012c061801d2196021a007c2fb000a008c00781d70b0a18dc361833b04ae279423b81ac801f0014004838d05f6003400780130672161418b88650f9600946498063197600441444013862e21943e48fb91f82) (q (ReplayFast.packedGroup 3 0x142988631230a3efc201845d10b200043b0400b800a000c0118c0f182209140c04009800e000c01181a100123064305803e80130014001802302de303c60891851b4e1642003c00506720c5c00180070e0219c434a85850f92063c0fd4007800e007c00283390006161463d80050672161400385ed0fba007c5758bad005209545aa4007800a0ce418b85850016001c004400b800a0c5c43287c91f720ce400185850016003470b8c6a801b000c63e400b8022001419c8585016617b45764009800a000c01180351911001e0598cba800b0bec0eb8003022a008c0038a2107f600140d0400785f6075c0018d9b0f06) (ReplayFast.packedGroup 2 0x28001000e000c011809f003e23d2002c001000e008c0048423000a027c00f8abb034236c455a4005800a155c01180110342000c04f828707f62c7c0148474801300040038023013e007c47b4001800e000c01180090022028c015800b0482)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31101 : (runProg 6 (evenMask 217) (s31101,get4 s31101 0) p31101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31101 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z5240 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨(R u56 Z2736 56),Z6560,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4227 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z5809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z6834 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),(R Z5513 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6018,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7324,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4639 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1723,Z5605,Z1723,Z1723⟩,⟨Z2522,Z6270,Z2522,Z2522⟩,⟨Z3451,Z7761,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨Z1947,(R Z5729 u103 103),Z1947,Z1947⟩,⟨Z2780,Z6610,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z4318,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,(R Z5446 u103 103),Z1374,Z1374⟩,⟨Z2205,(R Z5831 u103 103),Z2205,Z2205⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4522 u103 103),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5536,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2384 45),Z6080,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3232 u64 64),Z7531,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4666 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1784,(R Z5626 u103 103),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6384,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,Z7835,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,Z5279,Z1191,Z1191⟩,⟨Z1974,Z5751,Z1974,Z1974⟩,⟨Z2831,Z6674,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z286 72),Z4358,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1404,(R Z5465 u103 103),Z1404,Z1404⟩,⟨(R u44 Z2248 44),Z5860,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3033,Z7087,Z3033,Z3033⟩⟩,⟨⟨Z555,Z4551,Z555,Z555⟩,⟨(R u29 Z1566 29),Z5558,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u128 Z2469 128),Z6134,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3303 128),Z7601,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4704,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1823 44),(R Z5655 u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2600,Z6434,Z2600,Z2600⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3963,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),Z5300,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2036 56),Z5780,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u49 Z2895 49),Z6755,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4410,Z340,Z340⟩,⟨(R u84 Z1454 84),(R Z5486 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R Z7243 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4596 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5579,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z6196,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7720 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1024 84),Z5219,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1845,(R (R Z5680 u103 103) u106 106),Z1845,Z1845⟩,⟨(R u84 Z2664 84),(R Z6518 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),Z5245,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z5714,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2746 56),Z6572,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4236,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1348,Z5432,Z1348,Z1348⟩,⟨(R u44 Z2150 44),Z5816,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2979,Z6842,Z2979,Z2979⟩⟩,⟨⟨Z455,Z4490,Z455,Z455⟩,⟨(R u93 Z1496 93),Z5520,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z6030,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7360,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z830,(R Z4647 u103 103),Z830,Z830⟩,⟨Z1736,(R Z5609 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6282,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,Z7772,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1144 u88 88),Z5263,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1957,(R Z5733 u106 106),Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z6618,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z244,Z4332,Z244,Z244⟩,⟨(R Z1381 u28 28),Z5451,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2232,(R Z5838 u106 106),Z2232,Z2232⟩,⟨Z3016,Z6950,Z3016,Z3016⟩⟩,⟨⟨Z512,(R Z4526 u106 106),Z512,Z512⟩,⟨(R u93 Z1528 93),Z5542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z6088,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z922 84),(R Z4670 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1799,(R Z5631 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2558 113),(R Z6406 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1196 u88 88),Z5284,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1984,Z5759,Z1984,Z1984⟩,⟨(R (R Z2837 u103 103) u120 120),Z6682,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1409,Z5471,Z1409,Z1409⟩,⟨(R u44 Z2253 44),Z5867,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3038,Z7131,Z3038,Z3038⟩⟩,⟨⟨(R Z559 u76 76),(R Z4560 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),(R Z5563 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6150,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3313 128),Z7625,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R u84 Z968 84),Z4724,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1827 44),Z5660,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4202,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),Z5305,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),Z5788,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2927 113),Z6769,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4426,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1469 29),(R Z5491 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z5990,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u44 Z3066 44),Z7248,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4612,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5587,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2509 113),Z6212,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z7730 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1031 84),Z5226,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1851,(R Z5687 u106 106),Z1851,Z1851⟩,⟨(R u84 Z2674 84),(R Z6526 u28 28),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1106 24),Z5249,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1924,(R Z5718 u106 106),Z1924,Z1924⟩,⟨Z2751,Z6584,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z180 72),Z4247,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1353,(R Z5436 u106 106),Z1353,Z1353⟩,⟨Z2189,(R (R Z5821 u103 103) u106 106),Z2189,Z2189⟩,⟨(R Z2993 u106 106),Z6846,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4502,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6048,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3158,Z7374,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4651 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1754,Z5616,Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,Z7791,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1149 24),(R Z5269 u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1964,Z5738,Z1964,Z1964⟩,⟨(R u56 Z2795 56),Z6654,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4340 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1386,Z5455,Z1386,Z1386⟩,⟨(R Z2237 u108 108),(R Z5844 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3023,Z7001,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z522 12),Z4535,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1552 u78 78),Z5546,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2398 45),Z6096,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z7553,Z3263,Z3263⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨(R Z1814 u103 103),Z5640,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1203 24),(R Z5289 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1995,(R Z5767 u103 103),Z1995,Z1995⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6692,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z320,Z4384,Z320,Z320⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5939,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3044,Z7148,Z3044,Z3044⟩⟩,⟨⟨(R Z563 u76 76),Z4572,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5567 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6162,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,(R Z7692 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),Z4732,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R Z6498 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4213,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1317,Z5312,Z1317,Z1317⟩,⟨(R u72 Z2069 72),(R Z5794 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2942,(R Z6795 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4449,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1484 93),Z5496,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5998,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3083 128),Z7266,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4620,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z7737,Z3359,Z3359⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5230,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1860,(R Z5692 u106 106),Z1860,Z1860⟩,⟨Z2705,Z6538,Z2705,Z2705⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5255,Z1114,Z1114⟩,⟨Z1937,Z5724,Z1937,Z1937⟩,⟨Z2770,Z6592,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨(R u44 Z2198 44),(R Z5826 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2997 u106 106),Z6853,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z476 14),Z4512,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1504 29),Z5532,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6062,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3195 128),(R Z7512 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1762 u106 106),Z5622,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2550 113),Z6372,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,Z7806,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3855,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z5275,Z1167,Z1167⟩,⟨Z1969,Z5744,Z1969,Z1969⟩,⟨Z2803,Z6662,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z276 72),Z4349,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1400,Z5459,Z1400,Z1400⟩,⟨Z2241,(R Z5851 u106 106),Z2241,Z2241⟩,⟨Z3029,Z7012,Z3029,Z3029⟩⟩,⟨⟨Z531,Z4546,Z531,Z531⟩,⟨(R u29 Z1556 29),(R Z5551 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R Z6126 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3296 128),Z7589,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z936,Z4699,Z936,Z936⟩,⟨Z1819,Z5646,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z5295 u106 106),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2030,(R Z5772 u106 106),Z2030,Z2030⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6723,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4392 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1446,(R (R Z5481 u103 103) u106 106),Z1446,Z1446⟩,⟨(R u45 Z2297 45),Z5962,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,Z7184,Z3048,Z3048⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4588,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1594 93),Z5574,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),Z6184,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3321,(R Z7706 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z1017 84),Z5213,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1835 44),Z5674,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,(R Z6510 u28 28),Z2628,Z2628⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1330 u28 28),Z5422,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2083,(R Z5799 u106 106),Z2083,Z2083⟩,⟨Z2953,Z6814,Z2953,Z2953⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4458,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1488 93),Z5502,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6010,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3091 128),(R Z7309 u28 28),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4626 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6256,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3375,Z7744,Z3375,Z3375⟩⟩,⟨⟨(R u29 Z1044 29),Z5236,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z5700,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6550,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1077 93),Z5241,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R Z5709 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2737 56),Z6562,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z139,(R Z4228 u106 106),Z139,Z139⟩,⟨Z1345,Z5429,Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z5810,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2970,(R Z6835 u28 28),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R Z5514 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6020,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7345 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4640 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1733,Z5606,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7764,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1141,(R Z5260 u103 103),Z1141,Z1141⟩,⟨Z1948,(R Z5730 u103 103),Z1948,Z1948⟩,⟨(R Z2781 u120 120),Z6612,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R Z5447 u106 106),Z1376,Z1376⟩,⟨Z2209,(R Z5835 u103 103),Z2209,Z2209⟩,⟨Z3009,Z6861,Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4523 u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),Z5537,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6082,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3233 u64 64),Z7534,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4667 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1787,(R Z5627 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,Z7837,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1192,Z5280,Z1192,Z1192⟩,⟨Z1975,Z5752,Z1975,Z1975⟩,⟨(R (R Z2834 u103 103) u120 120),Z6676,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z4360,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1406,(R Z5466 u106 106),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5861,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3034,Z7099,Z3034,Z3034⟩⟩,⟨⟨Z556,Z4553,Z556,Z556⟩,⟨(R u29 Z1567 29),(R (R Z5559 u103 103) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),Z6138,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3306 128),Z7606,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4707,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R Z5656 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4194,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),Z5301,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2038 56),Z5781,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2901 49),Z6756,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z343,Z4414,Z343,Z343⟩,⟨(R u84 Z1457 84),(R Z5487 u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,(R Z7244 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5580,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2506 113),Z6198,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7721 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1025 84),Z5220,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,(R Z5682 u103 103),Z1847,Z1847⟩,⟨Z2668,(R Z6520 u28 28),Z2668,Z2668⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1091,Z5246,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5715,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),Z6578,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u72 Z174 72),Z4242,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1349,Z5433,Z1349,Z1349⟩,⟨(R u44 Z2151 44),(R (R Z5817 u103 103) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2985,Z6843,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z6034,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7362,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1737,Z5612,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,Z7773,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1145 u88 88),Z5265,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1960,(R Z5735 u106 106),Z1960,Z1960⟩,⟨Z2785,Z6620,Z2785,Z2785⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨(R Z1383 u28 28),Z5452,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2233,(R Z5840 u106 106),Z2233,Z2233⟩,⟨Z3018,Z6951,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z515 12),(R Z4527 u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z6090,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3242 128),Z7542,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4671 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1800,(R Z5633 u106 106),Z1800,Z1800⟩,⟨Z2574,(R Z6408 u28 28),Z2574,Z2574⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1197 u88 88),(R (R Z5285 u103 103) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,Z5760,Z1987,Z1987⟩,⟨(R (R Z2838 u103 103) u120 120),Z6683,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z314,Z4381,Z314,Z314⟩,⟨Z1410,Z5472,Z1410,Z1410⟩,⟨(R u44 Z2254 44),Z5868,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3041,Z7132,Z3041,Z3041⟩⟩,⟨⟨(R Z560 u76 76),(R Z4562 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),(R Z5564 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6154,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7688 u28 28),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u84 Z969 84),Z4726,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,Z5661,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4206,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),Z5306,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2047 56),(R (R Z5789 u103 103) u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),Z6771,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4442 u106 106),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1473 29),(R Z5492 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5992,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3079 128),Z7249,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4614,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5588,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2510 113),Z6214,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z7733,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1035 84),(R Z5227 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,(R Z5688 u106 106),Z1854,Z1854⟩,⟨(R Z2675 u120 120),(R Z6528 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1107 24),(R Z5250 u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1931,Z5720,Z1931,Z1931⟩,⟨Z2754,Z6586,Z2754,Z2754⟩⟩,⟨⟨(R u84 Z183 84),Z4248,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1354,Z5437,Z1354,Z1354⟩,⟨(R u44 Z2191 44),(R (R Z5822 u103 103) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2994,Z6848,Z2994,Z2994⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4506,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6050,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3181 u64 64),Z7375,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4652 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u106 106),(R Z5617 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2531 49),Z6366,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z7792,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1154 24),(R Z5270 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1966,Z5740,Z1966,Z1966⟩,⟨(R u56 Z2796 56),Z6656,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4342 u106 106),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1394,(R Z5456 u103 103),Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R Z5845 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3024,Z7004,Z3024,Z3024⟩⟩,⟨⟨Z524,Z4536,Z524,Z524⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6106,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 Z3291 128),Z7559,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z927,Z4682,Z927,Z927⟩,⟨Z1815,Z5641,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5291 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1996,(R Z5768 u106 106),Z1996,Z1996⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6694,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z321 u8 8),Z4386,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1441 84),Z5476,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5954,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3045,Z7165,Z3045,Z3045⟩⟩,⟨⟨Z564,Z4580,Z564,Z564⟩,⟨(R u93 Z1591 93),(R Z5569 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),Z6170,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,(R Z7693 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z979,Z5209,Z979,Z979⟩,⟨(R u44 Z1832 44),Z5669,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),(R Z6500 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4214,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5418,Z1327,Z1327⟩,⟨(R u72 Z2071 72),(R Z5795 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2946,Z6798,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4450,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z5497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6000,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3085 128),Z7279,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4622 u103 103) u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6242,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3366,Z7738,Z3366,Z3366⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z5232,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1863,Z5695,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5256,Z1128,Z1128⟩,⟨Z1940,(R (R Z5725 u103 103) u106 106),Z1940,Z1940⟩,⟨Z2777,Z6594,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z200 1),Z4313,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1358,Z5442,Z1358,Z1358⟩,⟨(R u44 Z2199 44),(R Z5827 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2998 u106 106),Z6857,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z478 14),Z4513,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6066,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u128 Z3197 128),(R Z7514 u28 28),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z883,(R Z4662 u106 106),Z883,Z883⟩,⟨(R Z1763 u106 106),Z5623,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2551 113),Z6378,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3491,Z7808,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1174,Z5276,Z1174,Z1174⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨Z2804,Z6664,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z277 72),Z4350,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u44 Z2243 44),(R Z5852 u106 106),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3030,Z7029,Z3030,Z3030⟩⟩,⟨⟨Z550,Z4547,Z550,Z550⟩,⟨(R u29 Z1557 29),(R Z5552 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R Z6128 u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3297 128),Z7591,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨Z953,Z4700,Z953,Z953⟩,⟨(R u44 Z1820 44),Z5650,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z5296 u106 106),Z1254,Z1254⟩,⟨Z2032,(R Z5773 u106 106),Z2032,Z2032⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6738,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u72 Z331 72),Z4402,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 Z1448 84),(R Z5482 u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2299 45),Z5966,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,Z7207,Z3049,Z3049⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4590 u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1595 93),Z5575,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2500 49),(R Z6190 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3325,(R Z7707 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1018 84),(R Z5215 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1836 44),Z5675,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u56 Z2645 56),(R Z6512 u28 28),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4222 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,(R Z5423 u103 103),Z1335,Z1335⟩,⟨(R u45 Z2084 45),(R Z5800 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,(R Z6829 u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4462,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1489 93),Z5506,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3093,Z7312,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z755 80),(R Z4628 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6258,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3382,Z7745,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z1056 29),Z5237,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1868 u108 108),Z5701,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),Z6554,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1082 93),Z5242,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),(R Z5710 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,Z6564,Z2742,Z2742⟩⟩,⟨⟨Z141,Z4234,Z141,Z141⟩,⟨Z1346,Z5430,Z1346,Z1346⟩,⟨(R u44 Z2139 44),Z5814,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2973,Z6839,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),(R Z4486 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5515,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z6022,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7348 u28 28),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4642 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1734,Z5607,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6274,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7770,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R Z5261 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1950,(R Z5731 u103 103),Z1950,Z1950⟩,⟨(R Z2782 u120 120),Z6614,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4326,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨Z2229,(R Z5836 u103 103),Z2229,Z2229⟩,⟨Z3011,Z6876,Z3011,Z3011⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4524 u103 103),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5540,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2386 45),Z6084,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3234 u64 64),Z7535,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4668 u106 106),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1788,(R Z5629 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2556 113),Z6390,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7844,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1193,Z5282,Z1193,Z1193⟩,⟨Z1976,(R Z5753 u103 103),Z1976,Z1976⟩,⟨(R Z2835 u120 120),Z6678,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z292,Z4364,Z292,Z292⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5862,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3035,Z7128,Z3035,Z3035⟩⟩,⟨⟨Z557,Z4556,Z557,Z557⟩,⟨(R u29 Z1568 29),(R Z5560 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6146,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z7608,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4708,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,Z5657,Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4196,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),Z5302,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨(R u49 Z2907 49),Z6760,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4416,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1462 u76 76),(R Z5488 u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2315 109),(R Z5986 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u44 Z3055 44),(R Z7245 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4602,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u80 Z1644 80),Z5585,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6202,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7723 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1029 84),Z5221,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1848,(R Z5685 u103 103),Z1848,Z1848⟩,⟨(R u84 Z2669 84),(R Z6522 u28 28),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z5716,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2749 56),Z6580,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u84 Z177 84),Z4243,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1350,Z5434,Z1350,Z1350⟩,⟨(R u44 Z2152 44),(R (R Z5818 u103 103) u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2987,Z6844,Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4495,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1498 93),Z5522,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6038,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7371,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4649 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1750,Z5614,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z6358 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,Z7782,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R Z1147 u88 88),Z5266,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,(R Z5736 u106 106),Z1962,Z1962⟩,⟨(R Z2786 u120 120),Z6622,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z255 14),Z4336,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1384 u28 28),Z5453,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2235,(R Z5841 u106 106),Z2235,Z2235⟩,⟨Z3020,Z6993,Z3020,Z3020⟩⟩,⟨⟨(R u12 Z518 12),(R Z4528 u106 106),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1533 93),(R Z5544 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6092,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3245 128),Z7543,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4672 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1812 u103 103),(R Z5636 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1198 u88 88),(R Z5286 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1990,(R Z5763 u103 103),Z1990,Z1990⟩,⟨(R Z2839 u103 103),Z6684,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,Z4382,Z315,Z315⟩,⟨Z1411,(R Z5473 u103 103),Z1411,Z1411⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5899,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3042,Z7137,Z3042,Z3042⟩⟩,⟨⟨(R Z561 u76 76),(R Z4564 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5565 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),Z6156,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),(R Z7689 u28 28),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨(R u84 Z970 84),Z4730,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u44 Z1829 44),Z5662,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),(R Z6494 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4210,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,Z5310,Z1304,Z1304⟩,⟨(R Z2052 u8 8),(R Z5791 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2934 113),Z6775,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4443 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1476 29),(R Z5493 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5994,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,Z7257,Z3080,Z3080⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4616,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1659,Z5589,Z1659,Z1659⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,Z7735,Z3353,Z3353⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z5228 u106 106),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1856,(R Z5690 u106 106),Z1856,Z1856⟩,⟨Z2681,Z6534,Z2681,Z2681⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),Z5252,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1934,Z5722,Z1934,Z1934⟩,⟨Z2768,Z6588,Z2768,Z2768⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4250,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1355,Z5438,Z1355,Z1355⟩,⟨(R u44 Z2192 44),(R Z5823 u103 103),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2995 u106 106),Z6850,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4510,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1502 29),Z5529,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6052,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),Z7390,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4654 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5618 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2532 49),Z6368,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z7803,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1155 24),Z5272,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1967,Z5741,Z1967,Z1967⟩,⟨(R u56 Z2797 56),Z6658,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4344 u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1395,(R Z5457 u106 106),Z1395,Z1395⟩,⟨(R Z2239 u108 108),(R Z5846 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3026,Z7010,Z3026,Z3026⟩⟩,⟨⟨Z525,Z4542,Z525,Z525⟩,⟨(R u29 Z1554 29),Z5549,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6114,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u128 Z3293 128),(R Z7578 u28 28),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z928,Z4686,Z928,Z928⟩,⟨(R Z1817 u103 103),Z5644,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6418,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5292 u106 106),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1998,(R Z5769 u106 106),Z1998,Z1998⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6696,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4388,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1443,Z5478,Z1443,Z1443⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5958,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3046,(R Z7177 u28 28),Z3046,Z3046⟩⟩,⟨⟨(R u12 Z567 12),Z4584,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1592 93),(R Z5570 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),Z6178,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,(R Z7697 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z980,Z5211,Z980,Z980⟩,⟨(R u44 Z1833 44),Z5671,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),(R Z6502 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1328 u28 28),Z5420,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u72 Z2074 72),(R Z5796 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2947,Z6808,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4451,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1486 93),Z5500,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,Z7285,Z3087,Z3087⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4623 u103 103) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6252 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3372,Z7742,Z3372,Z3372⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5233,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1865 u108 108),Z5696,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6546,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z5257,Z1138,Z1138⟩,⟨Z1943,(R Z5726 u103 103),Z1943,Z1943⟩,⟨Z2778,Z6606,Z2778,Z2778⟩⟩,⟨⟨(R Z218 u13 13),Z4314,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1359,Z5443,Z1359,Z1359⟩,⟨Z2203,(R Z5829 u103 103),Z2203,Z2203⟩,⟨Z2999,Z6858,Z2999,Z2999⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4516,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5534 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2382,Z6070,Z2382,Z2382⟩,⟨Z3209,(R Z7520 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R Z904 u20 20),(R Z4663 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1765,Z5624,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6380,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z7810,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R Z5277 u103 103),Z1186,Z1186⟩,⟨Z1972,Z5746,Z1972,Z1972⟩,⟨Z2807,Z6666,Z2807,Z2807⟩⟩,⟨⟨Z283,Z4351,Z283,Z283⟩,⟨Z1402,Z5463,Z1402,Z1402⟩,⟨(R u44 Z2245 44),Z5854,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3031,Z7048,Z3031,Z3031⟩⟩,⟨⟨Z551,Z4548,Z551,Z551⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6130,Z2435,Z2435⟩,⟨(R u128 Z3300 128),Z7593,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z954,Z4702,Z954,Z954⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5297 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2033 56),Z5774,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6753 u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z4403,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u84 Z1450 84),(R Z5483 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2303 45),Z5968,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3050,Z7211,Z3050,Z3050⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4592 u103 103),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1604,Z5576,Z1604,Z1604⟩,⟨(R u49 Z2502 49),(R Z6192 u28 28),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3327,(R Z7708 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1019 84),Z5216,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z5677,Z1837,Z1837⟩,⟨(R Z2652 u20 20),(R Z6514 u28 28),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4224 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,(R Z5424 u106 106),Z1336,Z1336⟩,⟨Z2107,(R Z5801 u106 106),Z2107,Z2107⟩,⟨Z2959,(R Z6830 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1490 93),Z5508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6014,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3096 128),Z7316,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4631 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5602,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6262,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3385,Z7746,Z3385,Z3385⟩⟩,⟨⟨Z1065,Z5238,Z1065,Z1065⟩,⟨(R Z1869 u108 108),Z5705,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,Z6556,Z2731,Z2731⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1083 93),Z5244,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1886 45),Z5712,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2745 56),Z6570,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4235,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1347,Z5431,Z1347,Z1347⟩,⟨Z2146,Z5815,Z2146,Z2146⟩,⟨Z2976,Z6840,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R Z4487 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6024,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7354,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4644 u103 103),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6278,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,Z7771,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u88 88),Z5262,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,(R Z5732 u106 106),Z1956,Z1956⟩,⟨(R Z2783 u120 120),Z6616,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4329,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z5449,Z1380,Z1380⟩,⟨Z2230,(R Z5837 u103 103),Z2230,Z2230⟩,⟨Z3015,Z6907,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4525 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6086,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3235 u64 64),Z7540,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4669 u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,(R Z5630 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6394,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3503,Z7846,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1195 u88 88),Z5283,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1983,Z5756,Z1983,Z1983⟩,⟨(R (R Z2836 u103 103) u120 120),Z6680,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4372,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1408,Z5470,Z1408,Z1408⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5866,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3037,Z7129,Z3037,Z3037⟩⟩,⟨⟨Z558,(R Z4558 u103 103),Z558,Z558⟩,⟨(R u29 Z1569 29),(R Z5561 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),Z6148,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7610,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨(R u84 Z967 84),Z4722,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1826 44),Z5658,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4200,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),Z5304,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2042 56),Z5787,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),(R Z6768 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4420,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1468 29),(R Z5489 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),(R Z5988 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3060 44),(R Z7246 u28 28),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4604,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u128 Z1645 128),Z5586,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2508 113),Z6210,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z7725 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1030 84),Z5225,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1850,(R Z5686 u103 103),Z1850,Z1850⟩,⟨(R u84 Z2670 84),(R Z6524 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1096 24),Z5248,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1920 u103 103),(R Z5717 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2750 56),Z6582,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4246,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1351,(R Z5435 u103 103),Z1351,Z1351⟩,⟨Z2156,(R (R Z5820 u103 103) u106 106),Z2156,Z2156⟩,⟨Z2990,Z6845,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z466 14),Z4496,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1499 93),(R Z5525 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),Z6046,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7373,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4650 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z6360 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,Z7789,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,Z5267,Z1148,Z1148⟩,⟨Z1963,(R Z5737 u106 106),Z1963,Z1963⟩,⟨Z2787,Z6624,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z256 14),(R Z4338 u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1385 u28 28),Z5454,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2236 u108 108),(R Z5842 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3022,Z6995,Z3022,Z3022⟩⟩,⟨⟨(R u12 Z519 12),Z4534,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),Z5545,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6094,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3246 128),Z7544,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4675,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1813 u103 103),(R Z5637 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1199 u88 88),(R Z5287 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1993,(R Z5766 u103 103),Z1993,Z1993⟩,⟨(R u56 Z2843 56),Z6690,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z318,Z4383,Z318,Z318⟩,⟨Z1412,(R Z5474 u106 106),Z1412,Z1412⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5935,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3043,Z7146,Z3043,Z3043⟩⟩,⟨⟨(R Z562 u76 76),Z4569,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),(R Z5566 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2492 49),Z6158,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R Z7691 u28 28),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨(R u84 Z971 84),Z4731,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1830,(R Z5665 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z6496 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4211,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5311,Z1307,Z1307⟩,⟨Z2067,(R Z5793 u103 103),Z2067,Z2067⟩,⟨(R u113 Z2939 113),Z6777,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4446,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5494,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2320 109),Z5996,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3082,Z7260,Z3082,Z3082⟩⟩,⟨⟨Z724,Z4618,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6226,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5229,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1857,(R Z5691 u106 106),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6536,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1111 24),Z5253,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,Z5723,Z1936,Z1936⟩,⟨Z2769,Z6590,Z2769,Z2769⟩⟩,⟨⟨Z194,Z4251,Z194,Z194⟩,⟨Z1356,Z5440,Z1356,Z1356⟩,⟨(R u44 Z2197 44),(R Z5825 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2996 u106 106),Z6851,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),Z4511,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5531,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),(R Z6058 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3183,Z7493,Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4655 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6370,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,Z7804,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1158 24),Z5274,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨Z2801,Z6660,Z2801,Z2801⟩⟩,⟨⟨(R Z270 u8 8),Z4346,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z5458,Z1396,Z1396⟩,⟨(R Z2240 u108 108),(R Z5850 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3028,Z7011,Z3028,Z3028⟩⟩,⟨⟨Z528,Z4543,Z528,Z528⟩,⟨(R u29 Z1555 29),Z5550,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6118,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3294 128),(R Z7580 u28 28),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z934,Z4690,Z934,Z934⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3566⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5293 u106 106),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2001,(R Z5771 u106 106),Z2001,Z2001⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6702,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4390 u103 103),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u84 Z1444 84),Z5479,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5960,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3047,Z7180,Z3047,Z3047⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4586,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1593 93),(R Z5571 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z6182,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3320,(R Z7700 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z988,Z5212,Z988,Z988⟩,⟨Z1834,(R Z5672 u103 103),Z1834,Z1834⟩,⟨Z2626,(R Z6504 u28 28),Z2626,Z2626⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4218,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1329 u28 28),Z5421,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5797 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2949,Z6810,Z2949,Z2949⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4452,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1487 93),Z5501,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3089 128),Z7307,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4624 u103 103) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5597,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6254,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3373,Z7743,Z3373,Z3373⟩⟩,⟨⟨Z1042,Z5234,Z1042,Z1042⟩,⟨(R Z1866 u108 108),Z5699,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1139,Z5258,Z1139,Z1139⟩,⟨Z1945,(R Z5727 u103 103),Z1945,Z1945⟩,⟨Z2779,Z6608,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z4316,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨Z2204,(R Z5830 u103 103),Z2204,Z2204⟩,⟨Z3005,Z6859,Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4518,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1507 29),(R Z5535 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6078,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7523,Z3211,Z3211⟩⟩,⟨⟨(R Z905 u20 20),(R Z4664 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1770,(R (R Z5625 u103 103) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,Z7833,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,(R Z5278 u106 106),Z1187,Z1187⟩,⟨Z1973,Z5750,Z1973,Z1973⟩,⟨Z2828,Z6668,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z285 72),Z4352,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1403,Z5464,Z1403,Z1403⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5856,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨Z554,Z4550,Z554,Z554⟩,⟨(R u29 Z1565 29),Z5556,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6132,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3302 128),Z7597,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4703,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3946 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1278,Z5298,Z1278,Z1278⟩,⟨Z2035,Z5776,Z2035,Z2035⟩,⟨Z2893,Z6754,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z334 72),Z4404,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1452,(R Z5485 u103 103),Z1452,Z1452⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5974,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3051,(R Z7240 u28 28),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4594 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5578,Z1606,Z1606⟩,⟨(R u49 Z2504 49),Z6194,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3328,(R Z7719 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1023 84),Z5217,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u44 Z1838 44),Z5679,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2663 84),(R Z6516 u28 28),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4226 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,Z5425,Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z5808,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,(R Z6831 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z5510,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨(R Z3102 u108 108),Z7318,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z776,(R Z4632 u103 103),Z776,Z776⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6263,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,Z7755,Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5239 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),Z5706,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z6558,Z2734,Z2734⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31101 ok31101)
