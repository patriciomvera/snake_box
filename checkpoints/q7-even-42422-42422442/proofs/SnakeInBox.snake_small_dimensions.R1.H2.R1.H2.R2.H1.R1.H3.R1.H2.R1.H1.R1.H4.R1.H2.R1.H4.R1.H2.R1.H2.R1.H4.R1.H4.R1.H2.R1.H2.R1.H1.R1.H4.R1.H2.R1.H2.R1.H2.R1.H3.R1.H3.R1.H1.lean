import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 1153051260938453072) (lf 57349)) (node (lf 29139809902597) (lf 8264898033328603856920) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907571875973) (lf 1130494775867523092) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 9002749779680795328532) (lf 7986798631) (lf 7986798631))) (node (node (lf 40134926082057) (lf 819738699561877528) (lf 40134926082057) (lf 40134926082057)) (node (lf 7181033515) (lf 7379517376979811090472) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947084) (lf 17181925552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7852679251) (lf 140753461493782) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 138551552344110) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 864791188308672558) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879316) (lf 7674521149379438624776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 25636552766) (lf 792724804888477732) (lf 25636552766) (lf 25636552766))) (node (node (lf 100615582834835) (lf 7084234350616960499728) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 7527172407557188288576) (lf 2056371) (lf 2056371)) (node (lf 1024093) (lf 7674512144379207122956) (lf 1024093) (lf 1024093)) (node (lf 3408175) (lf 1044943977013116998) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3342709) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 963853888912736280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963880284776317062) (lf 1130517865746268182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047028777) (lf 7305793440084505690132) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 1008913529116033048) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 8265060171711282511912) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1130538759554515012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13724936101521842143284) (lf 140748628738080) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 79724190736521) (lf 1008906378532118582) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 1135017065582231598) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038151) (lf 738665109437841416) (lf 14967038151) (lf 14967038151)) (node (lf 3416479) (lf 130852890017828) (lf 3416479) (lf 3416479))) (node (node (lf 31337759301641) (lf 810727101253926928) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 9298077857433082495048) (lf 16980123837) (lf 16980123837)) (node (lf 17248821471) (lf 9076680866765797359628) (lf 17248821471) (lf 17248821471)) (node (lf 3375425) (lf 130855037599800) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 7527136356769936703512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 138005219033120) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 1153055654958497812) (lf 7315742765) (lf 7315742765))) (node (node (lf 1140957195) (lf 963862690173468712) (lf 1140957195) (lf 1140957195)) (node (lf 1360121175480811558) (lf 8264952087519248678956) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 794705) (lf 138004683096168) (lf 794705) (lf 794705)) (node (lf 16577781943) (lf 15972368416) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 7379562419573154644020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101239449) (lf 1044931879700856840) (lf 15101239449) (lf 15101239449)) (node (lf 3375377) (lf 1044931881714122790) (lf 3375377) (lf 3375377))) (node (node (lf 1279072873855746060) (lf 7527091316375616405520) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 35738222010401) (lf 138000521560072) (lf 35738222010401) (lf 35738222010401)) (node (lf 1892515) (lf 6125057700878335901710) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 135255903092792) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 900809545336029200) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824393) (lf 9298122867041077215256) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012041) (lf 1130517866820010022) (lf 15638012041) (lf 15638012041)) (node (lf 1067481769849749676) (lf 1107982275423682582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 954870334929666092) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 8265060173910305767468) (lf 7717953587) (lf 7717953587)) (node (lf 123159329734800) (lf 9076437670186895654920) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056427) (lf 1044949469739221024) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 963886874261880899) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511056563710483300376) (lf 7379562420672666271798) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827019) (lf 1153030365385375752) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 1071986464827211814) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 9298077826646756917264) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 1130517865075179532) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 675621310113693716) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 8560226107782356140102) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 140753462165608) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 7084324427007554584600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 1130517865612050452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 1153012774004375572) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 900809545872900120) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 8264961092519480180776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 138004279394360) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 891802890870751264) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082831881) (lf 900818892459933748) (lf 18143082831881) (lf 18143082831881)) (node (lf 93091568025196665124454420) (lf 963870381587218478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16443416725) (lf 747672307484590088) (lf 16443416725) (lf 16443416725)) (node (lf 17249050817) (lf 8707610890496253411364) (lf 17249050817) (lf 17249050817))) (node (node (lf 12282159251) (lf 7895891089861657165840) (lf 12282159251) (lf 12282159251)) (node (lf 4362575925) (lf 9298059838636526469184) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1044912086343483404) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 130855843790928) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 7084360455804573614104) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 140754333909014) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 7674737328758622568468) (lf 15638241449) (lf 15638241449))) (node (node (lf 7379382255801213173892) (lf 878296496611885096) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 8265105207707556298792) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436399631) (lf 1130533262130511942) (lf 5436399631) (lf 5436399631)) (node (lf 16980549845) (lf 114361021104160) (lf 16980549845) (lf 16980549845))) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 1135019264605519918) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 1071946880394756104) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188937) (lf 963849490866225168) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564735) (lf 7896161338824648720460) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1153035863212032012) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 1098987168514752568) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 98966985793588) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 9298023787849274884120) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 1130511269615927332) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501005) (lf 1044917583901622294) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167521805) (lf 1008913530189774888) (lf 5167521805) (lf 5167521805)) (node (lf 106114751766697) (lf 7822239236948668891180) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 138004683128940) (lf 6510223437) (lf 6510223437)) (node (lf 16577896681) (lf 936856480001851424) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161207443) (lf 954873085252239432) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843401) (lf 891787497708126216) (lf 1843401) (lf 1843401)) (node (lf 3277079) (lf 882796790993584166) (lf 3277079) (lf 3277079))) (node (node (lf 12819030159) (lf 7822284257551779889168) (lf 12819030159) (lf 12819030159)) (node (lf 1441187619047702560) (lf 1130517864806744072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851)) (node (lf 3408207) (lf 1071965576119238724) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 954870333050617872) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 810740295393460264) (lf 128104984289445) (lf 128104984289445)) (node (lf 614411) (lf 1130537658029604902) (lf 614411) (lf 614411)) (node (lf 16040935654) (lf 936831191234314262) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828891648401546) (lf 1008913530458210348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 666607515399782408) (lf 7718215763) (lf 7718215763)) (node (lf 1711436585126035516) (lf 1062977062656868384) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 117108257235077) (lf 1135023662652096579) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 9298023804341949300790) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 9076734907762302648328) (lf 2056395) (lf 2056395)) (node (lf 3162407) (lf 107763951239224) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293649) (lf 8265105194513416765456) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630403) (lf 1130537656284774412) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 96766955618324) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 1153035867104346182) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 8264916047727113371672) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 1130537656821645332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911015) (lf 140749300727828) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454791) (lf 918841536568459288) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 7896071247040891846696) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 138005219033144) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727329415253) (lf 1098968476816801824) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 963869287243235380) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 918839882200645678) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 65426781003847) (lf 891787497707929608) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 891809494249029668) (lf 3162371) (lf 3162371))) (node (node (lf 14429905047) (lf 7084306408210998558736) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 9298077853035035983936) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 7305649320498383061004) (lf 1827031) (lf 1827031)) (node (lf 3211577) (lf 130857722839148) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 16844783648) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 8560226080294565445652) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793767399556) (lf 819747502097350696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 864785690750468140) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 140754334302278) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 134152230699040) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559501) (lf 954868679756505152) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855654) (lf 1008923970718318638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761493) (lf 8560036922513145774088) (lf 1761493) (lf 1761493)) (node (lf 3227913) (lf 1153030367264423972) (lf 3227913) (lf 3227913))) (node (node (lf 10330428900450345598984) (lf 7084360451406527102992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4228309039) (lf 9298122900026426048596) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1153051256375050252) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 130855843004472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 756694357259911184) (lf 1006706695) (lf 1006706695)) (node (lf 31338833158153) (lf 9298059816646293913624) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 138004682539044) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 738672806019235862) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167751181) (lf 810742501865848876) (lf 5167751181) (lf 5167751181)) (node (lf 864788446778294416) (lf 7822284272944942678060) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436416017) (lf 138005220016246) (lf 5436416017) (lf 5436416017)) (node (lf 2023657) (lf 1107993268392067104) (lf 2023657) (lf 2023657))) (node (node (lf 3556941843) (lf 1135017068199903304) (lf 3556941843) (lf 3556941843)) (node (lf 35737953558553) (lf 9298059832039456702516) (lf 35737953558553) (lf 35737953558553)) (node (lf 761939) (lf 130851010969608) (lf 761939) (lf 761939)) (node (lf 3440925) (lf 130853024235558) (lf 3440925) (lf 3440925))) (node (node (lf 14899724438) (lf 7527172381168909221904) (lf 14899724438) (lf 14899724438)) (node (lf 141300197728433) (lf 1130537656016338952) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 9002749776382260445198) (lf 7315726437) (lf 7315726437)) (node (lf 3391829) (lf 8707800059272789360708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355835527) (lf 756694357796782104) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957412) (lf 1134999473395974184) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 138001864065092) (lf 1679437) (lf 1679437)) (node (lf 1958118) (lf 8560172038198548529174) (lf 1958118) (lf 1958118))) (node (node (lf 1140973575) (lf 105564055535662) (lf 1140973575) (lf 1140973575)) (node (lf 1482805) (lf 819754091852234798) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 8559955857719852957704) (lf 16309215443) (lf 16309215443)) (node (lf 141304224653501) (lf 130857722282016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 954862087250813074) (lf 1135030262339436640) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564861) (lf 8265042165009354391606) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1153049057083326472) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 134152230699064) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 756688303369289752) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1130511268139532302) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 936830091722489876) (lf 16443547845) (lf 16443547845)) (node (lf 3473761) (lf 1071986466974695494) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 864774695634190360) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839052807) (lf 1130493676490096662) (lf 5839052807) (lf 5839052807)) (node (lf 9076870068535266164902) (lf 1062930883168108564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 963877532842246168) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068532857727317475340) (lf 7896107275837910876200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132676) (lf 1130531062973005892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13724936101522781798452) (lf 882796790993436704) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389073414974177288) (lf 864791194952532022) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857884217955877012) (lf 1135012667535654958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1540295949585891350) (lf 130851010773000) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3293443) (lf 882795691481956388) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 6641602564839673528336) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 8265105220901695832128) (lf 8389107757) (lf 8389107757)) (node (lf 193520556802080) (lf 1062946278478807052) (lf 193520556802080) (lf 193520556802080)) (node (lf 3473723) (lf 17181819056) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 819747502366670982) (lf 7527091320773662916632) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120437257) (lf 138004279394336) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1071984264595963924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 918826693899681832) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 1008900880973807660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448785) (lf 1130537660848177232) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 108856349229088) (lf 7986667575) (lf 7986667575))) (node (node (lf 936845489248256136) (lf 1008911880586788928) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730988573316399126) (lf 7379517383576880857140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761481) (lf 96766150508552) (lf 1761481) (lf 1761481)) (node (lf 3195149) (lf 1153049058962374692) (lf 3195149) (lf 3195149))) (node (node (lf 10268876937) (lf 7896017190651223769104) (lf 10268876937) (lf 10268876937)) (node (lf 1581247) (lf 1130484879457419272) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 738668406630514702) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 140753058463800) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543626759) (lf 810737552788455440) (lf 1543626759) (lf 1543626759)) (node (lf 10920940896786378440712) (lf 7896161310237346398232) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595131529) (lf 138000521805862) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497500845) (lf 9076536757075279380502) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 878307491996762156) (lf 112711552835723) (lf 112711552835723)) (node (lf 105564995911824) (lf 8265042159511796252716) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085556881) (lf 140754334695542) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105577) (lf 130855171833888) (lf 2105577) (lf 2105577))) (node (node (lf 46732801155093) (lf 1008918473160097859) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 8265096207105371308084) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827037) (lf 1153029265873731592) (lf 1827037) (lf 1827037)) (node (lf 3211553) (lf 1153030367398641702) (lf 3211553) (lf 3211553))) (node (node (lf 4362346521) (lf 9298059812248247402512) (lf 4362346521) (lf 4362346521)) (node (lf 140750441922736) (lf 1130485979237498892) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 130851413622798) (lf 7315693637) (lf 7315693637)) (node (lf 3473751) (lf 1071984267817189444) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122313) (lf 89620398587928) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7527082322370501181480) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 138004548419692) (lf 59928820162573) (lf 59928820162573)) (node (lf 24696946768) (lf 8560226081394077073430) (lf 24696946768) (lf 24696946768))) (node (node (lf 9961448974183116652550) (lf 123151745138723) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 29140480991253) (lf 954862082686615598) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 1153002877594271752) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513899808129212) (lf 17181818912) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1237015) (lf 6346364587667236257808) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7896161326730020814902) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 6051171644292049518604) (lf 8389369941) (lf 8389369941)) (node (lf 3391789) (lf 936856486444400708) (lf 3391789) (lf 3391789))) (node (node (lf 1400995) (lf 7379454317788934766616) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 138004682358798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 1098959680723746836) (lf 7986815079) (lf 7986815079)) (node (lf 3162467) (lf 9003056057440805912656) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 1108016364176457808) (lf 90117)) (node (lf 88255274414894044227608610) (lf 9297915701458217795608) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 137998641856532) (lf 125908377247941) (lf 125908377247941)) (node (lf 6912794663) (lf 747678905762365460) (lf 6912794663) (lf 6912794663))) (node (node (lf 79790579942186610048679940) (lf 864780748853870616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 7527091329569755938856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 138001863180344) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7852679219) (lf 747687700647411744) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 900819985864507438) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916741) (lf 8559964864919107715080) (lf 14295916741) (lf 14295916741)) (node (lf 3129406) (lf 747687701855387684) (lf 3129406) (lf 3129406))) (node (node (lf 10268893319) (lf 7379382255796850196496) (lf 10268893319) (lf 10268893319)) (node (lf 2056363) (lf 7822320312737077985344) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 675616913677795340) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 130855172702278) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1008889885857529880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 1130531059885998102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 7674728321559367811092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 1134996726496591896) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 9298077839840896450600) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 140754334285892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549875) (lf 11811618848) (lf 16980549875) (lf 16980549875))) (node (node (lf 97316511015053) (lf 1008913531129298998) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772698647) (lf 954875276826345518) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 7305649318299359805448) (lf 16577650887) (lf 16577650887)) (node (lf 3449251) (lf 1107975676205924388) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 819734300642885648) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058221) (lf 9298113886230101524552) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 8707754992490189996044) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 936857579513495608) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 7822284261949826400280) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 17181925408) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 82467130441750) (lf 8389501029) (lf 8389501029))) (node (node (lf 3020005387) (lf 1008898681950502947) (lf 3020005387) (lf 3020005387)) (node (lf 1360112928808026126) (lf 9297969755648862617644) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 6510223377) (lf 1130537662458789992) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 135247849521184) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 7527136372163099492404) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1745097) (lf 130853695979528) (lf 1745097) (lf 1745097)) (node (lf 3408145) (lf 130853696225318) (lf 3408145) (lf 3408145))) (node (node (lf 1279072875734892564) (lf 8264961079325340647440) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 11806208975238779568160) (lf 137997836550152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 792723703900438542) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 17181818936) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 900827137522073616) (lf 4765048839) (lf 4765048839)) (node (lf 128104984289447) (lf 9298167903037351002136) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 1130531060959739942) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1135037413930401964) (lf 140749300744214) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 774698310208405636) (lf 1008900880973791267) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691405331) (lf 9298077842039919706156) (lf 3691405331) (lf 3691405331)) (node (lf 123159329702032) (lf 5534689829625983565832) (lf 123159329702032) (lf 123159329702032)) (node (lf 2072701) (lf 130855843004448) (lf 2072701) (lf 2072701))) (node (node (lf 117108257235091) (lf 1008922871206674499) (lf 117108257235091) (lf 117108257235091)) (node (lf 516157) (lf 7527136373262611120182) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 8560226073697495678984) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 140753461624870) (lf 3260709) (lf 3260709))) (node (node (lf 35736342700049) (lf 7896161305839299887120) (lf 35736342700049) (lf 35736342700049)) (node (lf 614467) (lf 1130531059214909452) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 675621311724306452) (lf 15906709733) (lf 15906709733)) (node (lf 3473755) (lf 8707800060372300988486) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 140753462198380) (lf 1204357)) (node (lf 99517413531813) (lf 7379472332187444281368) (lf 99517413531813) (lf 99517413531813)) (node (lf 7822338331541218279556) (lf 1130531059751780372) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 96766955814932) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209030) (lf 900803493190197272) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 9297978760649094119464) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 138004547862584) (lf 130306155323589) (lf 130306155323589)) (node (lf 16309182643) (lf 1044925280483049504) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 918841538447507508) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 1008906378532012078) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 96766150311944) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304224555201) (lf 1071947981785448484) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14429642899) (lf 8264825971336519286800) (lf 14429642899) (lf 14429642899)) (node (lf 4362575917) (lf 7822338327135587500096) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1062926485121400844) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 140751448440912) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199943) (lf 7379508360984463310872) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 137999715434528) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638012073) (lf 8560181044298291658772) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454313395251101828) (lf 92369915854888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812916909) (lf 9298167911833444024360) (lf 130304812916909) (lf 130304812916909)) (node (lf 183623811153990) (lf 138004682817606) (lf 183623811153990) (lf 183623811153990)) (node (lf 16980549813) (lf 127555160834080) (lf 16980549813) (lf 16980549813))) (node (node (lf 114910844559503) (lf 918839888039215168) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258023) (lf 963886874261880878) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1153011673687425032) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 8707755005684329529380) (lf 3383707) (lf 3383707))) (node (node (lf 10330320810210796666888) (lf 1008885487811018768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362592311) (lf 9298113888429124780108) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 8707908114877520871436) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 1107994367903711288) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 116561319460899) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 7822320290746845429784) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 1130512369127571492) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 130851950297110) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217707533) (lf 1134999476013858856) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390276241) (lf 8264961094718503436332) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 1130537662727225452) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 1044942872669356064) (lf 2023669) (lf 2023669))) (node (node (lf 945853788350218387) (lf 963880277192015939) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772813353) (lf 7527172400960118521908) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843353) (lf 936823494652919816) (lf 1843353) (lf 1843353)) (node (lf 3424537) (lf 891803990382542886) (lf 3424537) (lf 3424537))) (node (node (lf 14966841487) (lf 7896071233846752313360) (lf 14966841487) (lf 14966841487)) (node (lf 1441187619047669792) (lf 1130531058946473992) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990819) (lf 8560027918612425900046) (lf 1990819) (lf 1990819)) (node (lf 3457359) (lf 9002902928456405270596) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 1008895936393117712) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 819747494782418984) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 1130538757541249062) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 130851950493718) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 8265105209906579554348) (lf 16308936883) (lf 16308936883)) (node (lf 5704933395) (lf 7231790284410349322248) (lf 5704933395) (lf 5704933395)) (node (lf 14020088509751603462204) (lf 130857453813792) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117110136316053) (lf 1135023667417153620) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 7527172402059630149686) (lf 516139) (lf 516139)) (node (lf 1126021967398977738) (lf 1153035862943596552) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3211559) (lf 108863462883384) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516176400) (lf 9298122862643030704144) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1663171) (lf 140754333827084) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 81367618813972) (lf 16443613413) (lf 16443613413)) (node (lf 3375457) (lf 1071984267951407174) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 9297933715856727310360) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 882786895388934164) (lf 16577781959) (lf 16577781959))) (node (node (lf 92919001325703) (lf 954852741401444376) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403915789) (lf 8265006128515753967656) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 17181925432) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329415221) (lf 140748494503968) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44532435656717) (lf 1008905283517022260) (lf 44532435656717) (lf 44532435656717)) (node (lf 1098981675319574692) (lf 954868679756480558) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426780905495) (lf 936823494652723208) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 1044931881579905060) (lf 3187075) (lf 3187075))) (node (node (lf 7896026202252887867526) (lf 7527028265980833103888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499765) (lf 7896161332227578953792) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 8707601870102859120652) (lf 1843297) (lf 1843297)) (node (lf 3277113) (lf 140753327489132) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 9297969744653746339864) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 138001863180320) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 1071971070456234004) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 864783498371137576) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 918828887084220460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448841) (lf 1130531063778312272) (lf 5436448841) (lf 5436448841)) (node (lf 9298262528114529304756) (lf 135251742343200) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114910844559497) (lf 954870336271843392) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730989123407855638) (lf 1135024762163740718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150809) (lf 8707610875103090622472) (lf 14430150809) (lf 14430150809)) (node (lf 3260681) (lf 1071971071529975844) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 7379508356586416799760) (lf 84122774184073) (lf 84122774184073)) (node (lf 516151) (lf 9298167936022699835476) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 140753461411852) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 140751447654456) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543577607) (lf 774708755769425936) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999397) (lf 7822338305145354944536) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1130537657895387172) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 7231862349700968775702) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017446539126980612) (lf 878300894926897196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105564995944616) (lf 7896071249239915102252) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223377) (lf 17181925614) (lf 6510223377) (lf 6510223377)) (node (lf 17248985321) (lf 140750642249760) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677893637) (lf 1135017070347386952) (lf 1677893637) (lf 1677893637)) (node (lf 31339772715033) (lf 8265060178308352278580) (lf 31339772715033) (lf 31339772715033)) (node (lf 761931) (lf 1098953083654176776) (lf 761931) (lf 761931)) (node (lf 3473693) (lf 1098969576328593446) (lf 3473693) (lf 3473693))) (node (node (lf 14899724430) (lf 7822320286348798918672) (lf 14899724430) (lf 14899724430)) (node (lf 106115624304816) (lf 1130538755527983112) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852597349) (lf 9076536752677232869390) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 1071971073677459524) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11208417415) (lf 878294296514854936) (lf 11208417415) (lf 11208417415)) (node (lf 1044928033423917192) (lf 6715425583125804515368) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551710733) (lf 138001998282822) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040935654) (lf 1071964473520586774) (lf 16040935654) (lf 16040935654))) (node (node (lf 3154255887) (lf 107215269134382) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 864790088797028398) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 8707529810309797806088) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445872513900345131228) (lf 140753326932000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7822230218758660702340) (lf 1135030259721961539) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548467) (lf 9298059833138968330294) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1071986462813945864) (lf 8389402717) (lf 8389402717)) (node (lf 3424553) (lf 135251742343224) (lf 3424553) (lf 3424553))) (node (node (lf 352291) (lf 6641584554839210524696) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1130512367651176462) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 1044916484389994516) (lf 16443547813) (lf 16443547813)) (node (lf 3490145) (lf 140753461887046) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3195253) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 900803493190025240) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6912794631) (lf 1130494776001740822) (lf 6912794631) (lf 6912794631)) (node (lf 1908841) (lf 130851816275988) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325701) (lf 1008889885857439768) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532865973856059404) (lf 8265042157312772997160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8117504253868195217548) (lf 1130533261996294212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724936101522781667380) (lf 936839987327189024) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10035389081661512728588) (lf 878307492667850806) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1098981675319459988) (lf 918844280247222318) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1540295949585793046) (lf 1098953083653980168) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3318163) (lf 891802890870915108) (lf 3318163) (lf 3318163))) (node (node (lf 31337759301653) (lf 7527046280379342618640) (lf 31337759301653) (lf 31337759301653)) (node (lf 1024061) (lf 9298122889031309770816) (lf 1024061) (lf 1024061)) (node (lf 1585320401323032608) (lf 130853696012300) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3506491) (lf 891820483057057848) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981128999074) (lf 8264961083723387158552) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 138004547862560) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1153051256911921172) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 918841537642201128) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1135001672419229740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223433) (lf 1130538760359821392) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 114354578456608) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 936845489248239752) (lf 1008911876090257472) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642742935) (lf 7822239241346715402292) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761433) (lf 882802293115224072) (lf 1761433) (lf 1761433)) (node (lf 3244301) (lf 1153051257985663012) (lf 3244301) (lf 3244301))) (node (node (lf 84122707067016) (lf 8264952072126085890064) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564855) (lf 137997836353544) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 96766552965134) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 130857722282040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 8265096191712208519192) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638077641) (lf 137999849816102) (lf 15638077641) (lf 15638077641)) (node (lf 139104127393965) (lf 792724803948953622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 900827139401121836) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 9298059827641410191404) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 5460866824533992112136) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999134952) (lf 1098987168514752544) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3556941829) (lf 1008918479804039244) (lf 3556941829) (lf 3556941829)) (node (lf 35737953443865) (lf 8265105214304626065460) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 7674737322161552801800) (lf 1810635) (lf 1810635)) (node (lf 3244321) (lf 8707800042780114944038) (lf 3244321) (lf 3244321))) (node (node (lf 6509830169) (lf 7822338300747308433424) (lf 6509830169) (lf 6509830169)) (node (lf 140750441906352) (lf 1130494775330652172) (lf 140750441906352) (lf 140750441906352)) (node (lf 7315693605) (lf 9076734911060837531662) (lf 7315693605) (lf 7315693605)) (node (lf 3490135) (lf 9003056050843736145988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541666230281) (lf 107212584632344) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154485291) (lf 7822230227550390878248) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 16846274736) (lf 59928551661581) (lf 59928551661581)) (node (lf 24696914000) (lf 1071971070590451734) (lf 24696914000) (lf 24696914000))) (node (node (lf 9731956875) (lf 123151745310766) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412517) (lf 963869282075574318) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 675614713043927048) (lf 51132995510293) (lf 51132995510293)) (node (lf 9335178535360133824700) (lf 1108019656671526944) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 47832447000599) (lf 684626311284719632) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 8265096208204882935862) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 666609712812425228) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 1044942877501489220) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 7527028270378879615000) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 1130485979774369812) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 140747420729364) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 1153049061915164752) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 140753461968976) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 774702701878804504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 1130511268542185492) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1071947980711706644) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760533807327459983364) (lf 864774695835664408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611234443) (lf 7822239234749645635624) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082885) (lf 138001997414456) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 96768029392928) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082831885) (lf 819754092724666420) (lf 18143082831885) (lf 18143082831885)) (node (lf 93089501971846011145191444) (lf 918834384642424878) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416773) (lf 1071939183813246984) (lf 16443416773) (lf 16443416773)) (node (lf 25636552766) (lf 7305658340891777351716) (lf 25636552766) (lf 25636552766))) (node (node (lf 12282175639) (lf 7526956208386795044880) (lf 12282175639) (lf 12282175639)) (node (lf 1126004373065187498) (lf 7896107289032050409536) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305037) (lf 96766418747404) (lf 15101305037) (lf 15101305037)) (node (lf 3506479) (lf 1044949474571255888) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 1134990677302951960) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 138004682424342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 8560172037099036901396) (lf 15638257865) (lf 15638257865))) (node (node (lf 110512261243017) (lf 1135014318682636312) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915728511141) (lf 8265096200508301541416) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436432455) (lf 1130517868967493702) (lf 5436432455) (lf 5436432455)) (node (lf 16443662517) (lf 107763951239200) (lf 16443662517) (lf 16443662517))) (node (node (lf 114908697059469) (lf 1135007172595253302) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 963882476215304238) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 8560027915313891016712) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 140748494667812) (lf 3482023) (lf 3482023))) (node (node (lf 31338296188949) (lf 864770297587679248) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980091061) (lf 8265105225299742343240) (lf 16980091061) (lf 16980091061)) (node (lf 17248821469) (lf 8707800028486463782924) (lf 17248821469) (lf 17248821469)) (node (lf 3473729) (lf 1044943972181000248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174565) (lf 7896071238244798824472) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 1130494776941264932) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693645) (lf 882787994900365334) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140957189) (lf 1008898686447255592) (lf 1140957189) (lf 1140957189)) (node (lf 1360121175480811534) (lf 7084369473998944649260) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 663569) (lf 1130538761970434152) (lf 663569) (lf 663569)) (node (lf 1112522164304265398) (lf 17180327968) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12013707411) (lf 954873083104755784) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 7822284277342989189172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14295834777) (lf 140749300629512) (lf 14295834777) (lf 14295834777)) (node (lf 3457297) (lf 1107982276497424422) (lf 3457297) (lf 3457297))) (node (node (lf 1279072875734892556) (lf 7379562399781945344016) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 1441187619047702584) (lf 1130511267736879112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 738668407972724750) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 1108019656671526968) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597689991) (lf 918841536031588368) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 7379472340983537303592) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 1130533259983028262) (lf 1663051) (lf 1663051)) (node (lf 9298226494919463764140) (lf 882787994900561942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918813498284261508) (lf 1008900885470511148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7717969971) (lf 7896161321232462676012) (lf 7717969971) (lf 7717969971)) (node (lf 1008921229187940496) (lf 666607513789169672) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711436585663037500) (lf 1098992666072973344) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 499763) (lf 7822284278442500816950) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 8707800026287440527368) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 1153055656166457382) (lf 3309861) (lf 3309861))) (node (node (lf 53328528744465) (lf 8265096187314162008080) (lf 53328528744465) (lf 53328528744465)) (node (lf 680003) (lf 1130533258238197772) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 738671705165398036) (lf 16443580645) (lf 16443580645)) (node (lf 3490139) (lf 1071971073811677254) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 7527046284777389129752) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412634141899923931268) (lf 1130533258775068692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1062946279015677972) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605869320014209028) (lf 900827138058944536) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 7379562412976084877352) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 16846274616) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 1062939679260966944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44532435656719) (lf 954862087988478004) (lf 44532435656719) (lf 44532435656719)) (node (lf 103915996881045) (lf 1135007169977434158) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 74770549047304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248821441) (lf 1153012775078117412) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282159239) (lf 9297843639466133225488) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 7896125303430559924288) (lf 532541) (lf 532541)) (node (lf 16980353229) (lf 130851279208460) (lf 16980353229) (lf 16980353229)) (node (lf 3424567) (lf 130857454403688) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 7527082313574408159256) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 137999849668640) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 1071965572898013204) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793297612932) (lf 107213658374184) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 810742494416715820) (lf 130304007577741) (lf 130304007577741)) (node (lf 183623811153934) (lf 1130537660177088582) (lf 183623811153934) (lf 183623811153934)) (node (lf 16443547829) (lf 129754184122400) (lf 16443547829) (lf 16443547829))) (node (node (lf 97316510998665) (lf 918841539252813888) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 1008922871206674478) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 792724803009429512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 1071965573971755044) (lf 3178761) (lf 3178761))) (node (node (lf 10330428900450345598996) (lf 1134986279256440848) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362592303) (lf 9298122895628379537484) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 1071984264059093004) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 1044949469739221048) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 734170311808974864) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 7896107267041817853976) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512009) (lf 1130531060825522212) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 1098960780235374614) (lf 7315497005) (lf 7315497005))) (node (node (lf 3020005381) (lf 1135014319756378152) (lf 3020005381) (lf 3020005381)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448785) (lf 140754334613612) (lf 5436448785) (lf 5436448785)) (node (lf 17249001705) (lf 130855037599776) (lf 17249001705) (lf 17249001705))) (node (node (lf 1220629) (lf 963880284506996808) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 7822320306140008218676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1646745) (lf 1044909887320424456) (lf 1646745) (lf 1646745)) (node (lf 3375389) (lf 1044926379994841126) (lf 3375389) (lf 3375389))) (node (node (lf 12751913102) (lf 8265006115321614434320) (lf 12751913102) (lf 12751913102)) (node (lf 1441187618913452064) (lf 1130533257969762312) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 8929278100447367282850) (lf 8707601871202370748430) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490127) (lf 1153030369411907652) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134610055) (lf 1008913528579162128) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 954855485616799784) (lf 128104984289417) (lf 128104984289417)) (node (lf 13758980235) (lf 140754334040102) (lf 13758980235) (lf 13758980235)) (node (lf 16040935654) (lf 140747555143702) (lf 16040935654) (lf 16040935654))) (node (node (lf 918828891648401540) (lf 1135014320024813612) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 9298122878036193493036) (lf 12282388627) (lf 12282388627)) (node (lf 7718232147) (lf 7305577260705321746440) (lf 7718232147) (lf 7718232147)) (node (lf 141304224719085) (lf 1099005860212703264) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810731505810817156) (lf 1008923977362178134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 7822320307239519846454) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 127555160834104) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 137998239006734) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 882786895388737556) (lf 15906676933) (lf 15906676933)) (node (lf 3408225) (lf 9003056051943247773766) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 810731499300438040) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839069255) (lf 140754333892628) (lf 5839069255) (lf 5839069255)) (node (lf 16577781927) (lf 891794094777892884) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 954870333587488792) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068316684945203691532) (lf 7527172394363048755240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 1130512371275055172) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329300533) (lf 96768163627040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44532435656713) (lf 1008913530995081268) (lf 44532435656713) (lf 44532435656713)) (node (lf 1098981675319574676) (lf 963875879145439278) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1540295949585891398) (lf 1044909887320227848) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3195139) (lf 130853696208932) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 8264898028930557345808) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8265096213702441074752) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802128) (lf 747674507715854348) (lf 193520556802128) (lf 193520556802128)) (node (lf 3359035) (lf 134156391940212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 7084369463003828371480) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 138001997414432) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 9002947938064399990804) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 900827139132686376) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 954857684640055340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223437) (lf 1130533262801600592) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 17181311008) (lf 2023543) (lf 2023543))) (node (node (lf 792713258540826760) (lf 963877535526600768) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104703966975552176150) (lf 1135030259721961518) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843415) (lf 1071947979906400264) (lf 1843415) (lf 1843415)) (node (lf 3293449) (lf 8707908128071660404772) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 7527082309176361648144) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 9298167937122211463254) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 6051198666989325418510) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1062977062656868408) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617319431) (lf 89619861717008) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 8265060162915189489688) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012101) (lf 1130538757407031332) (lf 15638012101) (lf 15638012101)) (node (lf 139104127590605) (lf 7305649325995941199894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318323159184) (lf 8265006130714777223212) (lf 97318323159184) (lf 97318323159184)) (node (lf 123709085556937) (lf 1130538762775740532) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 936857579513495584) (lf 2105589) (lf 2105589))) (node (node (lf 3556974613) (lf 954875284275494988) (lf 3556974613) (lf 3556974613)) (node (lf 35737953542185) (lf 9298077846437966217268) (lf 35737953542185) (lf 35737953542185)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 3490077) (lf 140748628885542) (lf 3490077) (lf 3490077))) (node (node (lf 122058542596238) (lf 7896107262643771342864) (lf 122058542596238) (lf 122058542596238)) (node (lf 140750441922748) (lf 140754333794312) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 1153011674090078222) (lf 7047258181) (lf 7047258181)) (node (lf 3408215) (lf 9002947964452679057476) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13355901063) (lf 774708756306296856) (lf 13355901063) (lf 13355901063)) (node (lf 1044931881915957384) (lf 7084360464600666636328) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162629) (lf 138002669371472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726417) (lf 7674737329858134196246) (lf 7315726417) (lf 7315726417))) (node (node (lf 3154239499) (lf 109964249595950) (lf 3154239499) (lf 3154239499)) (node (lf 31339638579221) (lf 900818886352863278) (lf 31339638579221) (lf 31339638579221)) (node (lf 1744981) (lf 1071938084301602824) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345131196) (lf 134156391448608) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 954862087049461892) (lf 1135030264486920288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 7896125297933001785398) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 1099009160089862152) (lf 794717) (lf 794717)) (node (lf 3244331) (lf 17181311032) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 1130517865209397262) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 1062930883167911956) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 8707908152260916215888) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 918817891967942680) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 138000521674774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274537) (lf 1107966880112902164) (lf 7047274537) (lf 7047274537))) (node (node (lf 110512261111941) (lf 1008895936929988632) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856010252) (lf 9298059825442386935848) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707800064226900869260) (lf 138004682801220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724904574675183108148) (lf 1044926379994693664) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389081661512728584) (lf 900827140072210486) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 954873077803057198) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 140746615422984) (lf 14430134471) (lf 14430134471)) (node (lf 3326211) (lf 1044925280483213348) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 7895981161854204739600) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559221) (lf 9298167925027583557696) (lf 12953559221) (lf 12953559221)) (node (lf 193520556703776) (lf 130851279405068) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522875) (lf 936856480001851448) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1035920284480454790) (lf 9297978751853001097240) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874249) (lf 16846274592) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501035) (lf 1099009160895168532) (lf 8389501035) (lf 8389501035))) (node (node (lf 909820592747806859) (lf 954855490918711336) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8707709976289488437388) (lf 7379508371979579588652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 663625) (lf 140754334384208) (lf 663625) (lf 663625)) (node (lf 16577880279) (lf 127550328602656) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 1008913531800387648) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 891809492369981448) (lf 15101239497) (lf 15101239497)) (node (lf 3293453) (lf 140753461608484) (lf 3293453) (lf 3293453))) (node (node (lf 2214764557) (lf 7084369458605781860368) (lf 2214764557) (lf 2214764557)) (node (lf 1581121) (lf 1130493675550572552) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 78069083930638) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 140753326932024) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 864780748316999696) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 9298113859841822457880) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399305) (lf 1130511269750145062) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598604) (lf 96767090032662) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787525) (lf 918828892922937388) (lf 112709673787525) (lf 112709673787525)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 8707493781512778776584) (lf 123159329734856) (lf 123159329734856)) (node (lf 2072827) (lf 1107994367903711264) (lf 2072827) (lf 2072827))) (node (node (lf 5704687637) (lf 1135019267223158860) (lf 5704687637) (lf 5704687637)) (node (lf 11511056563710617616424) (lf 9298122882434240004148) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056413) (lf 8560181037701221892104) (lf 2056413) (lf 2056413)) (node (lf 3178789) (lf 1071971071664193574) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 7896125277042280857616) (lf 4362346513) (lf 4362346513)) (node (lf 1597507) (lf 137998104985612) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1153051256509267982) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 1153049061109858372) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852274697) (lf 810737553325326360) (lf 40133852274697) (lf 40133852274697)) (node (lf 7181017131) (lf 8264952085320225423400) (lf 7181017131) (lf 7181017131)) (node (lf 100344237589254090412032012) (lf 138005085290612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 1153035863883120662) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 123158389325870) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 1008905279020367918) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 675614714654539784) (lf 64327135043605) (lf 64327135043605)) (node (lf 3129462) (lf 140753863868448) (lf 3129462) (lf 3129462))) (node (node (lf 10256632912558071889926) (lf 6641512492847125954576) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 2056383) (lf 8265105215404137693238) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 7231790286609372577804) (lf 8389369933) (lf 8389369933)) (node (lf 3506477) (lf 130855038484548) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 7822176175558769311768) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 137998641659924) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535)) (node (lf 3228003) (lf 1071986467645784144) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 1106053) (lf 3211625) (lf 1071986469256396904) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 6715389545532692463640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311429) (lf 1130512368053829652) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577798375) (lf 9002758786880050085908) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605864921497911300) (lf 878307490654584856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15772000427) (lf 7896026211044618059816) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 138002668585016) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 90163711868960) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 864790095440904244) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 954863182198259758) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 738665108095631368) (lf 14295802005) (lf 14295802005)) (node (lf 17249050849) (lf 8560036937906308562980) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429659287) (lf 7822104113566684741648) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 8265042170506912530496) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 76969572302860) (lf 16980386013) (lf 16980386013)) (node (lf 3391797) (lf 1062963873080770640) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 6715425574329711493144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 1130538756467507222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 1071964473386369044) (lf 15638257833) (lf 15638257833))) (node (node (lf 6198790635083801870468) (lf 774711505823563816) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 9298113868637915480104) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436432399) (lf 1130531063107223622) (lf 5436432399) (lf 5436432399)) (node (lf 16980549861) (lf 108863462883360) (lf 16980549861) (lf 16980549861))) (node (node (lf 97316511015049) (lf 900825489529700416) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508503) (lf 1008918473160097838) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 8707601867903835865096) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 954842291477266448) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091053) (lf 9298167929425630068808) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 1071971069919363084) (lf 17248821457) (lf 17248821457)) (node (lf 3506497) (lf 130855171833912) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 22542605918217) (lf 8265006119719660945432) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 137999715598372) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 936831191234117654) (lf 7315693613) (lf 7315693613))) (node (node (lf 3020038157) (lf 1008898681950724136) (lf 3020038157) (lf 3020038157)) (node (lf 1360121175480778766) (lf 7379517379178834346028) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 5436448841) (lf 140754334580840) (lf 5436448841) (lf 5436448841)) (node (lf 17249001717) (lf 891820483057057824) (lf 17249001717) (lf 17249001717))) (node (node (lf 14161191059) (lf 954873077803057219) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 7896071253637961613364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1745049) (lf 882780298319167496) (lf 1745049) (lf 1745049)) (node (lf 3277077) (lf 140749300875302) (lf 3277077) (lf 3277077))) (node (node (lf 1279072875734794252) (lf 7527136352371890192400) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 11806208975238779568160) (lf 1130512367248523272) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 7231862345302922264590) (lf 1925283) (lf 1925283)) (node (lf 3359055) (lf 7674737355146901635140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 954852740864573456) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 8264916056523206393896) (lf 97318121808009) (lf 97318121808009)) (node (lf 630859) (lf 138004682555430) (lf 630859) (lf 630859)) (node (lf 1135037413527748780) (lf 891795194289520662) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7527046280383705464964) (lf 1008900880973979692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 6051198663690790535176) (lf 5839167571) (lf 5839167571)) (node (lf 1711436585662906428) (lf 140751447654432) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 99516071190661) (lf 1135023665269669972) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1071971069650927624) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 1153056755678101542) (lf 3326245) (lf 3326245))) (node (node (lf 53330676293657) (lf 9298113855443775946768) (lf 53330676293657) (lf 53330676293657)) (node (lf 1614019) (lf 138004682342412) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 747678904554356756) (lf 15638241477) (lf 15638241477)) (node (lf 3539291) (lf 9002947965552190685254) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 7895981166252251250712) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 138004682407956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 130853696077844) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432583) (lf 918823944382414872) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 7822284270745919422504) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 138005084799032) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 130852889853984) (lf 2007157) (lf 2007157))) (node (node (lf 18143082815497) (lf 954870335466537012) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702322458773) (lf 900825483422728238) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 882780298318970888) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 96768029556772) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 14429642887) (lf 756683905322778640) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 8265060184905422045248) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 140746883858444) (lf 1843423) (lf 1843423)) (node (lf 3178809) (lf 140753059053672) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7896017195049270280216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 16845766688) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630362445917274154) (lf 1153030366190682132) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 7379454317793767399558) (lf 810740302842593320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 819749693805674540) (lf 130304812884133) (lf 130304812884133)) (node (lf 183623811121166) (lf 1130538759688732742) (lf 183623811121166) (lf 183623811121166)) (node (lf 16443416757) (lf 15973351456) (lf 16443416757) (lf 16443416757))) (node (node (lf 114908697043081) (lf 954868685058244672) (lf 114908697043081) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 1135023662652096558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255893) (lf 747672308692598792) (lf 15101255893) (lf 15101255893)) (node (lf 3211529) (lf 9002902910864219226148) (lf 3211529) (lf 3211529))) (node (node (lf 10330428896601853558792) (lf 6715425569931664982032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 532543) (lf 9298167931624653324364) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1071986463082381324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1062963868517138488) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 878285499884830736) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 8265042148516679974936) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 1130533259848810532) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 6125057705276382412822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489029) (lf 94568939110444) (lf 5167489029) (lf 5167489029)) (node (lf 106114751733905) (lf 7527136367765052981292) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223433) (lf 138005085798516) (lf 6510223433) (lf 6510223433)) (node (lf 2105591) (lf 1098986069003108384) (lf 2105591) (lf 2105591))) (node (node (lf 1677893651) (lf 1008916280780783688) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558569) (lf 8265042163909842763828) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008923978503880856) (lf 1062924286098341896) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3391773) (lf 1062940778772758566) (lf 3391773) (lf 3391773))) (node (node (lf 14899396750) (lf 9298023783451228373008) (lf 14899396750) (lf 14899396750)) (node (lf 141300197744817) (lf 138004682309640) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 1071946880797409294) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208351879) (lf 1134996725959720976) (lf 11208351879) (lf 11208351879)) (node (lf 792726454291169416) (lf 1008898681950552104) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053954476615417994) (lf 16845766712) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1958122) (lf 7674728322658879438870) (lf 1958122) (lf 1958122))) (node (node (lf 1171471) (lf 98966985670702) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 9298167914032467279916) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 7674512142180183867400) (lf 14295916691) (lf 14295916691)) (node (lf 141304224653533) (lf 140753058463776) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 954846693886673028) (lf 1135030259721961507) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414164371881738282) (lf 7896107283534492270646) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321749) (lf 1071984263790657544) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 15973351480) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 6346436649659320827928) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1130494775464869902) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 891794094777696276) (lf 15906676901) (lf 15906676901)) (node (lf 3440993) (lf 1153049061244076102) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 819738698689396760) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912925767) (lf 137998775877654) (lf 6912925767) (lf 6912925767)) (node (lf 15503777959) (lf 936830091722686484) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 963859940656201752) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856059428) (lf 7822320299542938452008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629901) (lf 1130517868833275972) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329169461) (lf 91263223513120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 1135006073083625524) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098977826827436180) (lf 1008911876090232878) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1540278906820018198) (lf 1062924286098145288) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3219847) (lf 140749300858916) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768341) (lf 774698303832293392) (lf 18143619768341) (lf 18143619768341)) (node (lf 499757) (lf 9298113881832055013440) (lf 499757) (lf 499757)) (node (lf 1585320401323032608) (lf 1153012773467504652) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391803) (lf 135255903567990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 127004935774343) (lf 7379517368183718068248) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874309) (lf 138002668584992) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1153035863748902932) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 918826688060915747) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 963864884029014060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 663629) (lf 138004682899536) (lf 663629) (lf 663629)) (node (lf 7986896951) (lf 107756703383584) (lf 7986896951) (lf 7986896951))) (node (node (lf 936828446616682632) (lf 1008911876090232867) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7084369478396991160372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255833) (lf 1153012773199069192) (lf 15101255833) (lf 15101255833)) (node (lf 3178765) (lf 1071984265669705764) (lf 3178765) (lf 3178765))) (node (node (lf 10268893321) (lf 7822230214356251344912) (lf 10268893321) (lf 10268893321)) (node (lf 12953575607) (lf 1130480481410842632) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 6051207674188580175886) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 130857453813816) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764803079) (lf 107212047761424) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 9298077831044803428376) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495625) (lf 140754334023716) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 8560027923010472411158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112709673787531) (lf 864785697394393132) (lf 112709673787531) (lf 112709673787531)) (node (lf 105564995944592) (lf 7527172396562072010796) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 140754334679156) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007273) (lf 1044943972181000224) (lf 2007273) (lf 2007273))) (node (node (lf 5704458261) (lf 1008918477656555596) (lf 5704458261) (lf 5704458261)) (node (lf 35737953542169) (lf 7896161325630509187124) (lf 35737953542169) (lf 35737953542169)) (node (lf 190221686292554) (lf 1071964472581062664) (lf 190221686292554) (lf 190221686292554)) (node (lf 3522845) (lf 1071965574105972774) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 8265042144118633463824) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231151792) (lf 1130481581190922252) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258149) (lf 1071947980309053454) (lf 7047258149) (lf 7047258149)) (node (lf 3424599) (lf 1153035866970128452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 878296495538143256) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915941000) (lf 7379508369780556333096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 138004279984232) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696946792) (lf 1071965573032230934) (lf 24696946792) (lf 24696946792))) (node (node (lf 3154239495) (lf 116561319460910) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864371) (lf 918833285130780718) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 9002677715489687502856) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345000124) (lf 135255903092768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 954862087250813060) (lf 6198790635077291409424) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 8265060179407863906358) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 140753461379080) (lf 6241820749) (lf 6241820749)) (node (lf 3375405) (lf 891820490170613828) (lf 3375405) (lf 3375405))) (node (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1130533258372415502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 130851816079380) (lf 1892455) (lf 1892455)) (node (lf 3539297) (lf 1071984268622495824) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 954846689523777560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575462789314) (lf 137998776074262) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258153) (lf 140747420925972) (lf 7047258153) (lf 7047258153))) (node (node (lf 92919001391241) (lf 1008889885857701912) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292645) (lf 7822338313941447966760) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1130537660042870852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676543674628493180980) (lf 130853024088096) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035389081661512712200) (lf 1008906383028650038) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 1008916274136809518) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 6125057697579801018376) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 1062939679261130788) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188951) (lf 8264916043329066860560) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 8707745985290935238668) (lf 15101321425) (lf 15101321425)) (node (lf 3350935) (lf 1044942872669356088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 7379562404179991855128) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532530700077006856) (lf 138005084799008) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742797) (lf 140753461477396) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 954870334661230632) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7527082324569524437036) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 1130533264412213352) (lf 5436416017) (lf 5436416017)) (node (lf 16577880247) (lf 129749620293664) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 1135012670153392192) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 9297978767246163886132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843413) (lf 936845488643768328) (lf 1843413) (lf 1843413)) (node (lf 3162383) (lf 96768163774502) (lf 3162383) (lf 3162383))) (node (node (lf 1279055281669701644) (lf 7379517363785671557136) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 35738356228129) (lf 1130494775062216712) (lf 35738356228129) (lf 35738356228129)) (node (lf 1892547) (lf 130851413426190) (lf 1892547) (lf 1892547)) (node (lf 3457353) (lf 134156391448632) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 878307490117713936) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402149) (lf 8265105198911463276568) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1130512369261789222) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 130853696094230) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552868493) (lf 918841537910636588) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557187603) (lf 7896125292435443646508) (lf 3557187603) (lf 3557187603)) (node (lf 114912656949392) (lf 1071933686255026184) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056435) (lf 140750776483872) (lf 2056435) (lf 2056435))) (node (node (lf 83418980840614172431630340) (lf 1135019269370642508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 9298167918430513791028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827027) (lf 1071965572092706824) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 1153049059096592422) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 8265060158517142978576) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 1130512367516958732) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 140753461428238) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 140753461870660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926016521) (lf 878300893584719896) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154468875) (lf 7084369471799921393704) (lf 3154468875) (lf 3154468875)) (node (lf 100344827885064449117683724) (lf 138005219508342) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913395) (lf 1071984264730181654) (lf 7986913395) (lf 7986913395))) (node (node (lf 79174434898054) (lf 138549404860462) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325255864357) (lf 1135006070465789998) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544200348022960848916) (lf 7231799291609604079624) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 25636552766) (lf 140753998102560) (lf 25636552766) (lf 25636552766))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 10268893331) (lf 10268893331)) (node (lf 1466539) (lf 9298167919530025418806) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 7305577262904345001996) (lf 761933) (lf 761933)) (node (lf 3359023) (lf 936857585956028486) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 7895963151853741735960) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 1130493676355878932) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1071946881200062484) (lf 7986798663) (lf 7986798663)) (node (lf 3260771) (lf 9003074071839315427408) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p30136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4232885c1b30159208e1cf82b2881f0f9c20747fb864608c2045c1f10115112e30483e90896451a3dec3e1065a17fc8af8493a2b61ef2244c493091215aa3dac82b0ff616ba11fc1f7047d1c6e38d87b48c0320a4411408d83e20154045c6012215000604580010119458e1ef802d07f14586318866c88ab0f9c22a50fda1fa1eba22ac04b08a9457e0f886030461115622a840e9e6719bc799515d9016188a407c3230602437440747bb800e005c2f88505081d1d2684787ba82fb07c40cf8323049a05f43a48230a2b71fa43b75159855a125407351578ba2188a839c60d20e61b128aac1c90709454e02581baa13701dc84d51518be21414879503b87ce40ea8a7c32d101d17fe2ff85130839453689b80571016452e04487358fd21cd28a4c1b700ce02b21a3c61300d610921a2c34506f20d1a86fc1ef21bd203e0f8880ea28f149421251458b9616f4037823c901f17f402f8230883f0fa420f47498eda203c3a4431b80e2108a18bc31b06e60c5a846c0772119450e1c7838907162b0a8a0c03b014e00440734e8ba282450c74582511d79450e12a82571d0d450668a8d0d04a6341a89fcce51a360c0c683513d83ea011410d4a3586b20d2c1aa8a348ccf050c0b646638cce16cc33140cb8afa032c86b864f22770a6c89cc8350ef7205c3bd51378bf6188a89ac5f504451cae262872aa2671314834513186e244be2c781d2a25b032c6d2424187760902895c5ed092a199a88ec7c110621f2281cd03905891de688e8778a25317b483d420583de00c41498204a24f050c0b95125816e03fa891c0b701cd4486164911f873e445a88ec831107d414e829856aa23707dc88cc6150481445e1dc83d2a22b03fc0e65113908e1e761b787ab0f390cce199911190821e36413878c87b7077c1ed510f816e039240dc82b103544360fc82850045442e1928230a21300542e6475f80561d7a883c3e100c61072882c763103b203c40e510385ce0e12880c1b7219943fe0fb86110b99147e0a4851f09e51d7e0f78433048e015410280870ebe43f6415872ea1f719c440250f9887a10c45e350f7991e0bf460850f590661f4e41387d2a1e70f9c22b8041081d43c62e686df0d1215aa417c3ad07891c86417872121df1fb42cc50ed871e1b92875c3df07ed43a641487b8a1cf0c9454050e583de0812871c1a3033a06a46f146878dbe1a1a870c3df0baa10dc1fb47618e761d82343c6870ad5437e17e85d7006a081a86ec35f0f1f1da4414878ea1b71ac437b50d9828605ba076c4670ae211f2074c0e9001203b281ec3bb2079120e2418598a1730eb485c50d78732193c37450d58b36120e1e487f30fea1e9a23fc47f0aa6120a869c56f0b29434636e858b0d521bea867c57d0c9240ba37cc55903a50f6e0eb81dd148d0f662c686f882ef1304802417182e2002c0bb40b187b60dc41ec40af8162001c05750cd80ce02ba38bc04b08151c5600287170e29109e03a8426a197166c864c703218f40a43f5474b904e1d2a213c3e90a56184c21350c58bce1022861c5d7040942961f490a4a18307dc3058263047942fe2c4849ea17b0b9c1a050bb809605ca85cc38f07911e468558790a16f20a440250b587164072404c8090f27203c3c9442187d2108238dc71b103d42ce5fc856aa16342ac40350af8bea013420650ad8fd21ed2855c82b0ebd42a61a489f2884314942238420a14f182484f50a58a4a111c2124767828a0e1238fc71f0ecd428e05e8022a1430fa4210509f87d2108a84dc3e9213542762c0857515dd40de2f786608f9740dc3e5509b8c2e108a0b4c1f70481058e0b1816900454266309909787d2109a84ad0870b351f1e1f48617084d1ece0fb861704811cee412873a8e8f20f43e3415f82be1ecc4078746a127161424d50918dba1be2847c82b0f5d423630b823ea1171d3c3f647258e4a1f2a844c8310ef1421e81687ec8fb71fd43ed47238e461f5a842c7b50fd21d92841c58d094142063c488270ea141fe3d7882b100d41f61d783b5161d41ee318865ea0f320ec33c50778f12209c41950758b7a41ce2e18668a0e316c42d98668a0df1c9c41b506d8dfa41ae33d883b907620f44085069a092192c41a8679102b1c9440a5049872e4122833d029105941961cf83d2a0c707e40fd8384a0c30ebc1e3905fa0321c0a82ec6dd074e196c37d50418756410282dd025078d41663d1874f90621d3a82bd0250789415610583a30565414e0a481d08f0f20c43c3505187d60fb42b5504f89ce1402826c4e70a31412e325829aa093160432586e8a08f16040e15025a05a1e8a395c3990c9619e440888130e561c843e3882f2049411615c820b05b1410e0ec81dd1305410616e8332a07f1604373503d830a074281dc5f1081d1fe63ae867190521da2337c66f0b7619c23d4c847078a1ca639487a88e271c4c3fc85aea07340cc3815037902e210a81ac2c52067210c3c1c8170f051dfe41e877ea063050c011502f8cf21ba4409902d906220ba815c741205320f441d502786e60d02812c6e92047154c2565021873a0f4a80fc3a3056940761d7901b8e060f2480cc83b107a1e8280bc3ad071a0f2406387a7038a1c9e3938754a02b031c0e29013823640463a788310e850f36260859a87970f341b183caa01f15d41c681e1038540361a883ab0795) (q (ReplayFast.packedGroup 6 0x3c040f884a9000a0f7c79340058166016c6dc84a91e4e00cc0024dd5889a09026e9d0970c1e3cda54cc5d5046100163de87ad0ce200148bd813d063a064a120d18f1e66090403488311b92465c8cd416582ca052a3fac5d30c451ef6019916e84832a646e190c3153236dc6e0805f0f7a46a46e4914d04823ccc13680af025a35e480a87f50b9e179c6e3803308ee43ac3d68dd521d21b342ff8dd295332a6472ac4a91e65373e2ee917c95331ef454c91a91e212a663de91a9229a09048618f3304da12a472a8f051d122a64789819f1e351ef68c78dc11b96430c6db914d04823ccc3de8a991b9b09346e247bd9b6e37046e78dc904861ef46e990150c1a37328d7c507081d37368b086751b993c4e50d81cd044e0eec51b4a999e262a628c7d1ab229a09048618f331ca212a478d8e890982067c8d88a4e953327e454c817b1501373e035918f1b9d405e2f3840c9e0312a47824e578ac216a26dcc5fd0c063ca2120cdb90482395c0968dc29caf09048d590c3229a36e401d8e5700d2465c0554e579b6e37046e18f33032a37240dc8db51b8a3c046e590150fea1b5c2f383171ba2395c6e34f0180c21ee41fc876b1ba2423c8a88dc7006e12dc8704241a35645346dc803b21863ccc12091af1e663c042548e551d123c6c782810d06463c4c4df424183723ccc2548e551e5237f47448f1b00b204fc0be8f0500d209043089016a35f04b48d74f1387760732780c26500d202aa72ccf011e1d395e18084fd0a8e2d326c8c4a91b21394e1308069107939462548e549c9f395c7288e531cb2393c2ea805b102d36e67898d79037236e2789cf33235606e42548f12a147073c2af90a2a363163c0e74f139b223c4c74451af89523c428d6c4a91e59142e285903aa35701ac85051a980d620aa851c1cd039e0de41bd85610296428a8d3c4a91e51469623680bca347312c2b551a188ee43aa8cfc5e30c59466e41e90149b7336d40de8db8a32f09846e1518f8c1e1092249c49322bd45be23b90e0a2db17b420646298c521b4436b868d0b99456e78884a91b85453625e8f32a1bb20fc8169048a1b70eec89750c380ce3ccc861866f2029430e850866f1e59412e03381b70151410633a8f2aa02f3cb480ac4a91b9d3c4e0de8dfc9e033c4c1268f00907b18448c248318c2e1092415c609084920a62ba85988d0f4144343417d8bfa05f2413c435229920961cb9014902f17f48c7480d80aa4372065c3990195200e1cc904a9003077480b47ff87ce466a3fec06f232d1fd6302916e8fe701548b647bd80c61ef22ffc3e10bfd1fa6031915a83df07bc86147e78dba436a076c4b501d9080e0f78202841307bc104420783de081a1fdc3df07f51eae1a49040883b0f8420e422f83e208ba3abc7ab0ead1e5e3fa87968f9b1fd43f947c58fea1f323cfc7f50f891c763cf871c8e331fa438c473d8fd21cf2317c8170c5d1f0e40b87c28f7f205c3df4745902e1d123c4c8270f111dce41387728eeb20c43ba471190621c423e0c8310f811e6641e87988f1720f43c54283904a0a0a3adc8250eb51ce64158738800b20a4002462f901a18ba2d7c8030b5d1f9640085ae8fc71ffc2d747e18ffa16ba2abc7e70aad1f7e3f085568fbb1f8c2ab47998fba155a3cbc7e50aad1dd63ef855686df1e641b747118f2e0dba141c7750505001638880048e331c64002471d8e3a00122e1c5c30cbd457e031915e86370fa418d513583ea44d2102c5db0409147e1f6851e87b31b741ec50df84a6437a38bc3e70e2d1be61dc86f8884301d421050c587ce4312852c07521491a3636f868c851307e4144423b83ee08ea237c3eb08dd088e0fa8222844307d4110421d83ea087210fc1f5043d08e60fb823888170f9c205441187ce104231cc6e10c711bde36e86f68deb1b7437a46f38dba1bca212c3e9084913ce1f684f2843707d410d46fb8dba1bea81fc39b207d10361f3840c88130f9c20451738c2645ca8cec06f21811ece03b87b2a15f0f9c857505d8b1a417202ec05d00c637028cdc48d081908f601185bf047943361308127219946660bf8022a32f098409380aaa32b04b405342bd8d521c3a118c5fd03e2463411842b7856e0dd415e519382da006407150b78c1e427a3cdc5f9231a453a1a3c44d07d2148c1a347698bf61da485b91368eab1d541b787f50f351fee30886688f7309343fd476983e20f843b487b90462107418e91918a1e064a407c46d093d1ebe0208457229113ee05d80fe87f3093440743f7a26e00dc1f08807100a20ac41487af0f720fdc1fc841d09f613dc23387d78aae1f5c28c518f849a022c8c6d0fb0c45462e0539189801203fa8c3c615230b07dc11e424183ee09040e65183864e144c5b747d190621f428c0d05907851a1e343856b029213ca895c2ad225545fe03b87c6a2fb0f7c1fc517b83e208c23fdc1f10bfa1fea8bcc103010d446603981f7067a44623ebc7d7104e1f828bbc5d3226d45d683f9136889701d4225517387d201d42958424a2e31814316516f84da18b28b6c1a7060243728b5c5dd09fa1a7286ec24b064a4374045473f90521cfa8b4c1b9007a02b222ac5e708a91dc63b8869d0f3e208222ac50708a91e5641e879506dd459e1dc81cca2cb13f453d515b8646457a8a3c1b9007a02a2211c3e90c12113c211508d83ee) (ReplayFast.packedGroup 6 0x413a94cc63308dd4a5e1c59254a52b17cc11150d78ae247e486b5293817e04da948c4e70f314a3e326928d896e491a81ad0350e094a2e30a823a819709ec06552898d2e0c1a943c70907a94a1616d8384a5071c341ea528180de08e293fc27b0c9a034414d527d84f649ee11382c0a4f345cc4188340a487490c419527785e61e5293ac5ef043d49ce2c0864b24b21ba2901c14d2405494e1cb91cd0d2e1d5c41c9252a4e315f4374526f84f6465a936c68909e549ae1ce83d4a4d31e543bb8296a4cf1aac189526580e608e2931c5ef043949860ff827b23e1497e824882d24bb40a492dc3b30e05496613d882d106a1dfc3bd881505820a5c1248676a4af1df439381c6a4ab09ec14d52538c9e15f437552518c96491a927c57d21ad493641b924b8f9a13042ca448188ce1202924c70723a9491e1d79078a48b482441652438fa61402920d05f078948fe38c87e4a47b1a3c81f523b875e1c0291cc355105d48de26c91bea46b03cc6ef5233908a1f3425a8594a4630e5434b86e68fb71f6c28c522f8e1202c2916c4670f31489e06d9226a4570d541e2522984160c42913c0d5004548961659223841609ba910c2e70629487e2b0849ea43b17b4207521ba0ae1b9a906c2dd241948663978084a42f0f1490ad0250dd1484e1d387070b0e1bda908d1110e01483e26c80df0275483634b9077872a41dc373520b896e19ea904d0290e05481e1cd85810c761ba2902c20b0625480e34783148663089c1985201844e2a728ffc467095947f60a68316a3f7133486751f9906e47de3e68594a0f341e438151f5876e0f4a8f9c58f207947c6325904923df44e414b51ed85ba089c1b791eb8f060b028f4c6b905ba36e28f3c3b723cb0e841ea51e38f9612aa8f0c46723b9477e0aa81c2a0ef41dc18351dd8e061f2c25651db863247661bf82b4a3af02fc0e351d58d561bda8e9c7971089474635486f6a39f1ae438051cd872215dc06891cb82ba071a8e4c2cf0161471e24091c3038d47168338700a3871f0c3a947db8fb621128e0c5f3043946fe237856aa37b1ad41a151bb8bd208728dcc21d043616c40039184a36f01d485051b5876e0f528d4c5e9007e087a227c44f23513c6679b82ff1e3140c60369030a36716440e851af87220b741d8827b235b1c443c082c4a16f01c485b4dcf89fa373a8d3c02d104d1f7639287dca34301bc41e519b8bfa188a8cbc7950eee0a6a8cad071081d463e022821ea2fb0f3c1c245218bea14828bcc735010d45d62c881d2a2df01242f9830f044145763ea8514a2b7011c2054443888646ba8acc5d30052069c413514d8bea0134208512b876e4082870c7a3078d430e1448384a14f00b40444147828e13ca84fc02700a245e2290c04d081d1476290851d0ad5426639a915ca08317d422887fe8a17012c28547ff808e1ffa79bc2ff1e6d405603a90a69e6f177c1034f3185fa29da797c5e123413cae23586389e4f0b9c1a14f198f220d7a788c6090c593c1603480ac9e0300dc17e82069cab017c191917a9ca314948d54e4f8fa61f7a6e5c039085a372c1034a999532201a120c241015537f62d8909e9bab16c410f4dd381be12726e8c181221937362f4821e9b9742ac40391369b930bf486f8dc78f220d826e2c5f50441370e1cf83d31b830dec15c4db9a2261bfa6dbc04108a602aa6dac5f5043d3646153821e9af300fc10d4a99a156081a211c06b08451f1e1dd83848a1314240b944a3854e038a117c5fd049e08ba24ec49d0ab6128a3dcc5d522ea1ef23cdc61102d1115e1dd8342813b201c84784b921c1001604e8dd51b92001479990151ca6370a222c77b06dd0fde0a190ba80bb06e402e409d9caa0272120c54d014d02767998005013a01a441e8dd52359027603482610f8e3c42002c09d000a370a04ece55000a3c4403590970c1e3c5202ec4f502dd001612084610009016614582d4800b00141208f331baa02746e08dcb1b92017422b8dc7085215342ea84450f7a35e41fb88050ce201640338db70f723712222d08f100e0fde6e69136813b375400282411e66115c78084a91b7210a47948f271e3617541268623100e2014847809d0f7a019c0db80591b21027602d86710f72394204ac05f0f71016601d9194800b0904315800504823ccc226915a800b090479980051b9612a479480951ba500160028243048210a402c8dc11b8a017c19182310ba617546e891511b8d016600282411e66016478080951e09016622b80591e32175404a824308521e6c79184a921323c6a02cc059048610a419184a9089a2a647934005848202540528243085200146db8dc11b9637142fe844d1b92017422b8dc70baa205c118831d0326050c1fb8db4800b090479980051ca2025421484452132393a002c241012a02942148f331baa00148d38f331e0236e402d82431e6637f40c9831d013a45ea6fec05b04863ccc09e8143013a08bc02d81f11e6612a41218f271bfa0f7c2ea80370c46201c07a8714813b19c440284a91e4e175431140059baa00141208f33234e3ccc7808095014a090c2148f331e560c7404e81929e57016c1188f2b0ba612a4797912b0dda3cc204ec0a3013a00648ac8f3309524102795c05b046217442548f2a9e270c741184f05a12e183c78540058482025405282431e6637548d384571b22))) (q (q (ReplayFast.packedGroup 6 0x20f29c8c3a3070a4e440b3910c843308648ec537387464ec45ce83b927ca0b9c9ba93db12ea25c459a83b50d5a4ccc99683430682210c0c68225107a1e0c1608c3d26e54f969d893db173a0ee49d093df27c708e494093e180e607329efc66f1d3d4f761649020a7b74ec45ce82c927b30ee481053d585ce3cbc1d186ad0d4a4f5288dc06922351e6e034879aa7af00f418b53d5a6ea1734999823506814f4e6a293491e8d4f46450835b11911b0e361819106854f3e0bc81d0a79b41541bf8310a79715f423c86e8a79334ac1248d70a78f03cc16353c5807a0c429e1d3c306b60d4454453c394760d3c50053c1a20a1a729dfc7a321714ef6174814306214eee1c683c8a7434e845bf53b9871e1b9a9b0c55926c14ede3378ef8a76b36d418b53b38d5e05ac18b531d818e4ecc14a81fd06220c5c16d86af0f2a2ecc3a6931ca7671ddc3be87950e4e0b6c98e83150d5e2eca9d8c38d20394cde1d19337062137366e68752a6fb4df424853af898a20929d6c211062d4eae0fe8312a75305340b581c3037e15ec0638ae685330e9455c80c7263a06fc596814d0d621bec18b863b05314e9e262811aa74b0dec15d53a382ce0c429d0caab044e2cd29cfc295273b07f418b539b869e247a9ccd06f2619487e2ac921ea08b40b43a783a30b02480c823930d207e1ba41bf814d017e1a3c8225397871e40729bac6e126e91ab61d182190d5a0c4a9cad31b058146660c19198a727019405550458c7641129c8c3a3070a0c4410b910ca71f08643568316a71b4a7455c538b886a3eb29c4c58107364e140e15387842e059c18b5385a0de40fa9c1c77b0ea54e062488b26a6ff074c05b92eca6fb41641e4537b88da4bb29a1d34306fe480a9bcc07303a94dde99d8ab8a67b0aec31d933ca6874d0c15c5375850e0e129b9c279070941168228316a6e30dfc1ba8312a0a7074482981928d1b0bac346471b8e36373a9b7c313062a012410f536d91ca23a42e6536b8c962b829b4c2e900454d9e491834f11914d9612292f8a6c7010c0b75361a21e074a6e6c7c3268101160228dcca6bf03cc5855359875a4d629aed05907954d6e1138e94a6b30eac5855357816e41529aad33706314d4e1c29063050e17329a8c49115414d3e14280fea5db07440e9806d01fd3d6e9768f5aa69b00640c9534b9a163a549a4c06904714d1e2c086e8a68b13842628ee6a68702fc98653418972120299fc729078d4cf626286788c730a1c31c4d91808a3642938c64924e14a762c0929ca67741242c0906f25394ce61ad83caa66f0dfc15d533586160aea14cc1fd05314cce35f86c10b99115e1738456a663082c13b532f876a41e28f8c39b23e1470e1cb91c29b9717846e547b988621ee20bec05f02f94cb61da8702a6330ee498c52d38ba64b4a97fc5df25fd43d61ca90f4a57b0e8494352b3896a4aca902c1db2579477e1c991de9e5f0e8c902428380623cba0f9c1f305050fe60cd83f8a6570e5c95f53298766473a989c3a526254c361cd930ca33f098c8cf52318af248c26e7c0371b9d110e02584428bff01842ff5327877244ba6dac04d1b6946a613591a8906301dc4185135809a44d2992c3b925514c8e2b884c90b354afe2bf92bea643130483c5203873616043a7902d0386480c81f531f8af2055c1cd81c2a63b15ec94e44918afe124298dd0290dfe0cac3ca5319859a0f5a98bc599218e1c022abc4670aee155a98ac18507760cfa989c6ab0de94c461d083b9250d47661d191d906254c3e1d1820b23b24812986c58103894c2e266811aa61301bc88d53078cb60f62248c0c90389121e034826101550cde24384910ad50cd619b836906694c1601585d7104d08be02a822ea607019c0a181b303254c063078668a5ff0c0c10352fd864608c297cc5e125f14bee06f865ca5f300e497c5109802e442297cd0eb210a43928a5cf01034e452c3b24f018bc23c024bec15d02ae25f297bc5d521d5110622092f6a12b425437452f7891642ba90cc73924310ac602282b0a5eb013493a471b8e3645aa8b0c61122c10ac62f782b1043d3c462f18f10a4eb0aa493a52f38bd209a431652f18e761cc24ccc99901a226d2977c12f007602aa976c2491e654b3e2c0839b0dd1114e2f6804108a64b3a975c70907ad4ba62db85c50cc1467e305919ea5cf028431652e58d860d0a87ac15921e94b8e35186f6a5c31a8c34652df834e0bf451547618ec2034a95bc049256d4b763028668a5b71cbc04152d980ae107296bc63121fd4b562dd8660a5a717e431152d18bda1144967c48b08194b3617e832514e54b2e23d843b21d54b2687590fd010d4b1e3059184a58b148c1a152c38da61bea8cbc27b0536465c3bb90290efe1c1419582c08fcf162c1d287e6a583185c03b9184a57f03440e251c3896a15c406881c523864aca95ec57523bd4aee0c5818f00454ae62ba8774a56f0c3c94a52b587ce0fac24c52b38ae21202958c27b01e640e2957c3bb0b2206440e852ad8aea077c94e52ab877606140e641878b22061c0e747d98e4a1f62954c591030e074281cc3b520714a9e1dd818d03994a968458598a547130c950c57503be4a7e94e829da116166a14cc29d06ce0a6294ec397018e07127e7c1df10b9358e7e78d63085e3f82119c23306894a6e025921ca1eb15e434b86eb21ea) (ReplayFast.packedGroup 6 0x1ddc0df939d05294d5e1cb8313062a07f40a69356a63b0ec481486fe829f4f541ce8dcd018a053c1738313062a07f40a6931d15de34bc1cb93dea63b0e6c823911b8e9a1a06814932c82a709ec14a414fa7aa0e746e6814f04f64d845bf83b1018e0e5c98e814d037e1d343a987950ef60b6c9d58294829f031488d93d5073a2bbc84e80c515960ec41cd8a1111c6239c9f182db27de411c986935f02a6053c0608ae70e0620fc420902d0e221e3439186e9207e0a04321853115d61ae40bd8339045a08ac28c871d0d0216ba9f7cacb07624826904874ca7c70ec490193e1907e1c0a9efc27b26af4d5c0df539d829a4e729eac0c526ed446e062911b27532e7458b936115a94e7e16d82e70f2a0ec45b3511b873a37340629377273e03149bb83b9073a0f549928aef15d64cb441f920305ce446c35c866f0d9e3bda9bbd37716694e7e1cb827b27aa0b6c1da8795018e0e5c062874d0eee4ea49cf53d5818e0e5c0628313062a07f49ab93a8a79b40941e453c985ae1c3c75a53a7a04a40fa6e6c6ab1b994e361da82c4a70b03cc39553818772074a08fc4d1023d37366e6938104f6031c1da9385058a1dfc9b15361818e09ec9b053818d1e031457783b527014e160798dcc832316440c881d4a703491481f4dcd8d1e03146e653638e824e9a9b0d29d26b71d4c3bd8802a6af4e0c14a511ba6762b2a74ec2531e81045e06381169b9b2cd49c2938c9a633a741a14d2f818e2bba68fcd2f1a3e094c698451b8a36343474b824f1d7903160628dcd071a4d5c82e935b1e5e0b9c9ac83c90f421e8c814874f265a4e026e6c0c526c218ec9ab905d22364d6c1058b8f0afe03246e691fd1d854d86062935726c24d6c1d186fb0b16082c1d18f2f062e4dc4174936305754f162728ee682371d4c3a280f302354e46266932ea6c3446c9d8935b04160314355905d1e5e4e1c18b9371171e05342bf80c91d861d4c3e193610c764d029b0c379018a1aac82e935b04160e8c08082bb26c21bea9afc57b26bd4d6e9ad911b27f14dce2bd838d26bf055c0e1535ba2364ec4062935720ba2e3c08084cd09c23aa29abc6ab01894d3e11c8f3e9a8b35147a382471e2d4d2e2df85c50cd1462e007802102dd44961dc83d4a2370314384911b018a0e8c1ea837907461aac98982a90625446e91780c49d8703240e046bd87361242062c0c527d91a361cd9046818b0ee406244f189e21af4352868c9d673a841928ec49d2b342481f4e63885a356a708c2e7067d374670881991cc536e60e8806d03a53426416879ba0524ca2342c2531b950c7e18f8db8891f0dfc15940c5a7620314342848f07464ec41e98939127a4f52247c6850416123c3cd82770c1605a403793e08f370e8c1e98685091e24e449e810100d21e6c68481cd224a4d3c82a4d099ba2082c1d193bd27ce164468481d29ba3082c1d1803d00764f32684d2bb221a4d5a3cdc48f07460f4c3cd911b16ce4aa45cc86b91ded1a1624783a307a624f40808a93185e3a8c34282e7070a3b0c751868505ce01cc8c2860b1d56094c12b8e851a16085c6e893c48d0b089411d934b0c16095c755448f87460f4c58b8939127a34241058271091e2d9c17383411e5e181c34285e526ea1732247c3a307a62c5c2478d089a6f00ec054448f841609c4080862b170e13447518e951d520c942728eb30d924c3c9b8848f20a934261d183d3127a0404549935b185e3a8c74a8b6704960b9c19f8d0b00ce4f140c093909a0f4f2469b48c79926331c1298c56818b4dcc9f780c5118e341c08082e71a123b0e1a181cd1d3b185403791849a130b9c1d18185031a4f148608e8b053e0e145dd8c3104ae30e2683ca6f05ce0e8c9f9932c918f03149f793e2822f4c3480881168fc71f8c128824b1d051f8e68482451a0d146e28d824d0496345228dce9d04ae3422062d3fb018a0e8c1ea83a305ce4dd41a086c10d8e19ac189829f020730f41c240c5a7f6462c062810316164cb442187450cde4d7c9ef8ec1098a092c08e410382064c94598932910862054a01866f098a19ec1268e9e8207089c9ef40c5a3164fec99293ef151203140818a6f07624c94554819526e64ec41d182f102020d843c986b9265220fc420902d0f1a0e6c2c093f5207e48f437482db270e18f4321851b039a090603282408a370ec446388c302f2060c19c80ab045a15143f18691154903169f793fb23164c94062810395522a2435c8ec120e63b0a062ca8926e629bc1d893251552065435c9329107e2104421874f205a1c8c3c188150736160498693ff0dd2040c08880c50c860b1c33d8323104e146a8c5d3ef02024ff45118a6f161601ec1a9918b1a194ff69fd83a327fa0f54a009405147601ec6848d0d049a1b6468a5405844e342474b82570db23a72a00d3fd27de4dcc5008a892802500e3378ec0a8030e6c9ff807d034e2a6c823874d20524ca429c8aa8a7ff19bc68c430b86160e126dcc3b1064a0afc6dc53fda7de04048c5d18b278a019c17480a7032600242c892eca3170734032918aa7f74fbc9fcc10105b14f161d18067278a029a9f8c3b527e14fde7aa8d3704a23c329e2c21727894fd638093f3a40620fa9f8c6ff10861e0c9e353ef85924fb638793b6a7d7134483553e98c922e3a9f3c067032541161cd9044a7cb1ad438253db80e6)) (q (ReplayFast.packedGroup 6 0x40ce1c78349246240944174113a8f6044a38ed0330585044ea089345077249ac99283d5070e044c5778b5f16fe2ed459a829584f647a2089c3b928224d14935932502262cf45ad86311581044e1dc83d5070e50449a2932502262ae4996883f205a1c72089c11b052a044c59886319a12412214ac64b280a2c2c063858104f60a543185411a68a0ee49358101030a46d495580b106e64c5403782d501fe098400480190376151c0ba534582364d1489994108227192c13d93a90eee204492a81130cf13ef641690488c633f0c3188fbca823075c508534583ae298a14ad411052a071a08dc11b28ee4d14062930716a64c445a483af26f94d16062811b16be51dc1cd947b287d046ea3b811b260e04049a2411ba8fa046ca3f948106aa519aa40d44928fe0404a3e8b9d098a0b1c7d98b950a8a138aa3fd47d02363b141aa8359148d51f6a3b947b873e44923cec391051a0bfc179879ca8ef51dc08082d51d6947068e092630de951e61d091d0a8ef090c08d547595fa0d2458550f18c2643c29bdc56126f551ce0ac904ea8e309ec1c887108dd70e543754307869a0c1aa29c53909c91b9681686e520f7422438882fb052d18c683d863128a54dae9b58baf0c9a2bba9b5c64926d54c1e1d39306a8df0d5c9ae91dea5c70e9c971546d874e0e12a1bc0bb28c9411ea1b9046a8cf2e741639466a8cb16242509465093d51ae2f7865ca8d3006400980fea8cf151c5ca546587fa138aa31c63b056d420684091dea8630e6ca185289872650d48409288a4230bbc1a043398766484419c546189c63b9aa2fc6d520b951661d794590e0551762e094518b8e19a283bc6970af2056483b53df869a0c129bec38d26f94d46354905ca4130e5493842c7a86a41bc918411ba6a2046c9d88b16823751449a882c7076a4f7c1d380c51692046c32d90d1172a4824a1a411b818a2d245c783930192046c248545987365162a2dc3572302477aa2cc83f108e4cfe697933ea8af07d40fb8270a8ab19bc7cc5451a6a24fb29dfcd2f277d4d46a289455155629bc16380c514fa0e4c1cf8709260e2a849a880c90237133408d51d18b164742a1ec36d05b650f2a2ad45114de031453e9403a65a20fc69794028973119c25c84ac81c3083407082b6a8a716c43355451a2420b1aa27c17b02b551361768342a8974c74416544987264072a23c54d09c5511621484e2a6c716349b1544382ba35eaa1fd01d16914d8e32a86f38d4e1bca80dc6090b990b1e9b18ab9058e2b541d680c515820e4c80d543986e60d0a9b1c2c7018a4d8c5a48afd072e4f529b1c2c726c506461dd8190a6c70e449b1901d162d4d8e063827b076a4d8c222c83f26590a5617e82f5088a0a52a08c391287d4afe92a9383257d0b1e98882c6a80b0ed41d98b0aa6ef0e848925363872e1d3c8448711037e0be414a47558c5609d20d6c1ad0ea10b1e3aa8aef058e50428c9c043232534be1cd94388eab5014163c2c71a5e03149b18b7f166a2d7c1c98aef04f61d548f49325176947a61d891e88eab0ec4577827b16be0b741c98a6302aa1d540df536395de34bc9b19376a88340a437e543f8e9a1d4c3ca877b25394d8e13d80c516be0e4c1dc943f0e9a4d8c0df80ef02aa4aac531543f876a4f96814877f0f2a0b0416d822527ca0d02163d33b058d50f61a0822505814a761b682f305290b1e55c866f265a0b1c760471da4620cce2a38ae6858f40a4163415b87661ae4199932882a305440ad871c8f3b1e7441c86e49a634aac0c28d3126290b1e1cd80c50e9a20b494e9047207e0c0456042c3858e0dac161543b8c761272a1cc74f205a411c180903ea51305749445437860640faa1ac3930af605740e15433807a05b2a18c6bd20de49c2a17d25d0e9937160268dc4a85b50b459e835516cd50b61a5834f169150ae0058013014d039600d800d01c947561d291d4a8530f2c3d09427a0525092943c0c715a9042e0858d0a8d43055c672469b874a4a1a2d5c6a10b561a6aa12c3af0e05508e1c58296a843175c103541f800e05baa0ed0d927fd506e18a80490625506600e800f01c54e8e10893a2a82f0e94358858b0df5505601d8486a827162425085650a19504685a8b9ca80b4ceca02540f8a9a2b62a06d3ff007e0c429e1d3c316ce291c1a98a92a8170ecc9fd540987560f0a8fec68f23f9501e2a184e2a80b4e5c56a5401902a19da89cd1390dc94ffe1888dcd043d4ff62f7865ea7f7131483c53f98b76197a9fac18d0312008a9f9c00701fd4fbe31d814ea7c740649d6c38b079106b63a581aca73f1a3c0a6904e8d870eec361495792ae256c01153618d724ca4273817b0fb5463e6e6918f06214d5e421932c9b9b0c442f9831490030eec1a047c780ea064a1b7c399053644e4375429985ce1f1a0a7c313070a07f413c8296818b053c1d28dcd275a0a640628397018e09ec9b0935705b6200437d863b05361dec9cf83ad06dd200613d83970ada20049cf40c5a75a031414c8ad527bf0e349eac3ad07924f2634087a085334eb40a780c502022c5c55c838d018e0b5c6c280e90b1a0a643d1923ea75b4c440a74299818a2ae41cb874f21120a629d5d38305354ea61da93958efe4e529cec1672759053e080814f077a03149e4523f875e0f220a7c0c5029e4ea2115c22d045648fa9b0c3970e9a) (ReplayFast.packedGroup 6 0x1b749fe54ef8dc24c029fec2a927f9429e21d90a6a9d701541f486e10dbe07d4a6f85cd0b9e53aca77852325fa309aa77c6df29dd53ae36f94eb29df148c66254eb8dbe10ec65085238a461b12a73c435087632528d3c5d5234d536e651842f17a9307e192832d183d30761e9870e8d8332bc2168ca0888717d4221425da9ca3074214825d081b14948db425d84ce097460e94eb048610a401f86c129b6148482585270a0e1032a6dc42919761ffc82546c1885200fc1be83810d820d04981904b081a1ffc65dccbb086210dc64a4cbb994a10b464b47ff8ac60df4a76440da9ba10a401f838306ee0e042fa8521081a454427a83150446037c15c863b08a631cc2188cbb29de536ca738c61181232e4192867f22f60c043b846c18d821b3c65846c1885210b421886c129be1b3c65146c18d8216c401f838306ee0e0498186cb062a088c6388c7508a61ffc15c54ef8ba2174ca6b8cb908a6332aa76c12903a553ae135826718ed30761358267183a31daa72c56306fa074260ec24304ba099c60e94e4a9d3184c29586c4a9cf31840318ca498b3158c1be81d2983b19c462c8c6f012a3074a738c7f064a457c6398e51889a3942a73c67118de025460e8671068e149c639915f063a41cc63d54e584ce09741358243100a31dc62c85fd0fea31f431185d522a231c2a71c60f18f553863678cc6a9bf1b8436f81f507ce17d42e654dd8bf617f462f54db9916114c64354d9994e32642178bcaa9af17542e98c9ea9ab01a401f825d0155534e9358174a9a313243249094a99f17542169136a99b0c0438d41ad82ae06b49af54cb875a0f241b382c4a9930e643259094a4930e942c39248a98f1f3441454c582ae076c34694c3a11620a29fbc58f07720742885c067007a442a695d3f7049609146954b3b89fa2cea720c2fd05fe39029cdc8c5273624e2a60c2451e8d52fe03280a8a97b04ac27154bb854e36d2042c027021e0212022c2a70089441e3019106a9730c0c70b54b79d0e3a5c1238d0ca96b00e41045105a20a0822a59c4151f3552c62c484a09e1311ec1498abe9a673c246938d4f048a34ca784d4b104a2092c78454b19e3e091c7a749d1899e134c4e8541f8026507a0e0c29d03811bd61d086f4a6ab0e8c1059354a10f16042ca9087207d50ee3f6874f205a4c3496780bf287552be16e944e87af0e8438583d6a95b0e7c8fa54ab871e192c90a93aca9531aaca4754a789820f3433c88150fe149061d79240a94b0d241e254798e1251e2304c609083d3cae3288f2aa22709ec889932ca48748c434b9242a927524c21d84351eed3b0e2bf8ec2a60b095498243d9874e0f62a0ac12d28294bfe01a92fea6330e7c98c5205872648123b4c0630ed147b61d891eca6370ecc98d46298c4e18a284ac573212949e603a9278a9470ecc5804ddb871a376a10cc5e5043143268648598a9431494a4d549f872e071211ec1f70479376e8c081c499c3141418a4115822a04346704d699ad204246ed549d829a06eaa4dc0750849526630b85cca92f15c42b78a9ea92b351c2168d48a9273dec2178f80a9233e7c2178fa49e833d042054d418dd240b41d787a3078934f61c690d49a77350469d842d1a79523e1d286faa91b0de41b88312a9170ebc86a548783ea521a277c3af219505962778164a91305bc18b548783f20ad2591c5710ade2c8a91fc38f247d521694091871e4d520e2f285e9062552062f3840ea8ff0ebc9e64f41809a3d02a3ec1f503ee09ca7a6c1f51e994d4e06e802282cb0ba40b2499183c2077c4c851db87464d4a7a6c1f704dd3c761d191da9e0f17b42044ea988f62b5a6ddc06b007e02aa085cdbb02163aa2692c03f272534860d981d09a3f34947838d210492095468f4f079a4a095c1268d1e9a4334841278f029a4b3494783824504a2347a783cf4d048e3532692cf1d1e0e092c692547b8b2607841ed81db13013d061d1804700964d52696d47b1e7e3d0412b8d2ca8f751ec6a0824d1a7151ee127824b1ed951c6036806f1c21518e1c5838f11d54da68319369070950b681283caa79b0e3c9e693b8a69b00449a64235813e189c11a54058026001c0ba53f3a65641649d64779a4aa1de499652bf81a2193495f53e984f60b02939c39724e54d1e1cd874f205a4c349a380bf28c54dde996906724e14d1616e9470a1eb192c87a4235846a09d28a5c02d22954a1e3319000a39f44d411185ef0931472e9f48b9ca23b50b45448a7d06922a4a888c1dd127113360ee893c89731a5c0ae8cf688ff00249f943d98cae1a9c37a433181e612e2089d4050225046e1d986b9239e44441984113a6ee046c08983d907b60e9c9838b8f019215fc88e8b67076613348e88b95250e1e145a493130c76472c41f87c108fe0fc49a2478587261e12943c3b30e9a40a48e5d1cf232f14ec5cc511da55640f40778559212218ec9a0911d09711e162bd91ca87b34ddc56a8397250e046c1ed811302022c5c16b83b504f61e145b3919707b20dc49548b99074a0a545a443d98c7619341ec8b8e8f0b2c5c1da818525564abc0778b99058a19bc3c28e5f098a40d43e28513095d51de0ae8e3ea6ef4ddc0895467907e139c3ba543f87164902a08c0ef255550160ee811aa68b15345c341138202044c33784c5288e40123d4c7a92651044e08d811307b5)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec72786d70437329c64c842b196502f6214806d06ee0e0405e85051b8902f60368429007e02ac221801906ee0e040fa9169017a489c8c7821a817b01b401f84290ad20e0c05584430a4645a437083770aba1b741c080bd0936049c638940d1b9a197415c4523a5de04a405e444380da00fc21483810ace07d43e34213885201b41c185690702159c0fa83e90426110c01f8dbb00d6148c0968127017a1f1e3e3802298e301b41c18377043608842f782b88f8f45248b4814a8a47148c63894e329bd14168a88e4e84bb01b42b4855d25ea52ec24f4213842604442918c990f8e537a109c523085210f4109862107d201b437085690ac615740fa8dfd0bea3714a6f852104ba43c4178860f09ea319c65b8cd10a0a333c33f869d103219c48a78421184937f6a778c9c8427148c20984290426535c36a8ca2842701b46e285210d5e084a221c523178a110ca6f452387d21b8436f81f50a4610ec6fe85cd0c1e3c4c0358bce9e27148c21d81f51bfa10a421b8f130dbe1b841f484430b993c4e0fa83e900da0e0c2b483810ace00fc6dd821f229245a40a58023244e02f4093812918e9393e8b483149bfb148c21d84291bfa01ac334d4ef179d148e291811183ea17a40884523a9de330212dc6df0c26148a10ad08d258a20c2036c06d042a19a412d8c7299c3014c0d090a68cd301b430b825b0dc219a463d4c7fa0fe373a12ec6e10dbe0fa4a4c421584ba0854036825b17810cf6293833c98df14842838ce0842b01b412d825f042a31da30ad4e11989146637087fa842b01b410a86e10dbe17d41f390ff04b631ea10ac06d04b631bc28c84350bf6090c30a802d234e069ca678807100a423c874821525ee4b642bb84e70a02119c7274c6ba99e203683f82148c2b01b412d8c70867b1b7c30a833d0d8916b63658ca08a3301b412d8c71048601b421a805704b645dc4058735214e31bc036825b035230ba220c42d1b9d08562ea843b22c5083e026838306ee083a109c5d10ba6332c65c84411959083e82092d1057101b61be838129ca53d403682130a32318ca7083410b5a329c1f494e10dc21b7c0fa8215041e1fce2e687c78c1e330210ac075198a1b7c36e87c718161fcc4068cc30016084410a86b30a8e14c40c947c7828614940da87c6901b069c3f9880d19860bc494a45ad848653d4036851918c6084c12e94e1198a02343b7873500aa104c6358c9929b200b42d64c6b8a3201b4a70841329ee537a2d6c089035230e228cc62703ea17a40888269042653d437086df29be173428c8c728a571b64658451986fa0e04187842f0da20d0463f862b123a0c9436c8c6c8927124c883430f8db2328a109c06d04ba2f2c1348bc082231b8436f83e9203501b6a7a94e504ba01b40888bbf178a084c5e3852500ea097422190968427097412194cf0baa10b4031881717a617f4402867121d245ec20e831d0a1e41cc5e7411180da097430d827529ea53940bc8243022217ec02b8435042600b42ea94cf104e201c40281a9211e19c4874916321d610742bb84e708ce1f7c3918519011a30b2109c4350bf631741098ca1061e10d402b85fb100a19c4874917b083a0c7428790731939084e04690fb0a550446036825d0c3609d4a7a94e5048607d41098c5d192a0154088808d0ce22014295843d0842325a295c5fd061f455c9fe8c9a8223325436f8ca1022214ac30991730b9e1b142148f12842753d4a7282430baa10ec18791230426423c4038623233653742138c6a8427090ca7294f5061e448c21d85d522c613d496587351016188c8cd85ad18d2084ca668c00a597090ca7294f5061e448c21d92cb29f253a46348dcf180153a621d85d50dbe015411890a7063a069ca748c06a597175421d916309ea090ca7294f5061e448c0a1821300aa08c4853831d032a06a461a85250f8d084e0a180490dc215a42b1855d03ea317c63583e922e643c42a6821302e5448e21d85d506fa0e0435a85f90682188c4038805211e19c40468c5f18d201d46e78c010a4a2fbe0a181b503250c3e21d85d5005a090c37086df0dba17cca7d85f90c46201c402880b211e19c439a916321d6023427a84710d660844105830f0cca300463281a7259602240008bdb00a204048918beea9f717cc21d85d50dc215a436f85630aba1b740fa94fb07d2173487885f70c46201c405908f0e6a458ca7c84f5061e1acaa7dc6cb195d53e66358c1300aa1dc60d390a682231b842b485630aba328464a83e921e101b6036866f18cd01b63b8811129be53d4a7294f90c1a149c365824300da45666679159181d01b6a6f85f7028606d4283852108a232dc21a806d100a1fd4667406d8ce2457c254831d032601b45fc54f98222104ca6f861b29ef19bc30c477182220974a7a8bbf0ee21b545ea477180c6537c12e824317a2174ca7c852109ea141c5dc830129ee2f4c045867f0ee153e60318429102e2f4ca7bc60d179d0446a6f825d02222f1c221c60f179d0446a7a825d0c3609d4a6f93fd0222317c65480550ba232ac3068caf102e10a429085070a0a301c3f98cac8223537c2fa83e70dc215a42b1855d03ea43c43078cd129be183c6648c670ba2015440b84290a42110c2828c0f0fe6333a043c0270222021aa7ac66f19194b2e01385d1259553ce23d90eaa9e3015440b53fd8dc2) (ReplayFast.packedGroup 6 0x176403080370052406c1f080bd00da1b8436f86dd03ea08846598475154622ec45b90eb0c7a17343d685f70ce2330438990ff0c1a318c66286b722bd088604e8675013a176401480bd00da0ac46c88be10442202a158c02918e90276014901b0dc21b7404e946b19690276030802920361f5c15887b90b5a1db404e8cbe8b5b01b423b8a9f09fa16b466147b980c20ac405e87b9299e31fc5eb42b18daa1b5c66387b9199a01b41588bea8faf00a480d80bd00da2f2403680bd096a150c29f8a9a8443423c40394ce80c300a480d80bd00da0184532822108ee2f22110ca6500da08840308029203602f454b806d22de2f5c5e984f5101a150c3eb480d901a2f346358cbe901b02f403682b1176e20345f14bd780da332c1588be897a7027405e806d152f11d45e44a6580da08840148061203602f43b68cb518ea2f4c5f08a6503722a5a5e9c47b1793150c54a4a97854e04b48a0480d901a45da030c06d04420124014901b082602f40308a9717922f845538463152a11ec65a927518e9084e45d8212979301b401482b1196a299463a4aa78db232f2532c0292036104c05e806d0dba364415385e908c62a7454a864f14c92a5e0308029203631d454b8be1054e04b40744a9780c200a480d82210eda32d4036916f1972177405e847b10162a54847880708c2533c6594a79954e192454f480b806653ca3b6c6e10dba51aa030c2210052406c3b6847508ee018404ec06d0bd202741588d9118f102762f486e10dba19745f2406188ee11d403680bd00c22a5c1f983f50fae29e45f18bb700ae533c405809d22f129e603682b1191632fc5e6882718751f5e036856306fa1dc688581d080c311d423b806d22de01240148413017a118c0dc90d902de50ac3eb8bdd17d22f8c5ec85dd00c24bf43b88bdb23422f9a3ebc06d056204842548bf688870194221477189522f5a3b6c029203601b454f8029203601b436e8aa3017a2a542a4854d154253144fd45ad991e01b445d86e10dbe0df41c081f50bd217343058607068231a466a83251505088611080291812406c2ae85670a1a17cc36b8c0b0dc21b7433a865d18190886014901b181216b411086d5182908860148413017a01b437086df06ee1b741c081f518220c548398221001e00fc2e684630c0a303a2d6c06d06ee157436e83810ace17bc2f98dcd181a30442868475153e2a8c34b8a7880531f5c5e4845d005216b42e9876d017a1b3c6508c9118fa2f4ca678807100a202c84790e90e6a1dc25e4c5ad0eda12c405e806d0dba1f5c2d38bc90d9e31f6648825721f22f4a5e4ca9d153615cc5dfc59528821faa3ebc0290b5a174c6498ca31886209c036856306fa41fc5ea45ad8eda2f2430a40298eda2f240148cc30d963312014c76d005217542d694d680531db405e806d0ac60df463e8807100a202c84790e90e6a00a46478c9f177e1dc483f8bd08ee317ec016916319c24b6487584e708ce15dc3eb40298eda02f403681f50be645bc85387711942320c60290f108ba2f1402b8029034e0222878c6e10dbe22d42e6860d19391dc6036916f0ac60df43658c9118261dc483f8bd298fb17ec05e8c7d214e188a3b8c0570ee1429e3b690a70d963242853c25721f21b2c5e94c7d817a323c3118bbf84ae09345e88c69177e31f2839ca9d152e1a5c53b4bbf88ba04cca6a476d817a1b84839876d177e327436a94d70ff643c25dfc76d017a43e487d851929ea175484690a7177d43ee2ea90faa1f3158c1be806d20ff41fc0e8476d8eda1ad45e48413017a01b42b1837d0702159c6608c8921f241fc611852d0686460a87ccc890d6a0df41c08bcb0a32318c542c3410496439a3b6d0730d6a2f24036837d0dba0e042d386d508ba1c3c2a183bd21f233046618bcb19121464631834104960234192876d15162a143c9869706b943e6839845d0daa1b84a6b90f9220e1fec64e51078dc21fec87dcbcf191a209c61e50f9a0e61b54a6b80bd0cde32348468c66a1e331748468c82a14f209c616508d80c6205a83fc03f08ba4522839cbc9198e334c6518c8120e6333483885d5017a01b483f8d9117d611ec97b87ad211e43a440385ff226e30a484693db18d942361268c92a0ff01b40128033043e0a9c5f55073a7fa3202820c1b503a13c4e09980ae904f095c01681a9104d2f2622d8bc8811b092c0464bc980da17a48b88bc918f6011426f4bc980da17a48b88c59025631ea291c06d08be46a429180af0a96138a291c38306ee148a109c6250b99083e1078433085e325a107cbc908562f1205ec20f017a01b46e284290a42115478940bd841e084c295820f017a1b64a6d404580da15a42ae93fd008a128280dc06d0ad2157424d82b109313c4e1bb83810d5e0c52107c20f017a084c21494d91796329c2908433196641042838be3181606f461c420f842602f46fe84290a4214fc1074dfda9ce2f1c2168bc4999f30d421a8bba841f083c10980bd288a1ffa638c3db28f6262c0ec89cc8fff43e45e484351949083e10980bd21f2158c1be87ff086a10b45e2820f17911ffe10980bd21f2158c1be8bc7194a10ec64a820f841e1f1e09581d28a4704bc09982b88a0b097485740bd86fa02f403285630887019c0ea420f80da083c6da40bd807e084c03680bd0b6e088421480ab07ce1ffc21483770702)) (q (ReplayFast.packedGroup 6 0x3cda20dc3e70db23b4a1eec06104421b6412ec3e907ce097476384311d95097621584371dad08861f483e71da610ac76f42158876398a109c2130daa044a109c3eb07ce0fb42c4850d0942053431d80c188c21a32030c0c100c2088410a825d04260f746f8854d23150f764b281570a9a2282109c061044203044b282c70a56084c12e839b0b02008400b800f003a135c4ab846724e220b441b87270d1a13dc3cc4221842a03c62238c370bde3b9a060c54304b9018610a85810b3611741108213042a09741ee83e70fd61fb43f8877f0e8e1d3c81684510e8a2054346930d207e4b3c0a680bf00c21a3c31d87ad0f6e504c24e884b09ae21a499d863d018223840788693121e4d5445f88f701e60b0c08e824f0cf503c62ee871b0e260544078841b095d1176109845d0fda1d3c816930d08f64b3a22ec2150b02166a110c2150b3a084c12e87ed08a217a2109c25d0a8611741108215042614144b2445d8be6097426b8221042a0e6c2c085bf0042005c007845d08b615342a185ad0b3a05bc44a88690fda4cec84a90870e9e238431d868f261a477c05f890f26aa11cc45f42218be60854109825d0b0216fc00b82c70442135c295859b0fda1d3c816868d261a4c7c81f92cf029a02fc347863b08ba116c2a6887f109e4cec43b935510e611ce8c2851a8443085412e85810c0e166c3f587ed0e9e40b4346930d207e4b3c27c879908e60882282c50512a9181e12e839b0b0216b2282c39b29a1084e10985048be70854282c3e71d91085612e839b0b02085428285ad8a7215242a6854312da22844b284e70b5917be2d285a120a116b69af81570aaf1d443e984fe8a0b16042ab850521dd155e2c090ef09620f9c3a7930d017e40b4967863b093a17a4110d31f0a9a224210ac25d042a12c42ab85ad044216041e687ed205a4b3c1f3874f261a02fc31d849d0bd3150c4aa45ad896214f42d68954844325944ad85890441155e10a825d09620e6c2c085c50b7e16dc2e483e7058e11443f685490a9a0f344ad852b1142155c9af45d9875e0f1a2d6c5850441155e3ab8839259e412431d8dd326d914ae43680c51229148e26988648a0b0e6c3a7902d27964c3210ac47708ea0852230d06f259d11463a7902d0d1a13f481f44498b1e4142187c68f029a4e2212ec25d12860e6c938882d20524cb447a42b18eae155a12ec581056212c412e8447129e1664843830f0fda16243a7894909fa1a32223c5a70b3e168c6219050861f16041f383ed0b32421c3f6868f0e9e1a340a684fd0a1a252212ec25d056316041f382210b0a253ca1d859884bb09744a782138b4e084a12ec39b096216743f6874f210e1a3c346814d07ce40b4967863b261a02fca09894926be223429d894d07d612842ac87eb205240f4994891c84430fac1f392b5093618ec05f8215a7324b3a109c3e71da5044627e83fa820f16c496a40bd94f6055c4f9405380a600ac0d0825101110276a498d3a80db0e6432585730dd101862ec880a806f00d478c402980da00a46e28377070200dc2288c6e808b0e6c82d92ce806f00a401b866f18f500de12e914d0a861412014c029022207d401b8cc107d21b8436f860f20e2173201bc061013900a601b84b1203600a40228ca9042631ca022c029192a041c65380370962011403c8463203602f403686e108ea2a541278c5f0ff632aa083c0290a5501160228029022214aa022c0370052011465381070cea32a2022c045020e1b849808cc8820f00dc258901b0ed9011602280611982158c1be844d216e074a030c675006d011601b8675179500de0148037013a18ec0838045042a329c0308bca842b04442918bc6808b041c0148215194e00a41108625005232142f4809d0dc21b7c0fa85cd056231cc2f48029192a01b40228d91117611ec5ef42b180da07d436f86e10bd217340078021003a4424014824b047a317a110c0bd00da08849798c72844332141be83810c0e182c6578a8518bd085601b856306fa10840e84107806e041c10a802921f22f1a10ac0610cd1041e0148107195602742e88029017a32c428c8c5f00aa321440b86cf195d041e01b809d0ba253bc223861b017a01b41be8381191a095c08390a5042a0cfc6128c6715020c9ca7541078c2e184c63394f119a10186036856306fa018204ec029013a32a49fe8c72813b1b849808c7b27fa3322030c44929da36ea01bc029194a00dc1f486e10dbe07d42e6860f196d00de8388cb6805300a401b809d00c232cc3708cb70ff631841268c8680c3018404ec66f0052027401b901b0442330463d85e90eda332423a85d9017a01b46c88be70066202c3d8873b020e2f3c2548bf9233a319c1258c8c820f01b42f48d9117ce15a42b1855d0ace46a414582b12166041c05980d2856301b409384611a490886014901b0eda19d4664409d813a0c3c64c42138dc21b742f782a90cc902760148c97006e01b42548c9d17e2468462e824d190500de014803720361b8436e809d28d6326a04ec029006e325c04e8675193102762f480370dc21b7c0fa8c9d0c0a4d2c2e640378052406c05e806d0dc21b7c0fa809d006e17a4110847504262a52110c03700c300a45534037813a01840a68029203601b42ae86dd0ace00dc2f9850d044219d465c84fd14f108866598cc308ea13f454f4037813a) (ReplayFast.packedGroup 6 0x47c2144c13f11920e742e2801d10da0ee488b82c911d250641448397018e16fc2e288fd0cd60ed45f39285222504fe1ce813f12ca15ec228869b0e1225d4295886d11fa0e6c10983eb07ce0ed499691fb107e210c4ad874f205a1e0c0e386e9017e041431d82c50586128413c82270aba0a64491469b873a4492228c243073a17142df801708a246d447e9185124619ac1138e9e8a570ee43b6869b12e911463848450827f0bc43f1886d0a56075c09f47e38eda51e44ba476d87720e741e988fd059a0ed493988e88427005c00782130fc623dc10988a102aa24543f188c90eda20341f483e711321abc4a7880b0ff51f8e0a682130eda22840aa89150fc623844ba480d90d220341098017001e23d447bc0ad1133084c44c48f58426228447a8155122923d6109814d116e1db43f18450901b0534109876d1142055448a87e312ea203446488e190d2017445bc8a103b224f416793d890e71b5c6a6486990da084c450815503ae14aa406c8690426228443986d710162034040894f1133150c3b6480b8486084c450814d1015203636b83e71aa620346a3487390e622646a6480d89fa25942a185311019226610988a1034a3452439c2131142068c0d38ebc90d3084c45083e910d235740d38fa490d3090c10988a1029a0fa436b88691a92202e9e8835906a624f448a880b124521a636b821311420fa41f381a701023ea47cd894f09fa150c4b2480b873a4882251c9231192061404f81ba8427084c2a389651016053400b815d07764aac0c289151c2206ec04f94848427248c109853b02f2151c4b2896d09ce15344a784150a2e1c8c42093288427248c40584a3127a05342df80170376027c9b3823f029a084c0dd854d129e14ec4b6880b07d20f9c0de88692966151c4b2854d129e14ec4b683e909fa10547d48f4b0d960cb47d5486987d20f9c7328e671b0610ac0978e6890cb1aac18ac3a506291feea4a843508763e6a3f1c3e707da1ac42c5850c8427202c29d854d0a8e25b44a789650fc606dc434825d042613f443287fa84270f9c1098ec890d30fa41f386d70da21fec27e8e451d8e144c76847e38a9a253c29d896d07d20f9c3f184151d8d1f8e2a6894f0a8e259427e87e310cb1b543c847e387d20f9c68d87e31db520364a7841512d9202e43684a31016133429547fb87d20f9c7268ecf1db610b42898eed0da23bea3f1c42f1d9d128e0a6800f07ce00743fd886d022614ec2a387090d9e1b544b6896512ea057402e8915037a0e7491083171246445c3f186b909fa128c6d047fb901a25d40a687fb122a202e0ae880a8ff7003c38487fa90970fac1f3865b01be420a406c14d001e0e6c2a3896502ba24541ce87fb11fa1b5418a83b505b60de488983d3059a23a2405c54712c91fee1ce91c924d602c41bc82cd27fd1fe61c7921a8fc73a544ba47d7872a415c91847b9a0b2070a3dbcfd708f636a23d6c4b521ad1e461f48edf04d610b4777478f84160c5a3b6c96502ae228238dc95502ae2242030c06120a11a7602e896a80c30e041be837700521a7418990410052315c1f38ca307da305428680608d3b0f9c651802906ee0e04010800f0d3a13d427e8c15062605ca34ec3e70042003c1f6869d0a1a05b4014837707020c4a35bc2551b951a76014837707021a74189890e8d3b00a462b8021001e0bc41818173182919a61f583ed19ae15aa32ec7e3296d18962e285b707d60f9c24c849b055a197a265c4cb0b3507060ed81570381181e86385948be7139c49a45ef83b222622f4c66b199117567ae84a91bad16b6082810919b911262c386dd0891146e25b85058c92491a27cc6490c96237a239c017001e118605491c9015911761dc917488a301744ba435d81160c943c7835c888f24b41f8893288373cdc3c8835c87f7523485e43dd85964c3a110c1df00b9018627e8303121d0176030805d02bf057c11083e9186a10b41358c38844317bc11080f082bf0f9c61985ef1da50176030842907d2005c00783e707ba09ac02e8ec71d923b2c21a8d0f02be084c055415f87ce01741f48ec700c20f741358ecb02be16743f6874f0d1a10d468784291d9240b481f83fb1d6e06dc72283f91d32098475243fb87ce005c00782130151057e02e83e707d23b1c03083dd04d63b2c21a8d0f1d92057c295821382663a920afc05d07ce0fa4763806104d63b2c21a8d0f05e20b1c4b2821302be37b2109c021001e06e40b6415f82aa04fe2a388a080bb01841ee826b0852005c02e842f085a3b8468a8ebd027e02fc097930d228e1d3c3ab8df30fda20e42ce903f060214aa09fc06100ba10b41ee826b085210bc68a8ebd0dc6008400b800f003a362401984470836451c82580a91be639240ca813f02be1fb42ce852b10da255c163821312c9057e2288d2f02be0fea20dc06107ba09ac02e842d085e345420d8ee087f740b4228903f0bba0fea223c5c50b6e11c423d865d1dd1106e0998eaa80bb018421483e907ba3b541358ed71dbe10ec68883e9002e003c36786d51dba3ae476d805d015604cc753405d8cfe17541f4824300ba3a241338ea680bb0fa4010800f00720bfc79b8763103a45ac34e805d1bdd09ae1f4826b0db23b7a135c41b085216fc2db842f0db2347436886d71dfe3bf43168ec5048609ac1328e931d423acc01c915f0ff2))) (q (q (ReplayFast.packedGroup 6 0x87e1da9112803b0e8497540178a9a005c073806109c5005e00e91c90db2007404f82cf0b7e16dc00b800f04ee09d4111912b02d1007622d870907d6005c010800f003a08f407381330b6e087c25885c50b7e197c2e48d1f1a6618b426b84f88b9322a446688ad0c964cba22dc3eb01ce04ac95580e70d3616dc2df85c92622189499286c508b61b6a312c5b70b92151c35943eb81621c242a680e70962018409f83eb11b6254c2b991f900d90fae2db85bf0c5a039c1f483e7013a04a40db916681cf039c2a683ea81cf039c47b80e707d61bd439083e90042005c1f3812d0246118c9c0916708ba15640c986d923ce1892390c061027e4d2c2608f888ccb076c996887a892f13049a58ee287d7039c2e285b707d60f9c24b84992622197a24bc66511b6039c37a8061027e4d2c24b858d12a613043258ffc8ccb16fc2db87b710c61994390862c8ccb1994436486391ee039a3dbc0e711ee039c37a85c50b6e0fac1f3812d02421be424c922f0cbd1c8636c91c88deb0fac1f3849b11ea1272332c061097604fa2c1c7210dd1039e030813f0cca255433285bf0b6e1bd4316858325d21bd407382631f0d039e2c192e90dea039c1368f8681cf1edc1f3858325d23f441f48fe30cca09bc6b282cf085e039a3dbc58325d21bd41348f868deb17142db86610b0619941f483e71fc63f447fa842d01ce3e1c1f48fe307ce3f4421685b70042005c007801d059e08f410f8f5b1169039e4a188db001e0074073912d10c5160e3328017001e007446f86f510da160c3db82cf20960ee488a45838c7613e400785b7043e160a46fc8df245e13e246fc63b0cca16fc2db84f90c5a09a42c1c7090b063cca37ac8db0c9a250a332c5b707d2003c1f388bb0dea118c3328f33043e099c3dbd34b1f1119962e285b70cc222ec2c1870907ce0fa437a85c50b6e198445d84f911be3f8c7e88ff50daa3ebc3328ffe8b07003c1f3801d200203ac3db85831b51237e2e285b70cc2237a4b2c64d265d1bd636c85c50b6e198445d86f511bf13e480046f58b8a16dc33086d70de922ee03084c1027d1a161da80f323b9199617f86848b070a4c46f40618e1a005c00e806123922592239c19327ed0186030854b0a9211cc2c285870b0617142df85b70042005c007801d07720f541cf8665043e08f431684f91a3e22ea030c44900c1083e1078ca5178e10e464a406180c225b62c785a880c314fc2db85c90b3e018434d86b292d70084007854b0a7e05ba4b2c0ff264d19a62bc84e702b2490a030c0610cd122fe79f82491ed922ee007801d01d616dc10f83e907ce22ec45f88cd1152494c0688dab1b3e364c6e58da292b7057c2a48862888f111c4944955896a12ec4a1491b875e0ecc48d491d8766432a0e0c575125a24cc44380c903811146228895f11da076c48e494d9ab225346b0494f8e9e527a4a6c42d1ae123d62e285b711ea198227cc4f911da19344af494987d60f9ca58493d90be075c443493583be078442f49239bfa536248ec29d265524561cb92be921719348e148fd8e1246d247bc5c50b6e0fac1f394190936127447ac58d0cbd148e264852291d30e3c24148e184ba0fa41f38ec91daa10b4770445b88b618b2469c8d312691e461f387911da5234e20a8928916f13244e8486d87d20f9c4368d63085a228621a8d5490db0fa41f38fc7042a3f82425c021001e0f9c1f6858b0d5222da295c4150955084e0ed82128947242c99588d288a315cc2b8895e8427165c8459204827f084c09f893c842714ac4508451122a128c109853b0a8e25b44b2857b09ce14043e79029265248ec49186b5099b0eec0c28f26894714ac251897511ea003c010801d002e0ef4266886d11c2212c4ab857f0a7625b42a3896508ce519ca1248e1894625d4228891511ea0e3434788e112b616342a6948f129e18ec25e924691c323a429d896d042617142db84710afe034433081c7291e1d342ac9029207a4ca449144a391ea153447a88e10d1e253c25188e9071e160425e88c98c9640ba251c94f08a224542e285bf07d20f9c1d184a310da23dc165866d119212f43108feb1fb23fdc21781331add23de4a78451122a084c1f4801707ce02740dc809f1c9e382c173936691eb228429548e18a562384450c1d9114123861f4853b12da15344a784150db24d2c7f944a3877a13342954451877a14ac266886d03b22284178845111c20d541a484a291c3084c9a58e1a916f1f9c0b6850c91331feca488d4c90d31a5c6fc480d8d2e3a42405c6b51e4d120625b84808fc71b5437d476d87e23b22295c13f276224f2228c021001e14aa144c1d928dd04fe14489750e1211441448975074223f409f89150726044c43682cf059a2324474827b23da46d4491445181620a243848974851304fc14484510b6e003c47486e304261714010865f0c963834295c1750a8e05b2228c39f222e0a262c088fd027e24541c9821307d60f9c14482cd10da47ec4ad932d107e1d3c81681c70dd248c405f863b29622592144c6e3027e17142df85b7002e003c1f388e904460a2405f80c701a221b44ad82cf1192461432f864b093a04cc699428991fa09ec2c0813f122a0e4c109935b038d04fe09f88c90512472447e813f11920a2416785bf002e44ac0b4870912ea017445b809f244609bc47481fd04f6) (ReplayFast.packedGroup 6 0x14c03b8073196230a40d080ab19b214b41938513150e2dbc11b94db086a44242f38cc6815701dc6588bd50052315c3689305198d014e0298cd90156096e12d8cb0815731b4301805319b2324c0148c5701262f54128802b0dbe1b2c66b8f370eba19c472a8c290a4e1b143068cd280a731b40278c930052315c0498bd504a200ac370808b0ed642ac79b8cd700a601d4658834708ea334c96e827280a7324c0148c5701262f54128802b18da013c045876b21563cdc66b876f0e6a30a40298347015632c21a3c7bb29b502ae2b1837d00e20752049c093190102560148c5705fe1b2c66b4093812602ac1368cc7090e31b422483e90266324c0148c5706fa0e048a38c1521be1d743388095185206dc825800b0082328c2168cb1068e14941a08192812702ac1368cc7090e31b41c18449192600a462b83770702004c003809300d6019c6588c29085a1fa4651876b0f7642ac18990df182a110e28381728157158c1be844307d204cc97784830155121e1f48133282a121c241cbeb007a30540de8c4287070fa40998c930052315c1c1856906ee15741c082430906231c1228c15062231b417e941500d2467c5f58db7199a0aec2508f09194511261f48133192600a462b84970486231c1228c6d282a01a48cf8db70891125e1f48133192600a462b83770702125c6368261090e00f460a83111e61125e1f481331926089424b8cc704da133a24bcc930052315c2eb85fd0c46201c40290ab0ce2437c04a8c151852112e01e8067036602a21f4cc930052315c22583e9118e331c2eb849719b217e43118807100a42ac33890df182a13e4636908d229e32c47288c2889f301a41309168892f13e424b8c6c89f300a462b85d70bfa188c4038805215619c486f8095182a30a40a1806722e606cc3b48cb087d3112c649802918ae09b41f48c6d048a31b464984cf88ea12663688cd888eb0df41c086b50682439a1f4d415233e0fa2225ccbd192600a462b856906fa15741c0849718da0914267826d09f2328c2158cb108960d1c7888c29068633646668499064e11d454144f9997a125c267826d192600a462b8c6d048a324c0148c5706ee0df41c0845522a21ebc36883111c8230a41a18cd9064e29ca267ccc7086210dc6588ca3068e454436d44979ca6334a241c2430052315c6498251048a2f54636806922d111266518ccd0052315c1c1856906ee15745f582bb09420a4c75443e9999a32f40148c57070615a41bb855d093e2fac15d847905262b5a135c4c30b3507061bf83750621066600780d726a5065e0cb8e431a1a06646f54197a1c633a40cb8cfc82bf35246a684311a9502f60aa80bc827f0e24915405da8be4c1a00bc4c321a9003e00b805d027e15d42cc800f0fee1ca41d793ba802f003c02e81e1027d003e007854d002e003c494854b027e151c49984cf21a61fac814826a81e315bc5df405d8a96003e007813f00ba0704078815f002e077449e41c1898a0176007813f02be005c42f884f03b2256a010c3af0ae623a2007c01702be24d402e8021001e0fa40b78449110e24cc4a0885f02ae4a8c6fd88d90daa417429181c088a3134c2ce4449871a15d400b815f126a0ebc24143e9802e057c49a85bf07d1111e1c683ed8aea120a1f4c593002e057c49a805d1282217c42585430d521b6449488e12546139482e88d887cf0e241ab83c684bb133c1f5415f82be04fc224801707ce0fb42ba845104ba1e442cc86d50fd61fb4814874f07d2403c0a6850d0b161c3a1f4c01704d74cb4479425d82be04fc2288449002e0fa4010800f07ce05bc12e88871266055c6f68def085a09ac6f9425d82be112409f84510f221b6412e820f8b2e16720afc44907d214d429f844712d6083c2d285850b4613e438d815f092e12cc7f444f982be0fa40ec8497112212cc7144497882a17ba107c96b088e11242c7853507d2057c82885ef06fa44bc20a8c07041e06f45ef420f824a048410744478892005c443853f002e24cc2c7853508520fa44b58157092e111c2c2905111a6301a24bc429002e0fa41f388d31c41112627c8497027e1524224805d12a5125e27c80170b8a24a424b80170962135c49685712646119c86587eb0f32150c48d8933255e17ca2e2c4f90b7f15d42dbc3af2191165ea1387ea89f313e4228813e89f3005c2a4892903b22232107c3e907ce083a228c01703c2076c4434213a4962112030c2cd222d005e03083b9002e0b3483240619176084c030813f0aea215c1f5c60726590a7638493068427018409f81df2622018409f84d30aea084c110c3b52195084e110890081cf05340e140178426039c3f59029002e0184332813e81cf018409f857501ce12c42ca421381ce12c4030813f042651e42ba85c50b6e197c02e88ed053a4caca4f895f017e2522109c061027e15d407384b108a20fac27c869d0b1a1c2410991d5121d0fae030813f0aea039c25880170b2e1fb43a783eb0b7e163438491d510fd13e6030813f0aea039c25885970fda1d3c3f5902926be0d8c38144a3872e4d7a228c061027e17142db86610aea005c07384b10b2e1fb43a784a30b92165c3f6902d07d613e49678450894716fc25145c98e124c4a2dfd205286a225222dcd07048e09547af43eb90ee5324452423d9cb222fc1228e9c8447363474782931de1)) (q (ReplayFast.packedGroup 6 0x9f48448031100501de034805700a601dc0438029185a30ac6188bed0bae016c40b8260810f015c034833f0c3600a4043827300ee014c6168c3108ea09863678c40822f15cc2c1408780ae01a419f861b00a600a41bb838100ca045c1389169010d045e032807901de01dc02b8069067e00a41bb86dd0702049c8a38311022e30b46158c3117fa17f486f82fd21562d445a088070b021fd4a3f411780520e041bb83110dba30ac6188bfd05fa2d4453b89b30592045c55e407780d2015c30d80290ac60df40e981d11b7201dc1398271036e08fc0939188812b410c51f81d7138901de02b8069067e014c2b1837d03a201dc54d8095036a076c4fc409586ee00a41c08087862229dc36a806280ef152c4fc81d90e1a2a32034c0690a3231ea034c37d070201dc0348261089231640db90cc80ef021c03b805300ae426c36a94e5067a01cc2218243107a0252221c029092e32146258cad195e301c22192d2892f02ac0149137100e42ac24b8bbd1786437c5dc44978a324564646408780a600a41bb838109f2021c10dc6d50625021e24b805300ae01dc24c86d5213602ac01485690ac615742b38597010e311c62491a3104e2ef2043c5970b8a086c04385c90a3232322e4c0ab05fe209c5e845c5945617146428bc30d6e320a2e2c25303522f1c6e58bc48b2f186c0148e8b186a30ac61982831b9512661be83810096141c20785b1092e42ec009814302d21b3c1a144978ac60df4820407780a6015c84d861b00520ddc2b1837d0dba0e042b38077092e1ffc49186d50b4e0c4c3878ccf0d9e0ef4241804b0932141c0da840f068616c4a028168890700a42cb8435190a312c2418c07035237222cbc029177a2f0c5dc858b84a614b60d28dc8892f0df41c0806904c211240db87af1e26024a03bc05300ae426c30d84970b4e01da24bc37706fa0f4c24b4523986a10c461b450989ce133e2bc92428933141c85d854f028614b224bc0530dba1c3a243c0410815120e0148c8504a6312a224d187068608e202fc05f1921110e85890de867f00a4221833f188d110e0148253049a31121f4c34928110e0e01e81b3047d0d1e65c8c8718420fe4604433f84a6092462d428398620bfc61f421b995a0bfc642408d811a192c3248abe811b2d543268ac2810f320c17f8c9e80af014c36c805680c700a40318c4718a60c045ff4063a1ee0bfc1818c0280bf00a462a82fd1825015e63b800f0052313464480530dc21b7c1be838100be2f2c128802b00ae09cc631805500c602340438cc506820c9404588b10ed642ac79b8cc30fe61b745458029189a00ac2e785eb21ca192c65f408798c600a4626802b191209448b98c2303420c8c3638f191985018e644805300be015c6318029189a2f2c128827308ea185202bc56306fa074402b85251061015e03981f7005231345e5802b191209446538057011a018c0ca80890e5e42ac79b86d51985018e644808d1796021c031408d805231345e5802b04a21b7404685a70daa30e43878cc303520ef417f8dc71e6d021e01483770702086c043850b0626096e0258442810f00a46268c8906ee0e041888086843700a46268c8906ee4ef40a18087a5be302a031c00f1796329c02b8029189a09442b1837d1932248c8a58c0b0286018c5f18043004602dc0e94063805231341288c5900c632cc0958c390352043c4c14063850643f4043405f8ac60df410d805f00c643340e9406380523134644856306fa318c122823f001600f40208c0b19323c043ae867104b64f9c2938cc50116018c7288ca684b732240148c4d18c609141be8381063a0d048af9173194d08fe03380a903ab049c0e9405f843600a46268c8900a60ddc1c08c2303aa0bc418983110a1600f464c825b0bc200e4631824500be081c3ae867101161b1c66241d5843600a46268c890ac60df411f82ff05fa330c605803d067e02a409381d4867f00f4009850884b70984782423f843608fc7298cc0847f308c644837d07020cfc6318323144e067c61c421b836e5392055c0290bae174c62940958052314412a8bce812732ec10d408d8ffe32cc5e58433194d01de63b8c75086231ca03acbf508622fca037cc6318be10c463040539926024c5ea806f00ea331c029825b0052315c2eb8251005610d489b8807215601da029c02918ae01d466385d700de014c649809317aa094466c85f9011a426c6588435260a44dc0ca81a1034e20146148c1521d2050c8c892d8811b01d466c86db198e324c0148c5701262f541288c6d04e6023423a876b087642ac65190df0a16305203ac499001e01bc0298c930052315c0498bd504a200ac37083810ace1b5c66b8f370eba19c40468c6d03ee182c314823e80df01bc03a8cb11062185c1be838129424b9203ac00f00de07dc37086df00ea331c30585cd0156098c6404077812a081a03ac02918ae024c5ea8c93260a06a4621406f863a324c0148c5701262f54128802b06fa0e046368341067e45cc1a34053992600a462b809317aa0944015837d0702014c18e807700de31b419f8075068f32c48af876b21563cdc66b86c9012a5084663406f8ac60df403793788157324c0148c5701262f541288377070217942f3948319ae536c17f8a7680ef0df41c0834100e60d0a029cc930052315c0498bd504a21b8436f85630ace) (ReplayFast.packedGroup 6 0xf0e2e3801b02c611ba072c2c90565018e006801b01c64c1c072405f86960d5448c404583f207d42f9805f00c621f4293890703b20eac1e190630dba311c48b8581008a376c31d80bf05260aec46843c380c617cc293890707560e3443e81d900be007c006816d03ee23bc6f58e9702ae243430181c91b7a0afc1e1931b0f41180e721853102f62442293c5f300c6017c00f800d02da07e40fd860310fa300c0ab890d1862076c29f8912865f1c44870406380c6017c00f800d0be605b40aa85c70b8219ac70d432387260764a2d406380be007c00685f302da07d4031888307560c8c83186dd1806311c45183030b021fe2191c06311060eac1c982dd00be007c00685f302da0c8c43c852702f2072441787a10f161e5419785c70b820afc3358dd88a4f21e41c985270c0a1ad498e87a1105d18160fa86051c3a4c74791815d105a0c0c449903f1f8a1aa445146058d720cb444b8de302ba14c4449452783ee07d47018f0306061b547a9432390f2018c441805f003e00342f9816d002a0c8c0c98e1f02ba224c297889d03c23b12191c05f003e00342f9816d0646228c02f801f001a17cc0b691d11126057470f40638772018a191c1f703ea387c7aa8f251cda0c0c196944b207d018e00f800d0be605b42dc85cb20c6018c10185430069017e00f800d0be605b400a81f50646064c30a83b920c6149c30b82fd00c61814192805f0d8e315a30bc87d02ae14c44864527803e00340b681f718020c942938c128c2b18541a683491105185643e8351120d0c8e00f800d0be605b40fb81f903f6185419183850c2e21f41a883b9120d185e1a683490772220a191cc0106462fea30ac5f303f207ec0fa86150646185c1a6834905fa220c60c86028c2f17cc30a8325064617042e5887d06a2055c483890d0772418c29886c5184d18560fb81f903f6181443e83510336241c60d86028c0b07dc0fc81fb03ea0d341a482fd11063114301c3b9070917ce006801f03f607d418983110d5e05ba2f7c1fb03ea499c48145e581c6361a2e6c74f0f4648fa2e4c64b1145171675682931d09165e451891706ae24fa2c1c1ff1019159e06388748a5b12dc8ff409b813608341374523818a275a28cc271047a229a286c3b907421c2c1ea44f98af21dd20b1c58f02c5129625f8499882a12ba24bc4e72459124e03e807b0925120e2528775107e1bf223ad3e70016412a224d07b0dd5110e1c792150791106e20a851687f30e343dc83ca87ef0ebc1ecc1d907121604a2d43838b1e44bc00781d0855f0ebc98b42a385460abc1c2408380a204240d4808287030c9c1918f4486bb39841928e5a868f1814a28402d805a10e402a92c8867f0554484433d874e4b8c1ec90910ca6014a141c15506ae4d740df427d80e2428208ac1151ad1098624e91351e6508fe2b7859884070e0436e837700520c4435941638b0a13642d4400f801e40c2088c00f23b502ae00793688127003c9fa4089801e4662043c00f25ad01de007933280eb003c95d406f801e058a035c00f244d01a600790a280af003c8864053801e1732011c00f004500e62fe80550bae0944015803922f6014c044834d1532466a029c5d7213100e62fe85d704a2463201bc065039d00d6029805700ee1b3c36a8075006a01bc360403580ea01dc02b8069010e014c01b85a7006a00e40378dfc80730cfc2b1837d00d61dc435a838106fa0d04014837706260cfc031803903c229f2035c02907020ddc189855d0ace323c641842d190a01ac8b4850d00c645946014035815600dc2d3833f0c3600a41be86dd070209cc13881330d9e1394387834108e20ef404982030072311c6478c03190600d497f90850221080e30d802904e609c41be85630706074201cc02907020ddc189833f0aba159c286806304062ffc6008c11180a00e4192841a840700a40d28dc9188a312462983251675024e0148c9118aa1b0403591470a5a304a03ac05700d2186c014856306fa01d4020809304e2080c0e8409380ea1ebca72407580520e041bb831300a6015c0348077010e00dc2d3833f0c3609cca72807500c629f40f0840d090501d628381b507ed00de01b806f881a539201bc33f0c3600a42b1837d070201bc3ff8093008245443678341047e080c03a819503720d1c2188c85195e301c6568c4b183e00da03ac6cf0ffe186c0499151008215a42ae86dd04c201d4054812d059e1c3c29f825ba43a127c205407580520e041bb87ff0c36024c8a8831300260194048807504b60d1c0318431021a32146578325135d0986014838106ee0c4c3ff861b01260104056801302da0d1c031843114e6307c657423f8ffe186c04980290ac60df413887af03a1080e0db823e810f014c367808700ee015c034833f0c36014c014837706fa0e041a0820304e20984616827d00ca45a41888bfd185630c49668c4084fb2f0421e8c7484c3014c2d3806900ae01dc043820306fa0ddc36e8c1c8407080c2d394bc840730b436a8c31187e148c61b8071087a2eec0938e51228e305c1fc8bfc810f015c03480530daa1b3c19f8029010e0ef46168c2b18622fb4620828300b60d72043c6d5015600a41c0837706260df43678341067e1b746168c2b18622fb46208c3f03e217f4141805b064a19fc0458b37120a2cfc3b5923f21561ed43d18f370406))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf41b881f903ea03bc0938123057618ec1dd81cb003e22cc2a0d321251a231445c865b067d007e00f88f1123214de99682270e39007e00f833f0e1d007e35981d903c218ec2e3801b0cb61bbc237856b251a003400a801f0b96006c4ab888f0a8214dc27946b383ee07d432e4695867e25c21f6c3ed120d16be34a86930b5d0fb619f86a112260fb441487eb20520eec0fb81fb24761ad41a043ed871a240c1d583ec8ce7530ca1a46158c2a1e8a19fc535067d1736a169048820707e40fd81028b930e8c2f2451980364bb219fc3bd067e14642a585f30746172445188eb0d920d4449287210d6a0ebc9f187008b930ebc1de833f0a9617cc1d1837103ea17343b486b30b921adc96786b523891736339868f062e05342e6868c8ce71604a3f45e583f607d4187c313061e0c4228cc54b0ce60ef419f85f3074607d428c88eb03ea0ef419f85190be60e8c006801b0ed617942f983a3001a006c38d80eb1b0d1dae06380d110de1c6c4ae4519875e0e342c085188ce70ef419f85f30746171c2e0800d003607640ee86b3109a1c6c339888f01d603446ce45198a3247f41fc47698b1e0742390c1f70d6e0d1238dc00d003e07d40b1853f0daa522237ac0df07460aea366c57304d51b2e0fb81fb26291ace0ec88748b93172432586c88d430784489469d8db2515a332c0ad03c222720b6c57302d90f9e1f3836920ed160e16e90768a334e9c1e344b9871a46049b9445982f2145a1c0c27b27510d7606381be82db1e9c3e6826a808b171c2e0866b003e00340b681f903f607d41c283bb008a1164481432d89720cb41ae8e5c865b0cb41c08f3e89733dcc1c08e6088e707dc0fa8f1729823dd222ccf151c1e0bf47b74377877211641bb83d288bf1bd4475864911b911660fc81fb08b20e841c244598cca0f4c1c3839d08b223ac468845f016217042dc81f703f607d438686cd11ca0d0446a83b30972160c0ef847310a512e630a93e088bf07dc0fa851888b319941e9839d09721acc05881f503ee08f4121863b0b8216e4006801f03f6006c316870d0d9a116422f83410d421a7424e80e3014205b42e4864b122e1b2c4b8469d83ea1a7404646f58c9619344ae46b389720e1c1ce80b10c961aca365c15503b637a2359c9171196515c0fb81fb0d9a0d0435082dd043e23fa350c64b1249199605884b903ee07d433286d904791a760ff834b1e1d19967a688cb0c96229a2c1c8e503b621d22b3c1f51e2d12e60fb81f508c2515c11e88cb259e20b4814932d115511ce04f92e688c31b64058436f92e2192c472417383f207ec1cf838482b30ee41d09062815b076c0ec893880c7152c19f85b90b96018c29f86b3015a003400f81730e1a056443e88a311261a5c2bc846110e23d348e482c9109a21e443a827b0b92159c1b7446191461a5c0fb81f50972057470082471c0d02b6006801508c2152405644618e1a003400a91c90a9202a20acc00d0a960cfc38680150a9211842a581590a7e003400f81730a6a11cc36886b721c6065c0cf8527834a338a239d47d002a152c19f801f0a6a11cc031833f0a7e14d438681f703ea46d468f839f119622f445788c121ea229a0acc33f0d42152438691c90a4e152c03185b90b9607d429f86b302b221f445188751126160c4384159803e00340b685b90b961acc0ac86650b72003400a8429010202b4207869c82b316e42e586b3119622f40ac88ae8d43149c2a580630b72003400a801f0b9605b429f85490d6602a4332840f0d3a1a8403e86cb10dd1a86006801b01c6007c0b6887d109a159ca2188928a4f0cfc1cf801f0a960cfc38691b5002a14d423942b3a90e4bec159433f8a96018c350833f0a7e220c49f89070b72003400f85cb0d6605cc0ac892e867f165c350854b00c616e4006801f0b9605b429f86b3067e149c48685cd26e5149e0aa8df90d2e149a365c85902b2219a35bc1f7002a007c0fd88010325165e350801f0a9600340b680630b2e245c45181551bd51a86350854b001a007c0b686b70b8e17040fa81550cd638fc6ff86d51c360bfc71e46c983b224fa360c1d910b91ade0ec89068d43152c03185c70b82003400f816d0cd614fc451887d0b72172c359889302ba1a5c71e469d83ea343c672913f1a3613f44864665801a007c0b985b90b961acc4448951121225140acc15910d118a62a4840e8c4b075c0ee8882867f152c19f889287873a4c76282fd0785185e0ee901c8c2b1d3c8168d2f208e3a1a302c5c10b7207dc0fa823d1e1e3cfc3168247014234e2301c09f1e99149e1fb8966884b0b7494443e7a46240941f343c385fe4e2219fc06310fa0b1c45140638a7e14d403187070b96007c27985870dba171c00d896d0b3e48da031c53f0b7200342a4840f003e152c0b98707002a07d405480630786222419f886103ae37b46bd8ce51bca0324063807b25f10f0e383854b003e14fc0318549001a005405483c30b8214d421285b9081e05cc0fa852710fa21340ae86030c0a10bc6f6810f1af918166f7810f1afd149e0fa852702b2180c3028def03523852302c42f1bda06a4709460399da33ac673842d19e21b5c67482ff19ed149e42c807d03ae1a821e1c53f0b96007c29a84f3001a152c2a487070b0e1b7400a8893121a25142c7850d0ad624bc1ab83c30152219c03e81e31a19) (ReplayFast.packedGroup 6 0x1c840718971001a4a8c475400d8e42041400688cb073e0ee423c400d8e42029c08280e312e20b240ef801b07a20032071c70d0d36018a00dc5c70b8219ac0168102801b003400d88eb01c6031c6c741058e42041424a83c307da1c3c2e4806287db041405386ef0a9618921e1c495020a029c39083c3067e00562e385c10cda23c400a801b01fe48d2075c5c70b8203aa1e1c6ef03ea310c2e085b90b9607ec016811107860fb224ac2d7020b029c390849507a20e7c2dc85c70cbe003400d80e3002a03fc89881130ae6134c082864b119e14660ef8220820b37746d881051de512561dc90630ac61462122c49518ca091464543478c96402a053c72110de07d4053885d071e0d1c11185e510b20ebc30a83c8868f1c84053834710de214c32585b90b8e197c42e8223067e1c3c77943478e4221bc053885d071e07d41d188550446216430a90b8814f029c1e883cf068e214423cc5c70b8207dc335906308f232341228c66868f1c8443785c70b8216e4164865f10a6192c2f49062814f1a6c390886f014e2144164885510a6018c435806d04931a0441640a790b207dc0fa80a71eaa3c941248fb9068e3f0a053c24303ee003400a81f51a560d2c05386cb10b51e2e2b98442887f163437d407f8c4201fc21f477180ae37548c247618db23b9a3aec66f1ded11d60db84748e93012c86c4735a5e2034a360c6bf05de0d0a280c57b02ba140234fc00b000e064a2ffc5ff0e92373a341cdc5093919961da92728cc3075c36042038dbe080a151c0290545085621b82148c0b0d34a5745e3874a18122f0c1d926e5176e2f094b4892b00a46274479805231421b4c39120f50cae149879c845707c411543299b72414a15fc36928790a561c8829485673c1c7a0429186ca4a72146c3b5278d08be1da90348433178c10c422390ba0cfc0f0886a843707e40fd80450281081645981ed83c223120a0c6dd28d902d61cf80b481d719b477c402da8ba3be41dc802d06e21c3c03181f503f6086a05ac5c70b7207e40fa82b2805b171c2e0866b0cca07d4747802d048a3b02016c721008a3be400f802d1a3204b46c681331dc602d40938dbf016607d474780310cca016c1958771070a1b8c1d4837103da07ec15f80eb0dda3bd40e58291092a0f243ca87a3040a1a0c17d874f0ec61d9440e869f0af6070c0a681410632212438c41cb806208ba075c1f50446229c13681ca816b171c2dc8328805b3be40fa8e8f0e42011400f8665070a0dc4006801b005a125439080450cca07d47478ef9003e02d415f8771075203aa05ac1f51d1e00ac0228665048e3be41958721003e0e142e385b91b7e04ac0918ee31b1a0a3405a832988e211e43308ef0851b01143b8877f02b20ea416288f101d703ac1c68794816b0a3405a822f8ec24392075c1f51d1e00ac0228665048e3be419587710efe1c8400f83a906e20db41b283c90f4a20540758dbf058a048c4678d8d0526081433b875d0ce208ba075c1f51d1e3be43908385001a006c194802d9b1a03ac0988ee30656163401687a6865303bc03c8ef903ea3a3c1958721017e04dc25883288657176c2ef832b1de10afe14682bf119d0ca60fa8e8f0056091c77c8205065219ea102c205040e3bc417d832b8dda3bd2194c5fd00b61d743b286710e6a45ec84f832b065210a421a8ef71c9645cc76c44959df207d4747815906e21e2c3c8402d88e204b424a8d191d9a091c01647918e42011477c801f02b2235c0fa83710f6e3bc23b8c7211df2007c0fa815907520dc43d087710792235c3c8863b0f6f1934111892b026216343d3d2c303951e460fa8e8f1df23bc43c5c6ed1dea3b040fd81f505fe0c4c483477182b20e341cb88d68ccb171c2e081f70cd63a7a302c1fb03ea499a022c1590e42011430286650c5a22ca332c0450c0a0784332876a8edf180c02f466582b21c84316c6030bde017a302c5c70b8219ac75745678bc200b2050c8b303b221c2022c159008a17bc050805f1d6902862e082430b72159c316872103ee07d40508d448acf07dc2b38f4704923e3a02fc665015a220a022c37102b21c8436e81f703f607d411e86d306260eec02f824306e21814022417382e60dda3b6c2271ec51dae2f788c48ed3131c3b64721870a056442e876903c21c823b4c38502b24ec442e47218bde21aa380c6ab20b90e160ac85ef0dde1b742e385c103f207ec3368721074e0e141dd87008e43040416b8eae8e0305642f786ef0e0215d42698721108a1f342cd47218aea134c39083af123a2462390c575265a34f447847018bde056437793b112711bbe888810103d23f3a364c575253d12461c9849080bf017c483834f12051ade27991be8d67140c28f4283871a0a0a2f7d24900c5056636e81588a83134c865401f8b8e170433583cf06e207e40fa82cb003e0aec09680df0a820dc40fb81f50e1e434436c8d1f1166231445c949703c21324277454183ee07d41dd854111e222cc48c82271e1634d41288f508a831c1c19f41cb9de23b8c33a8eea803f0ab431d801f0596171c2e0866b079e0ea40e584b120f1072e1dd863b075207dc09b81cb11e222cc48c822720f2175425e8f57089a249a0e5c63b0752072c1dd838d07520dc4a129321107e211c8168729259e0f149158695069e17ba0e5c63b0a81007e16583cf0752)) (q (ReplayFast.packedGroup 6 0xe7c03042ef85de4b820fac1f507860c544b143c383ea11ac4b98581078607d425c889f08e624ec235897303b248fa235c1f508f22564239893b0972227c0ec83af08d61aa482e93ad11cd11ae3d0902903ea11aa1e1c3c30f410c560fa8473127612e418a889e897307d447d81f508f2256425c857b12c616044b9847312761aa482e88e7071a0ebc996821f04f6210c42382db20721e0c39482c101d6089418f9315124112e60fa847312760ebc1f283e30f2e2114381447983ea11cc49d83e307ca15fc3cb8845284911ce0fa847312c611e40fa83e507c616043cb884508d511e6a3c897288e707d41f283e3262225cc27c883f08d74cb447d445f868e074a22dc6570df50fb6894849e87c309ec81c43df87c20f8c26084aa868f03f41a343cfa5560a1c1a3c0fb00290cd63848112850f03f495342718e1e044a111c227066907d6111828707c20f8c2bd81f50f9212aa111c2230e1a12c4138856d12d909c6111870d097a14d42a4894b0a96088c14383cf068e09c41db91b50d6a05e4a1c43cf87be0f941f187df068e1f4c35c84ff02ae2202111c223079e152c44243cf850e15ec0ab83df07ca13fc3e783c387ca0f8c3cc434787ca0f841a34287878614d429f896127ee14340bc828704e10f0e111853f12610e16166912a86df11ac00f427187ca0f8413842238a96152429f836f097a088a1b7c36f128d0e0e01a856a86ef1c1c983422387c20f8c111436f862a222a1a3c1f522b90cfe9d48776867b474c994432f83b212e218ac3df07ca15ec0ab85570bc10be617386c2852712dc8ee42878b0215ec4b4427183ea1f5428b426f8fa213fa122c7070b1e161c2d4423d898a4772111d1e32849086e32492ce84330e748814207875e09ec1c5832e840b08147ee842f1fdd081621d84351f9907ee173831483f3040c2a98684816b02d4845849083ef15f426541f587c60f943ba41ed873642520eac071105507162c7806b03a10666313820b203e08648ec82870d4a007a0b9c1590de610220acc48b1e0d03ae1c583c481c7061495581bb01f603f402940b58ae2132a053c523169d028638184c520d5024e049815502ba292a049ca2b02ae2d32044d3c1040d01de2f58633003d0036006833c80eb00341c1406f801a0662007c00d001d01ae006809280d300340444063801a01da02fc00d00e9014e006806e808b00340354023801a01a200fc00d00a50056011800d801a07dc00a81f5047a1b6400f402d8ab2074200fc015001a11ca00ac01f002a003434e80ea802b007c0068045002a0e1410d83770c5a217200ac01f008a00b400a800d223e0dda00ac00d03ee07d43308fcf10ba220c49c858f04e209bc031805f0da6005202fd48d1a420c5a016c00d005a02d41bb402d801a011400f860300be018c38d802d074611e422d4045803e00341de804501420cfc3b740a1808a0ef400f800d0c59011605083bd008902861de8385078501163908222803f0284459800d11560eb41c6801f008a232c10d88a704f64eb43d087a30f2a1d3c05385750ed5029e0fa801f001a086c7428eb5114e07ec0e281c30b8a053417c86f10dda0c644574045814222cc00f800d03ea1b8c2c0833f008a231445393ad1d0a1e2c3d18293129d028600683b902e6007c6174045871e007c00681f507924d1c3d1401f814e22cc00f800d01c6229c1c581590dba22ac13d804520c602841d291f3255222bc45891e91181056605388b3067e007a071c0a71166007c006821b067d029e071801f840a029c462801f03be214200fc00d077205cc00f837701be049445c84b518e9029e00681ed11660ee40b9856303a5007e00681f903ea208c1bb400d8b8e170433680a703aa0fb405385c70b82003400f866d059a0b3c2dc88a702b2197c1a388ca83ab029c2e385c1001a007c33682cd0b72056432f900b003e0ee40068133048a007c166815908be04b42dc85c70cbe127c2b081d4848b003400f81270df1029e2e385c1001a007c33682cd059e16e41e883cf02b2029c32f85cb0b9204cc09690630b72171c32f81f70ad20dbc12245cb9196229c3258cc920c517260fb81f50abb1b6468f436f893e117a056c64b098215cc817401f803e02b42ae805f276102b600f800d1106172441f8845205a1f341b78939098202b42ba859a86df17bc031893f03f207d41cd92cf209249c431d88d70dea24aa00fc36f0a96007c49c45c9a65a23c200fc36f28ba00340fb81f903f6164c26086cb11e224649968843102a19ec30d85c911660b4c1138f63003e1c3a1b7c5e3071a172c1c6855d075e51740069425108e0dbc39482cb0d964e6c1e245e38aba0ebc2f29425071a211c80e8729078a1b2c48f85e306921a822f2c38d0b97078480e436f8b8e16e432f870f06de402a2e4c09f28f9165e1d182988abb17bc19f401f803e05022a0c34f0789125613d938c88f3235c068892a88b723c446b893f125609ec1cc864f2276493a1f6c1f703ea3d8c79e82471aed04461cc924f0c9e47ba082c45b1a0e3c341278f3882070ed42a040a78aba418a016c5f300c5006e2b991f9246100360828721001a029c2e385c10b72172c0fd81030cd6006c61e8ef9005a04442cb870e8037006c49f43c3867e1bba081c1050e42003449f80a728c624fc80e801b83d21a52006c105014e) (ReplayFast.packedGroup 6 0xacc350404f89a614e42c983250e1e1aac38086e3009d17e6a6388448bbb1c0438745d38d56174c432404f864a0bc4340850f0b2613941598ee51d92177436786d90eba3aec770867f0bf2013c34c4327864e149634085390a490c9e19285930e1e1c0419345d3a8364362292c59309825182193c2f10d02143c2c985310a72174c27288b705661b3c36a86d90b3a3b94764875d1d763b843f6867f0bf21d3c34e804f9032207c40d90e90c0242b4403804f0d763b5419385251c8d1a768b5900e856710242f882b28a67130ca3043258a721a0419285750d3a27144d884bb0b361fb43a79435240a272429989808d3b130419285750d02166c3f6874f201e14c429d8440864b14c4340869d0a760174192469d8986164c27186810e1e3b9a2e9c593116e4f1222dc3a70d4e116a212c34908490c960b885930a1e22dc272869d1be21b3c38786d90daa024c3ae86e31dc23b9475d85f90ba619fc180869910322084300871f0d76437c19383251e66391c74d90af29aa149410a405780ae036400a444192fa261c0aa89b6883b148490e82ba809f10b4a678441083a4b641218df1009e45a468946c386fe4cd202bc057002915be2b9856f13cd1af610b8318861700a418542159ac608544508fc68d4b0ebc1da94a2840b08144a6405780ae46921f4c38907d11a8627287688d3b514c77340378152412c01b4695a502074a344c4c1003512e61da84b88b070d342c146818d02448429d947a8d03077c340947b030e03bc4c892af03c226f429b89a48d034abc992845d01de077c0ed897f12ee14dc4bd465b8e3a4cb227bc11f262201f20dfc20b20aa0adc3769370828b047c384807c803300640a290c281db0b2400e407d81da01f41f2854b03ba075c522407da76213dc076854b07ca047c0768707260e2b4c0639249168e0e445228155037e1d4c3a2807d0a922e1227bd3b109ed194e1d391d08c67146440244f787ca2e34076811f0afe03242c3870724922d1c24887530f864d0431d864d21220e9c569426b8ade15c45d4420f81d218cc6c740ed87ca03b45cc81dd01da2e641f280c528922d6a076c3e503be0f94269820f023e0f942ba86c90b362b4c3f683a70e9e03b45c6865b20ba43443558b93286a2d1a076c3e5023e15d413587eb0fda1d3c3e085750192124476192b301da119c5a3863b0f32505c27b8b9282931a240a484f28a47195c329801e83ef15c4110416d83be1af484581f6823f047c0b68bb507ca077c29145c38b6a170a335c27b275220b2327c39b23f505b60b6811f8a96047a0b6c16d077a193a0b6c16d04e20f920b6c66b07ca07a40b6923e8c9f193c1f2866b0d022cc434a938515d51a5659883b5073e047c1f2911705922aa405086210a9a2e92340c1df07c919b683392308cd7193c1f281df1731198624986028cbf1d3c9a1464f8c9e0f940628b5b28062cc2327c11f07ca19bc26194471dc518ce06480c715bd1896324864b15bd047e312811f17360f9453081d72761047e312811f14c118b60578d1e8c4b0f9408e81dd272e047226fc54909bd16be3378eae88e711cc20741f583ea16ba0a8c1f502a108ae0fa822a8c2b07d43f0460383ea1f922f4c1f50f6914660fa8712892707d438c428d83ea1c520f1c28500d5047608e8103148a1c3434d853f145e19bc52c817128ed047608e811f82060f940eb870d0d3614fc0b88dfb02aa055c5ab411d82060f940f18b8d03ae2c541da85e915a603cc262870327f608f42f988430c76119405f87450f061c9428c811d051a124c257407d80fa047a2f9d013261914662c281d70b02127c26a8b8500fa04743a087430efe1d3c81682c323be1a3481f8227168e053434793551521078e0eb943082070f9428c8103176a297c5cc81e3018a0fdc5ad45ef8b02477a1f1d02d06d243b2081c5190bde0f941ed85730206134c1f1410382062c522f7c51907ca0f6c5cd8575071a134ca4545e983ae4cea28cc519176a17a4598433186621f2c99645e994be0f942c081d7018a2d6c88d91de8ad302fca3245198ad215cc1f285e91442134c28c45e987ca17a426981e50ae6166c3f6874f0442481457d45e989860e740f285730bd21fac3f6902924060b9c996891d161117a60f286cc8ad30f9453081e50a472ccc0fcc4c303f1132e173920287cb0f942a585230a1a15a21f2c9e907ca132c98885238bd227a4291854b1311148e29189cb03b20f92291c5230bde0e7c1dc92828bdf27a42f4c9eb0ae617a22f5c17922cd17a64d485c984264cb2291c9eb133a17244e5852313d2494425e854913a917262e489ea8bc70b9c69845cb86e634c22e4c99d0b9227a42c793270e1a14fc077869b13c616044dc869724a627742c285a90962192c375882d10661d1c3e985010aaa12b22e4c99d015b0e6405645c7a50208e403991668b8b19bc7cb45c1a092409407545b981a24a5a2b4c9cb07ca07644c445578776071405b912e8a4707841f244f98c96130481744cb83c2272a25cc4b523c111e6919932c88e7002c279430f8746082c173830e87cb0f944f484730a1a4ec44e5447393d611cc9cb89ca88e70f944f4846b8cde1c3477c42bda60e0af482e43e587be26a21f1c39b29150f7e2ba83c3876a432208bc64b0732045a18ac0ef030d07d60fa83e507c64ae43e483de80c3))) (q (q (ReplayFast.packedGroup 6 0x4ea43d0876f01d5081650e83bb07ea44ba0b9c1731412292492485350a7e28a45228335148505ce0b986c3251905ce38392490a7e15242c785870b5205cc337817128aa04ac0998e3f226246c404986f708421b5c102436388ce12cc295405f8b22017a19ad1cd09ce0ac2067ca5506c6262c067864f14c5033e1b180cf066a262a1b1c0cf08fa295451186f114c612dc1dc8649059a433c33c836706c60e544088a310efe44ac9ee83f288fb28445118a550c9a15fc1cb80d124aa1df43cf848087e7280493d8a3a819f291c3c58a550f22291c511857f075a226c1d38467096e4a34a1291dd0c76191431f883f108603d407b90d10f821dd4392881514b613a427584ab241617ec30183f30926033c23e47918a36298a3c5ca4714aa4a3c5084771942e1ae4510476b947a1ae4530445788ae0d3c854445793ea0d5451343a194060d3c51e420786920b7410340cb81961dac52a877114461c24089898b07420ee498c869b08ae23f45088a311402470451d864d03fe089c7468e8322c23a3a3b8c76b2762291a3b7c349249228b23b5c0cb0e0e4eda3b4d14d0575174e2bf83f888d7290c0ae8a2884374a3450c40cb8ba611ac52a8a630c92086c3318a110732493c75687691316032c5114769859e288c500871f876a496210dc5d3073e11ac5318a552862086c4c5882d059a40a48fa925b147511ae23585d28d930324364471b940e089c4f746c981a225e2340c70d26310a4e23382928c6b032498590110921174e2e98a49071a4f5451245d38ba6290410d882d20524cb450c45d3871e146c9ea8a1c8aa30ebc3404457859e0072135c41708321982010c26b0042076c0f381f708ae0abc2df8b62855f0ecc35c84c90aa24c5a010c1db04d6008436e81e7077618d41d282e70532080c151871b0aea174c40582ae8c6b079c2ba85990fd61fb4814874f284a1c7a22bc5bf171909ae0ed81f703ce008422b826b0aea16643f5902926521da2135cb750982496c42287cd28f209ac2ca42a3a82e1ac431a8313054640da27cc7090d35115e1c2802183b60082109c213265108861cc84f8804315d40f385990fd640a43fb87290fda1d3c1108021172217848ef900f075e4eb499c8bab16aa05345718457154500869968021162108860fb81e7044216643f5902926521b243b4d32d16091b260f385990fd640a43b485990fda1fac814932d0d920e7426546c983ce1d3c3644769a65a2ca2110c4c104422c923a1c3a309951326994817b09911c864208723209915c69968b1086170e748da41e387460eec173922128360c4c9ba86ad0616018c0f144578d5e1e3a107c2e704160c449cf8f2e84070b9c1dd8141050a0e8c9ba874283c7078c22b41e783ce083a0fdc2990c6a40dc9b8402da1b200b20d5c6ab03f506361dd82e70d5a0e8c9ba80631e4e06240c68179217a090c03d81ab029a488418886af0406085c3b88298860f0c1c18941b182f606c2264c6b90fb50e161d088fc841f0e14264820f0ae21c821bfc2b9056e0dfc142820d00d60d0a107c1f707ca07941f2814505de083a3a1c6ab0d5a506c031806b1e4d0e161c2857109921c862ca87eb0fda40a43a3851188ce1bf425585110ee90e162b881f7070a13240ed822116290e160fb81db070a4c8c3f5902924b61c821c2c5710992088499187ed0e9e15c448591df15f60e1455b47418ae211e225ac4b50d7203c2390d32d16111c7e8ef8b428e3b0eac197471b959e08fc5c541b180f60d4c0d847198e124752369c1ff052d16de32686d283cf15c40f385b68e2b496c56246d387164fcc1b586d28e27028c09d4325876249f20fbc32503ee1be40ed8a1c8df315d42e446f38ae247da0fbc6f303ed1bd61cd93768de71174077852d0e4a1fc425a85710b291bc61dc82cd00391bbe0ef89788dd7077c4c646d3a65603449d5422386a6088a35dc3b5268908fe11f908b0945154e1cf82cd23e90c9635d81f70aa61b4c591947906491b4e260891d0da5154e0fb83b50e06210c39283c30aa6117407784c109591b4e9578b048d93477c57b422b84560b0235dc4b50a72164c26e86ba8d8719243268a128d3b0b3c810456787160e3c571432780f20c9a05ac1df016901fe268807e87cf091c2b3430d86ae0f9a141c1d905050be61c982f886170c3418544f787461b0a08ec6e3023908661db8218838b0eec0e242ef809e13da0f4c6bf05dd005e0f480168d0307749be40bd832a02f21fac0ef207107de26081f687e70fd41f986608a67086c51241f783ee14cc2df41f783ee15d45888533044107de29981f70ae224749578b0083ef14cc0fb45dd82ae2d1202fc05f03a114ce0f081db148228642b883ea8a4b40b42ee404f809e4c9429985248cbf05c46fd45dda40e197a2b7c5710bb914ce29885390d021b24299804f0e1215bc3698593015e1304271845d255e4a0434e46d38786263a366c2ff29711b2e0d08ce48d9314e434084c30b26138c35dc66f1dc51a862ac856109411a7675d8d1304963a6a300c20b26e24152299d121009d0c9e3fd9490864b15cc2b88b28860f00a41cf829f22f90be616e8155060d013e19383250d02013c2ba84c1123a0be44de404f809e1a0429c85930a651776264822085670e6c867404f8a620c942c985dd0a720c9c02789c713920c943408593138a) (ReplayFast.packedGroup 6 0x61413c80ef1e56196c112834500c61b3c9b1405b80b609ae1c681d9203907c689a92630941016e1de800d0b1a09ac1c684e90cde490402d81f1284a210c40a94a90c7619e425e854d163d07c61d283bd001a163413d94270eee12b202dc3af077a0404a3a911d013e509c3bb83bd223a090c13d838d265a40e44218783058207c402d8291063e2cf2148c27b20720e3407a821f05be0bcc17b829105ea03341b283a089d3288c51d827b07021ddc3d08427069228c41d284ada9521aac31d942303fa0c4c16d821e84d709ac24cd2af093211b45984499a55603bc236942510861c942a68b1f08fb12f424c446da55603bc1f04427875e0f121d0cd751a524adc67a426b877a00342c6838d0dba288c1dd8287255e0eb413d866f14be087c996903905b620fc421884701de03d484487830e52074c0e682c1078a15840c4822500de0d04213826b074a52a435593ee84d7422444d8a3105c20b7c14883a105e6033431d86410c8e128413591351e590f7624e849f080a11b400a41fba7aa2c2a016c3bd08e200341ee857f03b20ebc1918ac1005a2b2c1a8900d065e1e8457390290a624ca4575402d8d560e940ca84710dba0b9c14c81ab03f60eeca0d82a3005a1bea1fac57f06450f761de8471001a07642db43c181f6027c19ac33503750586233857f02ba139c94887750e9a1f3c3e48785095a11dc27f4141877634c209fc09f01c50036065800d171e026c5d7838f027e2c9c387814116ee19bca128f99108e0b2c3948aa1069e20ba0a0cb27071e4aac077866f265a196c7cc88470596049c3948aa11aee092c417413fa6d6198c387820c813700345c780cb07822c9c1c6809b16ee50944238729105e0d241a78b5315421aac04f82cb0f1e4e1c1ee8161068d026e59383ad074e1b741dd92ab040a03bc13c932d0cb60a640a08847044a2d4c1768729027e0f3c55082cb01350f061d78ae107162c9c13d820516ee4ea43d083c5284a210c81c8783063e0b02102c3f52555063e3238641019a11f2006c00d031e2e741cd9377162d063e006870f0196063c102851b075e0e34920829328220f02102c2cb28a9063e006936b0a360e3459a8aef01a21de2006c0cb040a00340c744b388ce0cf20c7c57f162e063c259878326ad12ce5498b67044e0b0c07781871732151c233833d1729063e1da818e892718845c3423583fe3c52006c205019608d42bf8467001a2d9c2a38b95067a465a11acb1715aa1934067839724aa1ddc814877f092a03bc955818716ce4ca45cc4205819608d4102433d89ce0cf2102c205074e0ebc249857f09660d3c0c78467284a0a4c946883f01de18ec3ba818721a22df42738b7a896715fc1d383af08ce5094149928d107e03bc31d8775030e434455484e71549063e0c792aa89270e349204417875e1ea2102c38d040a124c53784171615124e259849314ce105e1a79240846b105c065400d85960e9c11a903d030a0eec2ac86c109d2003220bc4170596027c1d7818f07bb0f7409c44e98a461f8a20bc20509d20e3412183af0afe12cc24988e308ce509425b928d052620fc42186450c7e03bc3ba8725102a061c255920b15d6105420b913709da18ca102d2ab01de0814274d28f1571124e13d833f092512ce9478aca892719342dc4481a86a14c45ca447d845219820ccc2cb013e06621f9c57d242d06660cc933087bb153426e43c196fe0d3c55543a18712422438882f328450d9614692da866b05840b3801485730c5c3769336819f034456a40cb819e032c0c585350a7e143415c8a5714a61c3434d8a2d246220b4814932d14390ae629f870d0a1a0ee419a864905720e7c1ea43358e1a1a6c08f898d14ba28cc27380c905621e1215cc66301d21b246d8421b8b0e1c2c2d4418b8196033c34080cb019e1c348e4850d0cc6062c361820d8cde402a0c5ca0d143a295c33289fa82e749dc41640cb819e032c0b9818b14820cd450e83ad071a19bca12883f108e40b439483c50436295c967903f0c761a3c1068a39069e0d244fd83dd145908363478a1d075a0e341e2858f0776078c89781d1145a03ec17f813f00d627ec10682cb1e29086e38392490ca628b40b8947714a5062e0c580cf02e628642bf846704361bd4524421ba4261c1c92486530d1e14d45148a43148a139c94887cf0a01062e067818b096e0d9410d866f0c920ae45124365896e141433782b90662263215cc70709be40120c5c173019e032c2c7818b07e65094077883f225e46c481683bb0a6614d49a683c08317120433783ad09260d940c5818f81de0a4a0c5d12f226246c41bd818f03160114a1284b70a36491c423863b0e520e3415c882f05960e821b2c66f09260814077912f226246c41bc83650a3629821b2c47d0a7e0d92249c70724923e647e182cb08ad12061dd912f01de08121e0c6dd0b0e0e9c90987070ca61a1c94c909086cb05e4287932d0d721a7c420884721b21e3439487ab09020d941e0815a89034ddc4178a3324520e8223ec51b14790fce1d78292840b0eb41494173819e032c0b982051482282450c839926ed081606780cb02e60e3c1f98a0d143a09ec1028a3927523ef21f9c0cb019e146c0b9433583ba26120b9c173066a29240ee898c866b161c2c7870709be16a20b9c1731482283452b8a1d07160eb413d82051472)) (q (ReplayFast.packedGroup 6 0x4f4c7a392651ba100c68ea855926261aac10182f1074e0aa418c803106f21a52082c091005a08bc101809b032a02743f3941f047205349e181bf26261aac1788237056a089c7a3803185520ab414586e31eca365c78685df006208243b1881d0d3219f433f85231ece1b443068613020a3d6409381330ba9027604d8195012200b41178203013a13d429882bb057205ec0ca93c30d560bc4371886505d20b6c171944f155105ee5b3817b071a07ea15cc2bb005a08bc04e853109ea026c0ca809104064f0c35582f10dc6053415a82b905c60ba67b88f3f0b561ecc11d928b0c1608e49a4807310323dac2fb8f731eda34e472e90e90a2610d496c42bb805a08bc04e94170d560aa418b802d013606541178203013a14c404893c3029a0ad415d82b885c7089c58b8b31071a105a15dd41705520ab427a86ab05e20e9c14586e306260b6c175852305c60aec3d9860b2692150c2838899289e2e92171c227289e2cc215dcf531b2a3c0c2ef85ab0062441215ccb6716ee05ec2e942b595262a840ec85d2813b026c0ca8091005a08bc10193c30d560e9c11b81bf076a0b9411382b9057602748a6841108b6195c2ac82b506f60b8a04ec02d045e024410186ab013606549e18237076a0b940df822705720aec1748f3f0f6608ec945860b04724d24039809d1ee23da472e8e0b1ed617fc7b942e982de004c9a742bb800e4d3a15cc09b005a02440ca822f04061aac1d382b9295215642b6832705760a9c18a822f29521564432837905d2117a18ad14d032a4f0c11b81bf076a0b94113814d02de004c11c8f4f1e92365423d8315171d0aee15d90d9062d0aee0e8837b0576048c0e74327845e0ae401686ab074e036c10b937105750ae6016822f055a0aa415c802d05520a8404d8195012208bc10193c3046e0ed417286ab074e1b74a4681950ece05bc003803d04721572172c2e515250c560ec83f885c70adc78e80db05c50b961978aa485c743640e84237962e2cb49ac832e837f2d9c9ac832f16f50246117809b032a00b416586ab0f1e3cbc30082e901b605bc3f394170d620b2c0df8f2f008a0bac0488523046e4892117c02d0de208ba146c69f0ccd08be1178b49051a2d9c16e809b069a2e3c0ca8155289e2e6433784b705c614c40b842e39c6614e426e42a39e0e1da2146c22f162e2e3c9578b9908ce15fc996883f10861dd439284e706c62e542a18b86845f09ac04dc02d00ba00b4378809a8447104c30c417b83b228ea0a7c35714f9030e03783dc811344f46bc813480b729f416e8a88809301240d4819f1a0901266a8819d1cd500b6988805b005a2b540448195001a0e5c2c689370092040458b827b029e2d9c1d881eb0eb252a431d93950eee0a5c14d80310186087c81c82e301ee0a320a7c14f00b5033613d903901de4cbc0668778819f01e42588136819b12c4949405b805a2d2456a8089072e2c5c13d83b500b62d9c16e91e90629016e1da92ab030a0eec02d4089805a0a8c5a480cf16ce0ecc56a8937162e09ec3378089064e0e5c5c793950b1a1ddc40894a90c76194432a9255052e033406184f1003e17dc92d932f207219dc10f8843094e03dc2eb82e505c618bc330408984f62d241d98a4717321ae40bd93290d5608bc41f8841108642243c687230f062054111904d05822e54a0b863b0cee0e5c18f87110ef20a5c7df82e5019a175c044432795aa0e5c13d833f04550a8e01680cf16ce2b5458b81e98d7620fc92d40cf819e053e17386dd074a0a6401692af17320eec56a8b17072e07a42c6814e83d30e945c782a308ce08ac2bf8b9525221dda067c02d148e2d2402480cf171e05542c692af050e0eec56a8b170cde09ec1d081e90c7643441ba903901de07340e981890ac201bc25091a5080a01aa0f4c02d00924abc5a480cf148e2e3c0aa866f15aa2c5c1d086a9076a09ec2c6828707760ff40c4806f03d2157c2b281d301de0d1c24a84050f02126c1b4812b1f2907a6024802d15aa2d240678b8f162e19bc9578a4702aa0e841fe8b9903d2150c2068b87097a10547f28ff11f0604cc24586510caa0b4c6af801f0352189c19343fd876a09ec1c883bb039a016e077805a874305c470782d30a9e028c70d81a919e9033e56a8b490722291c3268467096e033c0aa857f238d08ae1cb927e809300b4024931115a9012602484f904550d96a17935e845700b40248397162e09ec1da8915171e1634a54863b029e2d9c9ca87771022495414b80cd0186087c81c932d20f219dc17282e31086129c2eb87830c5e08aa0a7d4a90c762c5c1da827b074a1b7417383bb0d56053c9f2877680934c441b2802d169200b41c88b1704f60ed43378eaf05a6027c0248b6705ba0a5418ad1ad062a2e62024d2ab030a52740244365a62200b45a48391162e09ec1b28b6705ba0ec414a879517321d342404365805a291c5a48b170cde055413d839106ca01261da83bb01de03ec11791ad0d6a0b6c1a1806b1bee3b0402482f31d1d0d961dd8a47169205540e68df71d82199c0b880490d523a3c17f8ef485eb163438c429187fa2e1a102d1eb1085016e8d6822f05b646f2016c02d00b62b842c6838d040a2b2c1488ac1295218ec80e924703b212f4a078a1085230d24920420580b62ae40168ae1071a19bc80e820503b22842102c2052556) (ReplayFast.packedGroup 6 0x1be42f2810301ce2bcc50a870928f24c6457c81bf1559039e073825907720e7427c83d300420b340b640e781ce0ee41ce84f907a60b340b684f907720e741e982cd0aea076c0b98abb09820f3448e87ed09962aba0b9c4f907720e741e982cd072e076c2ba869d254a128ca4f81c302e602fc0a686af062e36d40f8941282db28140568a2481cf28640ed80e71632531458986af02da2ac40f18b010a620abc58a416d9632063c50c40e78aea1c04558839709820f3448e87ed16021d3c07381aa82071be40818a1502da079c57b416d8df2040c4d084d3142a079412783b902da2bfc2b994c90b362ab43f687f1073e0bbc3a787bf298a0abc0f690870d1a4c3457c8af10c761a3c0a680bf0a86504c57a83ef00fe29a41648bbf0d6a0dfa0b6c6f902062684269824f0e124c1c9508aac8207093c37c810303ee00844bd8a1d09a606340b68a24831b28843798249108a080c0c04103873a0bd40818a2512f615cc26981df2676166c50287eb0fda0bbc81484cb0301040e17a839d0b2606344d68573041e265c027810303b6166415787ed0996268a107c2f5135a063e2b9806d106e1f340c741b18a620f920c6c1e505ea0e7414282ef04c21fb43f887ef0e9e1f4481687bf0e9615d40c694c50a4a132c346930d259e40fc164814d017e18ec34781b10a86504c1578b0307de01fc535418d83ca0abc586818d03c629c4357820f165d0a160f284510fda1d3c9568abb09961fac3f690290e9e4ab492d8aae84c30794228424f8df217941278af284b328640f38b10849f286401089a509a607942ce87ed25462ac43809045163106c658381b114d909264bd823fa546281211bc5cb23e908be06480c7157d08a6310867a843b02e400a4209877240848b380fb01fa049c19a420185860db407785eb067107fe241851483f71f343e290230b2907c631d94a6837f076c11f418f83b60f320c5c6af03c506069948a1682e72cbc08b8ab482a7026409d411187760b9c95581851a620a1c1e040f18d72130407840f7850a469207ac6b90e424ca2067c3af0aea0e3400b405387460eec17384cd0d5a4dd403140438cce010c01e8134800b00b402982cd059e00145af8ac115fa199453e400580a60b3c00282cd08e200b408080f515de238c55c8a67213a0e541da932d107e2104421874f205a1dcc40a92cf207e18f4321869301ee080417f82fb06061c440e3827f017e034c39b85190452187432d82590cf603bc06740f7805a001402982cf01ea0b345778ab9265a20fc81692cf0c7648c457380f70256048c1308543097a2b6207bc005005a014c16780f5059a2bbc55c932d107e40b49188ae70b12299c33783b903a6158407b8f2106b20d2c50892ab159503de89e81f081eb0e44088896f166a2aac13d81ff076a4cb481c821f107e210c07a80f705c20b7c8448783052e054c0c793e88223044409fc2492091044653781ff23e241241b59244820b0e4c930405380a6001408282cb15262d24016870f162e2e74337932d107e210c816881524624b3c5ca863b022212c426b84930cf504468028dd3097a0a42082c05316922b540168b9d0c962c5c13d83b5265a20fc1ca86e4813b0604a26409b872a40b4224405380a6001404d802d013a07645188afd075a0b2c06f8b5f071e4904381911d107e4aac81e902d02564b3c31d921e813b00b49cb8b5e8137014c560802d16be4124a13882c80a700b4029809d06aa0d241ab8aab16fe298c165849915dd014e002809b0596037c04e835506ae447450092ab207a061407d80fd0256049c2ac85610376014c90f849b0a9a4a6a04ec3892481026e04d82d3013a0d241ab83bf020a2844565813f15ce19b43814105877e0d5c1c4803128ea1264511409d813a2ae41d681d90fae0ccc508409d875e170204dc09b216a4efc55c409b87961e8c8169231005a1734573909d0512151c508403184f6192c01882f3065649ba018d26905ee44e414b400d893a42fc201836e800b00b4002800d059a0b3c5338aab14fa2a84537839126ed0036016800d16a62d24088928c801b00b4006800500620b2c04d835715aa2e3c58b8b9d013a0e44927827b076a05ca04dc02d26d6026c5708baf171e159c59383af084e09ec1f187a2813700b404d8b9d166a450c9e48426813700b49b581be800b00b4002809b059a2bbc5608ae115720e549bb409b848600b4006809b020a2d7c5a98b49071e15f40888d40820b062c121800d013604141ca81bf24822e3a082c02d020a2e720dfc3950afa1ba4416883920521ca4213932d162d062e01691cb020b0e24121800d01364902002c02d0516198c9b581bf000a2d7c5a98afd07321c7c9274005805a0a2c9b5866303fe3cec78f835903161b64082853b000906fe121821d20e2090c8dd8d792372401c6b9824f1ec105ee6af8d6f085a355a04ecad5013a2e3a0a5c3730295053e6a78ebf03463862082c105029e09441298d6c829f353c12a8fb4820b3c7c79a82571a4d00c60828030800b049c0998004822319245af410595561924550409b8136053c549409d962e2e7413d811081370d641ad8b4880632aac5498a7d154229bc1d6838f06ae0fca016c02d00ba00c2048d281269204da018c02d0de2041404d802d045e080c0ca8091278602743f381bf046e0ed417282270062)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc1ef806d0aea07dc26193110b361fb43398b2f1a5e3b0200bc0ad07be005c4bd80cf1431005e2df80ad07be005c4d2420780fe08fa0fcc3df00da19cc50f40178a8e0f7c2ba806d09a6166c3f6874f040e0ebc00b41f787be01b40568673134d07b60c2834481b3164c15e40b581b201b2010c02100da02d450e40178712005a06cd4c3240902de06c80b7286d079e03f80ad0dd5070e1dc91b282ef139c1b183f104de1f220a0c46b02aa1772078d0a1236e01c40e640e78aaa12aa056c06d028202b42b986e30036039c07883cc815b05040e1866f0dc602b4073c4c1028215cc1f584c10ae61b8c00d806101cd02b62c9870f015a05da0e1c2590283070c0a0801b0b7e15d41e18a18828305040e1c3b900364af42ba84c107d628920a0c01b098215d41f58140815b006c2ba80ad09ae28fc12e814081c74f2414840ad80da038c05681c281c7038c010801b03ce29042b78a1883cf006c2ba802104c213ba078c7eb20524cb43fb87290fda0e4c50c81f91449039e50281e51449038e0f680e700da02b600d802104c215d405683eb143902b600d80f101c602b2078c01b004207dc16682cf03ce083c38483850b8e03c2107ca2114b207ec50740f1803619bc010826101e240147b181310e3603446d940f1943e03c450b41e7803600840f380e31439079e00d802104c251e405682b303cd07c61dd869e83db039c03681c3a45e070a0f3c9651425070e056801b01c700842ba826107d502b600d81f7004228745108a2501c648242a980ad1059039e00d85750042039c13085948283078450c40e3944a1eb4502401b80fe01840e182a30282153429d854700fe09042ba82490b261c3c16581e700da038c00d8b93151e046c5b241e787764aac698812b05da07c20a0c1e10546070c120807f00da0b2c2ba8141075e07b41e641c3841e14ec2a385750422070c260859503ce49743f542118a8e13042ba92ab01de165414b87eb205215c424b8210841f15342c984dd0982083a00dc15d0ce6093c00d850917090a8e03f82a30cde164c02e82138e1e3e62071c06d0cde15d45878b150426105400d8b011fe62c4c8d580e28547153415141c383862c4a151c59309ba13043378f88841f19bc0f08ee283db0e340f087f705461ca40f683c706aa2a2a0a0c1e10aea4aac0c285990fda1d3c807814d0376027c04b820f02810a8e1c987ed267e1fda14bcb1309722e2a148c3892471046e16e811a81871624061428fa2b60a8a144c57924190a161dd85e284c3130406540f780da2bf206cc0d901ed00860ca802084b30784a2c424f83c215d4120824989820fac58c424180ba01fa10ec389043908de3258d3284430574284421d8756529200dc4bb0035081e0369435162507ee8e69383045507e669785d883db07841f4411b8696046a03fc54700fd052e2af814a83872c540e18b0083cf11e45b141c3896a2c4203fc21d03ce01fc95181c280ff15d410e807f03ce0f0c4d341c383f22ad203fc1e700da15d41c981ed255606141dd807f0b321fb43a781c3029a06ec04f8127046d01fe0f6821d03ce01fc589846d15a101fe2ba83c300fd07c681e85610ab2061414383cf00de025c8a9849a83db079c10e81ed0aea07ea0f6c06d03e2081c0f68b12840f4aa41d4844683e301b41038b1303e22b42103c22116f22b941038b2a8443088485a8ac884434ca480c83e8843b079c339806c84234aac95780ef171a12e458a41e78aea079c0fdc5c903f5083e176834683f74c440fd8b2f04422ad20fdd31100da057499281fb00da083c95580ef00da139c26784c10b2a1fac3a3847d0a9a2c820fdc1fb041f1a2459941fb82ba139c07884cf161907b60f6844483e32e4c14a8b6483cf07840f392ab255e17240778b15098216540fd87eb108a1d1c381847d0a9a41f20f3c06d0b92079a0f6cad10d762d920f3c39316022ac458986a505ba130492d883f10861d3c38888150f0a0a3c33c40e7804213040fb87eb0fda40a43a381e101ce144452041e5873223220dfc503066d06ae36b83168337066c365418f93f228dc1a78a3e831b08449eb41819cfa3ecc0cd8e3682e716d42d886c482db18ac13b410381be0ada073c021148902b6814818080ff42d455a406d8bca1be4073807f015a2bcc9888aff020601b40308aac8207179437c80e700fe02b4579931115fe15cc92640ad822214ec08183b9262240841668575015a13042ca87eb0fda40a48169329155e412458640ad956e02b459941038a7604445808b150aea084a03fc0e70df2179403f8af313424c9457d8103224215d40ef931115fe134c2cd87eb0fda40a43a793290d1a2bc40a68185255606ec23f82408207179437c80e700fe2bcc4d08aad255a1d5c41c931100da2bfa03fc10307724c94935814502da014c2a3807f134e03c44d1407f83be15d4269859b0fe21efc3f6902d0e9e05b4890854700a64c440b98b0d14d62c1c346903f09fa01fc2a68b0282e70ee493581df0aea4c940a284d30b361e6c3f5416d8aea4c440b689ad0442265a0b6c3b9262249ac9928145073a130c0ef85752542166c55d87ed0bf2132c9948aae822f51a410e4103934a077c9518ab100a60bbc58085f92651039e2f286f90206039c5798a150aea076c0b68aff022e0f3455687eb0aa640a492d8af082db) (ReplayFast.packedGroup 6 0x139c1e882b10bc10cf61d791dc8227044c3ec847c83ff139c28783d10a96163c0ff84db09b2032c58d9425067a4d844208b050e460eec9e7851683ff0f442c781ff07de07420ffc307077619bc273850f0a96032c0b194250ee221042bd872303fe1b3c80143ef87a2152c0bc83ef284a21042a487230226286a1f7c30707a3163c1e883bb255e07448978b1501de19bc1f78b1109b21524587840d047d0fbe273857708ce1f7429643d19602152c50c853526c22c5219ec41516490c1e2f094270e990b6e2a580ca85370fe414d838f27a90a6e06282ed005a0bca137c70d0d3507ce2a682f681770e5c92b829a80b302ec15e8059059a001401683f907e2192c1dc9049105a20d481488150cde496c38186fd0cee0f8c1b586b5050e47c485e918504a612347dd405987fa01fc1fe83ef01760af41e8805907f212042479325050a09bc1f184970d1e131438483f107664ca435c906d20f20e6c2c0883f0c3e1874310863d049215141ca8691067a185423481f30e220b6c18344978e123a541f8448f891e02ec24082bd092e18842a68248892f02ec07b848107fa131433d8813205a48c42a38394892719749638e8a891f1c241f8448187fa0af41f981d700f6031407b815506b20e0e6f58d0d041f50aca19405980b202ee16482cf01760fe41fe820f22660fc2107c0bb059e0ff4087c70900fd02ee28682cf0b1e0ee49bf80bb059e0b2424089ad0cde36342a581d7144902ee05d82c9059e1c344cb84c50cde193c8028ab309aa4fdc2c7932707724dfc23f8ef91b66412c0878d7681771c3416782c90a7e1b8c9fb858f264e0ee49bf92ed28d211fc05d94d3091e198c2e18585041e135428f8382891f192c7798db1037a38ea107c58527ee163c9bf92ed26f6126c40785c3091a17b428f820f0ad512362d893f88907192c3248ab2890326b40638aba88f7065c23d852719f511ee0d390e31bc111e607982bc88db0fcc9588410846f0f1c15c823705dd11ae0248ec0829f053c2358d17034a33ca235c1a7035237d2228c66f1f61112616e815527bd111e1b9848e888b1b6477c40c389523b6202dc4d90185005e00b805a800b005c002402d802e00b2065c0170195029e00b80a6884f005c9b5441b802e4f0a062c0170189105e00b93a08827005c9ac4411802e2842202c01713850ff600b89aa87f3005c55c43f3802e288a1f8c01716690fbe00b88f887d7005c4e643e9802e277a1f1c01716150f7e00b8b3c87bb005c5bb43cf802e2dc21e6c01716cd0f1e00b8b7e8787005c4f243c1802e296a1dfc01716f50e8600b8b94872b005c5964391802e2eca1bfc01717490dd600b8b9883d7005c0f5436f802e291a1b4c01717390d8e00b8b8e86bb005c5c34355802e2b0219fc01716a50cd600b89ba8667005c5184327802e2d6218cc01716910c5600b8b5e8607005c44d42ff802e297a17dc01714750bde00b8a6285eb005c52742f3802e267a177c01715950bb600b8aee85d7005c57042e9802e2b52172c01715cd0b8e00b88c285c3005c50042df802e29f215ec01714dd0aee00b8a668573005c54442b5802e2a4a159c01715550abe00b8aa0855b005c4ca42a3802e2a6a14bc01713150a4600b89ec84e3005c593426f802e2cc2130c017162d097600b8ba684b3005c4eb424f802e2d3a124c017163d090600b8ad884430e5c1ae42119be237cc2188dee82ef005c5ce81770421054e165815282ef005c1208b91173a08845c4853f172e09242bb81768493005c5ce853f172e152c0ab8a488483005c5ce82410a962922120c017173a13642878221171214fc5cb84e709922da41dd866f01e208fe20a84bd1fc9039e382884110861c8c39280e70a29088600b85491739085625e8214842314d45cd420f8dbe1b8400f41ed802e27344e183491375018e03181ec840f0dc46e041f9802e07745b341158daa2fbc18b411389ce106a010c017041644840628053020207e403e83a30d4a044c13886ab0e024e749b884e100421c0c2a686b91086205408a910f2679045608082070d9e0452103d48d062e112c0e64021802e008458541f9802e4aa4105948d0d5609c20fbc01715961ae457541e9802e4cb455c41e7802e152c016870f002e0014a2a41e1806217020efc01704e1076e00b8ac115de48c4573411d891a456a06cc017166a4e849f840cf802e26ec4f689c305122792027c0171376013c4f640b58d461bb431c801e815b005c1ca8acb15ce1a5c2bc806c80ff005c089406d9a121b9a010c0170041013e91889e480430cc45bb401b8c9619245674017802e078400b81db015a006c00b80b503b6077c036897b0042047402792af0dde07a44bf4021802e077c00d81db00da02d4110898712f615d412e85431305006e00b81df003601fc02783e5016a01b411080210a8e269a010c0b5265a130401040b5816a033c00b81db01b2018498881e681b3005c0ed80b50aea172450c40cf802e076c3758017262251ea05ac06d016a005c0ef801b0aea4c442e489ac816b005c0ef801b139e269400b801b03be01fc02783e50aea4cb441f87d10e82271c06c905d13921a3c0ae904e8137192c13d809b107d00862b98606802f02d400b80ad07be01b42c9866f019e07e44bd84c10aea081c010859b053a1fb45128d2f280e3ec2067c547002e)) (q (ReplayFast.packedGroup 6 0x1b6436a81b5276a0152013c0310002152c016870f004e04ac25e9004804f152c016870f006200bc00080270016001c0b380451df238fc0de8db2804f152c016870f005e061c01880230002009c0c1817f236e06d40348045026e13748d2805705a607046bb8ff304d210d48044045805a04c40378045097a109c94340278a9600b4387802f0062008c1788001032a07340e781bb06e20dec0b58d771f863a040138131200a10f421c900908aa3f7a013c02d0e1e35dc6ef80511df204046d98137004e02cc26e8471010a090c041872f0e5a1cc439987390e7e1d6c3c980d301f207ac1af838d0642087a042c4711b660b4c145841d01a63f7c350873d24ea1d942ed8f3c8047023c04b81b7037204b40938022806300bc9ec8030805f152c0168005005e025c0db81b90cde084c1dc916707a607440a58346805f00bc0f340318a9600b4109402f8a96001400083b9264a03c401784dd097a04ec3378fe51ace10bc21a8fd31fee011c80b402f8002152c99283b901e20014016802f01ba037c06b806922ce074409283470ab2158433791cf0a8e02c436786d9013a015413b921d006100be000854b264a0ee40788005005a04d409d80fb0cde00bc034834701621b6402a848b0772151c0588dc30a421b3c13b809d0063171c1968236805f00042a580050cde04ec99283b901e200b4042804d0096122c08180b1222e06ec36c8387030a09dc2e3802f1a5a0ed415982df057600c47b7408588c201560bd8055086a10bc7ec40559fd610ec7e4402f87f20af411a80f6801f12f483594248003026c02a800102f2003c0178a370a6a14fc52680f51495016e0ec94aa805f00bc0ec93b1005d0156017809b077644bc07791f303fe5094421884707c21e0c39494cb00b60764505402f800205e404d808d03fe0ed401783bb031244bc077805501360eec897834701de02348f98a3f050e07fc1da84d900de00d4381883f1082210c3c3874b0f0612545668153151a0b0c162827906ce0db42cb8b4106b205541828247035d00be04d808d16c2003c51f8085170a4d8429f8b828003026c046858f03a20eec29f800116c202145c18b8526c2152c51f4001813600bc0078245071a163c0e780ef03fe40741f081d90002282a042c535013501561498b80805f026c2c781cf09b200bc00780ca805f19bc094812b0b5e350c0ce8e5e801f152c04d400181c6083402a809b0cde00bc02d81ff075a000441692cf0c76003c907816101350156071809b03320b2c071805b071a026c0ff83ad011a00043d080550789003e07d858f0242049c6cd82b7040e06f401f81d1001e383a000c09b0cde160401780fb01de0e340ff83ad0efe0b0c0008121024e366c0de8e0f007a003c03a83471cbe081c09e863b259e485c41a817d2801000604d80ef03fe1dfc16190290cde038c02d838d075a023404287a3078a00046a182cb00ab152c0c740018202015412580010e5a19c404586fe810b026c0ff83ad01de0b1413f82c30cde00bc071805b071a0a2c080902d24e24b3c0918d43010a366c06f8160824719bc14581010256048c10d80851ace35dc33a86d91add021602a8084843719bc6d98da70cea1b646d64085804e1cd4042402f81c603bc04d81ff075a0a2c080820d0b0242e422187a10f4619243bf874f261a1a34017866f0b5e0b0c162812704fe346406980552431083604d81998a962942071c0fd00b6026c0ff81d901c619bc2d782cb04723a7c0cc920116e506660ec8ee3075a16042218675088a3baa071c1d90419016e04d83bb23e644bc02d80e303b20664106c12b0b5d066604d91f3050e163c1dd81d10312016c0718045225e03ec035817902a614fc0ec838d048a066454e835b035906661228ba281c7294415880ca80b7026c143858f077607440c48045225e03ec03580ef23e607fc01a805b019613640a989f9207209e42cb80e31455016e2c0838d075a07641ec90b908864f343d1863b0c921a3c3a7935f0d1a053402d82e707461af202dcb4b00b62d3204dc249005a097404d932d107e40b482480610481026e016825d0736026c1e78199048219ac8244199805a026c1e7835d005a09741cd870f076219bc9968f99108e0b2c39485410545026e12e83bb0136044417a819906ba1a742a982a30cca09020ccc581075a076485c94ab0f461d0c120409b849e026c1ae83ad07b2079c17a409b8b02154c12083b501364cb20b0c1ff011a05845c486f5170105860ff932d108e1ca40b08ba116d60e3c1e2835105b505860ff932d108e1ca428d928f251a2dcc56d863b043a2d441c683c5079207641a780cb03322a72089c4bd20d1023629a85490cde4c9c07793f702f2086c0ff870d0d3614fc0b19319041a02341f08ad702262b72046c66301de0f448058649011a058457443d18c9a03447c881231b5d0836331866f041a2ec45d68aed03f62d72106c625201507fe29f81ff04360f5c0b193190cc60f44241820c87af1c340ff43d183fe086c2a58b2f144a15ec0ab870d03fe086c0b1931916522aec25b8467072e034432691c684370ee4993858f07ae04ac10d41ff83fe14fc29a8b2b1626509442088430e461c941e8854916390f4625e841508fa12ac077855508b246c20ffc3d103fe14d42a5830714410ac626c824483ff152c0ff84710196) (ReplayFast.packedGroup 6 0x44d41f88463019a135c2134033805a00641dc802920420c542a982ed05660fc41f0866f01de022411a4029805a00642a982ed072e0ee4002805906160ed4381821f10861e0c36782be80330064019804c8033003c1dc802d009a154c0f4909d107e0e6c81686e70d1e150c0ed839d0d3a0b9c910828528360c4c9b7816f005216cc00c404d80be41244169029265a013202fc05f00b2447c1fc405f8736003c1dc932d26ee20fc421902d0f064b3c31d805f0d3a0b3c31580a307a609dc13a839f226a1ecc17584d708c5017e1da866f001e0ee42e3807300ae0bbc02f83dc80e70aec157805f8006037c08184d720421a0a02bc3b9044e3d0c16082c300060db4077845d039a07dc0bc8338809b496c1f14033a09220b48148033225600e699680588067001482488370e4e20d43bd882d2052003c32583b90b020e6c8fa83730e064cb437e836b0d6a0d0c0c280f70da60af405183f3006605540e34033817e034409d84d704e100ae7d88fbb0cea3eda006c637093d000e1668003005a4fb400182cd005a02040178005059600341b783f3071e4cb4920883f083640b491e81e2801b0b341658003010600b4040802f0e1e19bc002805703b20984996839b26ee20fc1b1902d01be135c81f868f03c602443b683cc8007163c3378003001a0204165802b00663e840d2819f0352389c73980391aad00ce015866f001a02041658033026601342a48001086e10ac02f8fb708463e9a02fc1a5033e017c8858e39084638b202fce7f084639da026cfb1034a067c7198e7b0073050c01e910b0a7a05ba019c02b0cde00cc0068049007210a421c842b081a357a01cc00d009212c400180810596000429e8039258201cc8608462807301240808039034606a470d8f51028605bc0b880db042e3674790847707cd00e6024828b1a6a35440d28cf5028605bc0b880db042e337c694847726c900ce015866f0006003404082cb007200cc02684db000101360248429009a1b4480a805f1aa2069467a86d70a7e14d40a1816f02e2507c0c9821707f5017e0d4842f1f4d01562068fe4809b108402a40398092499419d87c70067359c0d48fb08057000c3378ecd051604040198ee3007204b4093802a807319bc00180331d9a3b8c68c84390a920002019c66f0b4e3be2015cd8d1b7e00cc23b80b301a61cec3d887bd1dd6108c061400b889a46aa001c0810b1e000c098812b09b2136c89781cf226242bc1bd808507760a3c8b6852f0d3d000e001804d0a7e00ac2f6800b01aa03ec042912e80571524204400b8b1e14fc001804d001a0b2c14581010b9e16d42d885b320e2179c2f8846f00560a1c0e292af03c6425c8c2800b0096010420084f31a3e02f401a8e1b0ad602742d28e0919f238bc3af8e36805717b4026858f010200ac06d808503a214d434f402b8a7e000c2a4840a800701342c7800d05960a2c080847101be058c04d86d9026e03ec07e80390b9e16c4838865908060ffc203831b230a02140e2807500be07440a781151a3e02f40478e1b000602740e5802b19b5025e28387488073037c165858f013604dc07e81630db201340068081051619bc29a853f0a921b5401a840f2142002c012804b062e025c0a782a1066e13cc34591451a3e02f401c82ab22a900e60cb809d007237cc8718cf08073065c0248ce51bce084401c4097811e124c04b8e1b0156094c04e40978126069404b40ab8156386a047c0bd1c3602740478df3015706a4678408f83de023c716409d99ce06a46f2408f8ba242ac4039137086238ca026c58f059600a4153829f054a17d40268dc5013604dc07d809c801b020416580cb01be161426c800d011e00a4154829f054a203c6e9921f009a371404d8137013b03f41a380ab03920594314408f8102032c26c858501be023c24d806f0ac20b2c29a85490db2000404e80d72362049c13e821481af10348a48214813b001c8508215024e44bc0f881ce811f003404080cb01be0b2c166808e8137049c3d781ce811f032c0b186d90b1e13642c285350a7e152433790f3081e00d409b800721420004047823f13fd023e2078007214203bc68f914508e615ac2328097011e291425e833c812f057c04b8f1b04aa3e9204bc4332715023e20a808f1a46095c794408f84a609446ae408b88ae28d4514400d8102032c26c858501be0b2c16685b50b6219644078dd3001a487c2fa8085019617c482e84070bce17d42d881c50476074403a87af271e347c4f989f5140627c44fe903313ed02161b893a48107076415a40818a9a008a037c55b1cad01a638391d0802b01aca26801480871ae4073400f80ae0ee4007800500460004337806900863e0c078840d0385010e3378005077a3abc7c6842d086210d47be8f891a86114c094812f22ce370c7b78043226a383c2c58f1480d31b64337800f000a3e6202bc00f000a014601680458e1e5152018c3f70821003e0168001001e0ee434e902100b2011425e9069097a00c41594045897a016416682bb006308a441d932c801f008c000800f00620ba420881d9053500c6337802d0e1e3be4089802f86d2076417b400f8cde00b4109802d0e1e12f480282cb02663be46bb800f06de020415a400f83b20b84310800e804f496c1e640238cde00bc00080310046009c1dc93250d3a49ac10482cd01e2))) (q (q (ReplayFast.packedGroup 6 0x18a053c0bd014e1c3405d853f0126197a05ec26f014f018c05d82f50202029c0aa810f04ba1a3499d874d048240a405e8039295902f692d809a8177152c05d870901861c3499280bd01360324318837e8193005c12040c38e1a097205ec70d002e09041db92bd04ba41244169029265a0922030c3af20be0e341d783c9000201841de854b01290186000825903ba018205dc00100fe0962041c50d0a96032c05e8b8317022c3c28680bb03ae49245a084910ea21f4c3a98745019215dc0fd930b159a03bc909868f010651cc04d8191170902f62a580cb0a7e0ebc1de80bd07ea0d5c1978b9e817b14fc9248b4d060e2d0205dc0011389004e11789988023107c2de85bb2142004400986b68167065c23d819f033502ae1a98b36813b03a400e805702e231c46bd8045808a0ccc0ae83c0808b0554022409b80020f3c4df809b03ae152c51b409b81362d841e7809d0a1a2dca04ec09b16c20f3c137853f16720b1c5b6409b8156026c9cb8b728137026c04e8ac6815707744df409d937e0f3c2868b612492152c59c8a37018e0a0a04dc9bf079e0ddc2a88b6a80c7000412c4061800a51240534053800a31c2027c0c5003900a62628ee2802f018400e912100a60af402782df0726018c00b83b500524c940a282b9265220fc3888281057a0ae499488430e4a1e0c41f902d0d720ed41718479058612949fd80a1045a1744384862301b2201c81f86930bd1018e0298061003a448415e83b500524c940a2831d08f2196c26293fb01424cb42e888430e4a129425784190461014e2a68053009e093c0148061264a05141dc866f01e2138c11f405380c20074890802900a64aac337847f2726138c26286d908a2359c12b8ff680a700a40309325028a0074890839f222e138c02c85c70cde13147d88f5d049a046c99693eb079d013e9ec8059265a0ee441f902d10861e0c392804f2042014c367802880a7018400e8053005201849928145003a01641da870900420b0c20b806308fa15341e74063805201849928145003a0bc41de81950d72089c116903f0cde3f0423e80a106c220243fa405381e60162027c061003a0084142402980fe4c6400ec029009e101400e8053073e4c94890911707ca0ab402c86b92652089c42180ab0f060802029c01d009e101401483eb00a60cd4a1288470e520872029c3fd07d60eac1c6932d107e211c3a7902d0e520f141a782ad04164ecc1e1857b00a60a4438086ab07d2523495484b307c9014e1c693b9259e1a3c31d878f1e5e05348eb84f6803b013c2028297003a0fac638838d06a241841f5401d852e013c20280290772007419a83fd27ba171c1568353044e19bc7a8401d809e101414b8155069a0bc400e86050362033a00ec029009e101414b815505e20ee40769479003a0ab40b880590b8e19bc1138e04809f00a404e83eb009e080c19a83af00a60a5c04d83f507d1014e04e83eb009e00a41d783fd265a210c81e92ab0f061564077938d0586116c337829304f208941f48f2b00c5013e04e83eb005202cc0299425107e151c816804e81670a4404e83eb00520a5c63883f7066a078c34786af2712055c1e1409d80520e7c98891f505220e6c2c083bb00b24ddc99683e9107e1d3c81686e7259e1a3c31d81e3066a013c04e8547052d02760aa81c726f615a2014c3fd0052027414882f3072e09ec1c283eb27aa40e4a088c70813b0bcc09f83fc80530bcc2028029077202cc8f2809c81671c2404ed25f052100a620283eb07560bcc01481ed287d00a620282f3013a00a463882f300520fac1d9928f284a0fa441f902d20920a441d286ab087e18ec83c84bd0a9a0962014c3970051027620282f3072e0274014c3b926220a44810858100520162055c3b5040a1c1204ed0b507d5026e14e870126a20fac19a83c3012315ec191408f87260e3418c40578202015a044c0f304c1015e064805705d5020e84082f880e70d6403d838280bf05540638de92326361202dc6050799003e00782e880af031c06883e880a3090c316404d86a20d5c1ef404582ae0c9a019c1d705f500be0eb82e08053192c33586e880330c641d082c706d1003e00283eb25620982002c005003200a401782e90c960e64130802d008a003c01982d2800b00a4002813f005e09ac04084108067028c0664005805e0fe40148005006202041f94005805200bc1fc9049106e1c9c002841302220fcc2f08033072900c62c0805a800b00a4018864b00ae001400c81e700be0134130831904f616040aa810501760ad405f8051001d013632581d90099017e1cc83f306660dbc1d681e080630064017802906aa0ba40f3803080af001400c802f005a109c331870f1f2500be001802e80a3135c389404d8b020e3c37480c11072055439490b901ed00ce2a1800e805300a4017c01900a100a6016801906d20ebc00182ed07160fc401483c707021e84075835101020bda014c02d07e2001400c836900060bb41c58111005e4f5200cc02d003200a41e3803300060b3c02c82ed05660c943c1884324b500ce0078033014600640168029078e496c41f87870772408418a839302da07f422481f2806700b400c8029078e0ecc92d88430f060acc20b866f07e2171c9f48056805300b41dc8029204200642a982ed072e4abc007803301461d540b6862b22fe) (ReplayFast.packedGroup 6 0xeec02780a3030a005c0e680ef070a02ac1c8933b05c902ae2bd80ab275e0bb2055d33b058e0d52051c00501a61c2405580a3025a0bda051c00501a61c2405180ab809e01141c8868d0e9a40a407f40a3803a01841c982c726be1d34814932d07e1025604a80aa813f3dac69c80f51ed902362c2880e8103000c09d407799d238540738e1280d3032c0d481a51ab638a401e94be80ab04bc7eb40499a1e03dc68a40438092010c07c80f71a9901267ce8d4b00023eb2021cd4701ba3e7a011ce7901f239c200dc01b01be03b46ac401b9ac203e47e64003800a044433780810006008c002853f1dc6023402480d48007001400d8023200a1c1c06c83ad000614d42a486d90d9e400c9238043077644bc07881270209010e3b5864b141e010c50340499f6201540cf81a5013239ec86c8e32804700142c7812b03a60eec26c84db004646c43378133003614d48db869f0196076468c8ed901ea039c7758ecd0a7e520200dc0d9000a163c0468003009212c426c812b236244c40e9837d07520eec04f80690036028a034c58f0b0e1c1c03490910dee041c35180770d0d028e33c8811102640a43bf90890e2a09ec1cb822b05824c6c5b1409f8a6a001202acee30352359a024c08d0cde0354002858f0a7e012404f8127014609b41338099236244c40e990d906f20c440a08e391c6603ac2068e2c809300142a4808d0cde001400182450046015429a804880ab02340bb858101f60792024cad3141203ec04d80550091006e0468003003605da09bc371217904c609881371d96037c76b413781ee03ac763413582aa0182048c54d019d01367d68f9d01c63e8a016c0e31a9100660168019009a0244072c1d70251024602282fb07820ccc17b83b30b020e4c16e82890d2e48c41a5882d106620dc17087950f121c9c13c8309038e07f419580bf08220e7c072404d805a01341e08333058e0bda026c04d00c204a2026c02d009a0b1c1e3839306c901361c883bf064e50bc2f7401980a60064026813501220e441df832707560f62048c0910e3a0f7a048c30d078e0eac048413585f60f04199842505ed00b6016801d00fe1c24047805302e20114016801d00fe1c2409a901d06dd04d6016801d00fe1c2408d8dea82633b5476480e31dc104be6b580e71fd104b602782c7066504a6002801c823f049408f93f6824b048c208812505ee437499683f2824b00b4087801c8247032c091829d05ed048e04686e30772048c810801d00b203cc092412385fe007419983f3265a03cc41f8843205a1c949188123019d047e08f812d05fd049600e82f7270a1044996883f108640b43c1903f05861a3c094411f824a0234286811e824b0494386812d800a007423681250e120fcc002801d01e6131418180cb05ee0e6c2c0902f0c7618f49969039076a1a1432d80a1107e210c13f84650bfa1d3c8168725207e12bc347841902520ccc91881f5078205448eb946482530ee40f182fb27ba089c1704125824a02342a480d2824b026c8db80fb024a023438684e30cde3f92092d1b7013619bc7f941238a860f02090c33106c5046e02683cd069a0c6208bc2fd1c6902ae04580ab14fe0d3453a40ab946a02aa08ac1151a1e34540718d10807700ec01f8446822b045476580e71dad045607a80011d8d001e003840e822746ac13e81388223152407d4049809211ac68c81a11c9504166b38ff701ea3f92036c69700d9010e04d80428207183ca4d40ffa65a0e5207ec0eb01c63f52000c43b000103ee25e800081f310e400040f7886e000207ac435000103b6219800081d710c400040e7885e0002071c42d0001037e215800081bb10f400040b58d4e02d200ac3bb0029025e0da809681b714a40a4408d811a001206cc1ff0009035e9248020812b0d6c1ab835114e5022e22b808b13ed0136026809481ab0b4c00182d881a701fc00e40d1897e0002067c4a50001033681581188193000402b810101d2198c21384e509a23692061cf8d1f1219d47c840bda1b64f9a05cc4c7000100860168020813710540004061818602f405c809b076a0e7c03040c38172075c06283b307bd02f60eb80c506aa026c03f933b01771c2418a40b983ae031405c8315021e026a05cc1d7018a065407b80c528620cfc08084c50e0603cc9fd85f323ba20fc31d80bf08ca1d3ca3280450d19029e99d83548137075c0628319011e407204ac2fb06920cca02dc31900b60dd2049c463042a0002010c01d018a008427c83da810751c408b4021874a1b7401083bb05324aac05c947101fd018e02c93d8804314ec00e807f028a031498881f90d7200842e286cf00fd008600e82d700420b62030c05923e90006049806300c20d742a5806300c2029c5c28b83147e00049b0809a800302f40308063147e000404a835d0b1e2e0c2bd89c5077644bc07780bb1712161c041805d0b522b3425888248177018c0308b8302ae029c5c28001138a19a49c4933b16821a3c05d40bd80c601845c18a3f02ae029c0008095170a139c4e2835d0e0e1b542648b890136133c99d8b410177078c56640a780c6018429a835c81270184031853f06b9018e05d80a700c6000405e850d023e02ec137853f0126030c5288a4b0a1228aa061c0a70a7e09bc05e850d023e075c4e989d90cd226ca05ec535014e02ec031c2f503ae)) (q (ReplayFast.packedGroup 6 0x2d60d28cee815b38c40d28fac811f0d1c04740aba60600f41dd818908bd027604e80ab01ee037c7f640ab9f9603ac7ed40a79ef23dec0758f768143028471840a59a0233fc07b8d0281473dfc0718f78813b3fe407e8fe680e301cc038827d09f61472034c0cb034a027403440a19c5202760718e22812b000c22781d5027102468da83b7204d02363668116800b0234002408f817a0012045d09300090226137800480df01bc00240878aae0012041c1c5000901d603a800480ff4fdc002407ba64e001203cd12f000901ce8d8800480db44c4002406b8b420012031c59f000901862c7800480bf16a4002405d8b4e001202dc5a3000901662c28004803f152c002400d800a18442c28087001a007a027c0050a92001429a800501961364001811300b6013c69f8f7f01ea016202dc0050a92001402a804f0196136400180352356016430d8f7f01c63de42c7800f00b619bc061405b837e487202cc005009e032c26c80031f0a1b640b140578a7e001202ac5350009013e088800480731c3400240338a920012017c0050a9200d2014c0930db2006a013c4df000900867378e7501c639e200ec0950115006606880b90039005e35f9210800b00140944015a902003e0018041009d00160078055002a049401082f1000a006200ac05d001e005c010807f0202005402c802f264a05140139385005100be087800e802b003c03f8709002a00bc03c810101de0424a23810a805f0404007802900fe1cac1e3932524b605144218725012100a6007801700420bc4177925b107e40b42a381da802b00540078017004201fc0809325028a00a401782ed03ee0bbc05686fd07661314a05884323ba18ec3a2846528ca02fc08c402f820200e439583c726521314066402980fe04040079325028a00bc00b802101de07340bc8029021a00cc02f906905dd00ce1c982dd02b61ae49948339107e0c7c81683f120920fe2014c07f0202003c9928145002e00840148ea31a1606cc35c8de90eba0c043638eb0805f0ee40074029878e4cec1774015801e005c213866300420404064805701d2366402c80291b164e4405285ad002a46bc175402780be0a54176400f80b6098402d807f001e00141e683b103be1314044866f0242009c11e80a10cb6417442184650c3608943638725016a088c257402180fe0084371870f00aa018c1f9806300aa00bc2089385004100be02a8063024a01ac03083b9000a117401993dd204203bc017853700b1018e035802100fe040400b8063270a001499282ef028a01b4421932880db1c94035806300fe0404992814501e60242035c02100b6015403f810106320ccc00b835520920014992882d07be1e6c0a2402180d6016c010836900aa0bdc00b93d900b24ac4176406b80b601fc05d831880c3016c03f80c5063202ec062805b063201541998017014d016e03f83bd0e1e00841de808f0c2d015603081d7018a0154035800500b501ae0eb80c500c201b40eb83cb0f4240a4030806a80db0654002811a80d7001401340618202034c384810100aa075c036806101a6051403585ef0e9a1d1c0628195026a37a40b88005051a459c0778543019d01b6030810101a601540a2806d0e1201aa036c05903ae018488d85ee80d7181402fc005078d01560eb8054804f50940134055800a065406280198a620062029cd13033e352a018d071018500a600182d48037006c02a401d803a00a44e3850d13c2014c065805f136a01ac4e092af00620f92035c05f136a014c0658029138e007428689e10a7e160c4ed405f803a00a413789c680a7007401489c700a609bc4da4053803a47cc4e08029138e4c941f2850d13c216041cd853f00da276a014c01d05b600a41dd805f138100a601489b506ae0e2400e858f03a205e40ec81ad00a500c633480528053007416d802903b20ebca14835106b627044c9830f0062266a02fc01d077a14fc29a89db26c201f2029c53f13b5013e023813a808b507c8a34039818e0072014c0d713c100561ee8005800a00a400a80530072017402294790a62047c1dd804f062a00741e9839f00be0bb201cc045005251e400a8053009e0c5400e853100b2017408f932d026a20fc3a7822105da0b2403982b2802b00a402280530a62020c00b8123000a007403085ef0e9a40a401c8029010601142988005003a014ca1880170246062c03085ef0e9a40a409a80c10c760274996807b01c202dc37e806b0d6a005203dc01d026a0af403d83591a72083c705409da65a09c2041c0530106001499d801c81070fe40228531005216040298005265a013c41f83550e9e477c02e811e802b08cc00a4029800a014c022801d03be19bc75782d726a21384014405d8a8e0112029c0450a8e0114298805301ca047a022c0a30106001400e83db009e05c402280d30e1e0eec04e805d05ae37a204ec005003a0f6c0278171008a034c38780cb013a01841d380ab0ab237ac0e9835701de18d41b140ab800a007406986d500c21c3c6f586fb06ae18ec130939106c5028e0c28083000a034c955870f01ae02aa041c005003a0eec05181d7255e047c00b903d2556158c06c82e722560e7410c82d52746020a06cc0a3000a00740eb92af023e4aac0c280ab803a034c23f866f28d205d40dd854d0d9e131427183450ffa3e22051c005003a) (ReplayFast.packedGroup 6 0x337800900aa001c05e807d0066026c02a8033000a001c007800d00ba000c000800a801f00bc05e8059081a01c2000cfeb00023f22005cff3001635da006c00700aa00cc00486090cde02f403e805d01363fca003c0070db2029c0024007800600cc0038093081a00cc02a8003000e024c13e8072800f00440078003006601540058007009a004c00f80550066000c005804d001e001c008800d013200740a1808e8027112c00e401180aa002c0048055003e0044027807c802300cc04d80fb0066003c0018007001a090c033804d00aa007c7f480a31efe1b54054847504ce0274012831d1e323cca007c00f00ca05e4039400f803e003c0198011009e34da008c00f000a000c004803300aa007c02b808b214201bc09886d5009e451c05780a9014206340a081dd0881003e001803300aa002c026819f02610016001803300aa007c0658005002a003c008805b0026002c02181a1033e01240294011805e00cc02a800500ae0184008401580661034002401380660154002882b089e007c02b805b283e025405a400f80aa003c01986090009003e00280030066015402b800f0046018c02d802f0021003e00280550015001600780330006009c36c801b001e007c06586d9004e00140198057016e011400c8180801f009c0018033026200cc0018027009a001400f80cb033e001e07d8020800b009c00f80cb000600cc02a800700ce003c82580af08ea112c69b803f0776005400e86d70da209b4002826500320d047998017007602340098d80803b02840d28130802f007c0658033034a1d8409840158066007c057800300ae013400b86d904da00140168f8a801f001c02a800f00c202aa007c00300660054007804c802f385c70980df1c2900560018033002a003c0984015803e032c0018033034a0284007c6d90175001e01980030051001636886d70356488412f81368007000c017805b00c60174019805500ae00141dd81d100f2001c05c84850181001e05e803300ae11fca4040058006018c05e803300aa007c02b8005002a5202002c01f0066000c05e8063001e015c08e8159000e14840048055000a005c23f800300ba00cc02a8057081e40ec0b986da802f074c039806d06f2021434f941d05a2007404f400f808200da002c00300ba00cc02b852100aa007c139800500e61a7c88c802a800b017405e803300ae4c2436d847f2075000e00f8055000a0184001800f002b1a7c23f81ce801f015c00f8055006600540028061001e000c01a80070a420024207903b243a102c2d88317006241c400b8db9010a0b5c06140178152005c00e816904e500c62da80610912147c2799469039d005603080350a42012c2858717081e48742da8015028e122200ac059101e01d4a468170800b000c01980570009003e01980570db202b48624005800a0eec23f8078800b48742058083010e0012001c0030066015c007921d002a00c4066400780aa015c01980068013002403f402d81a21102004c0090072007c02a811f0066015c016808902e2018403d83b90162017c1ea800300b200641b980af08ea121c93c826d02620134034803c805b007c00480390066015c0588089000605c405380b4801300e405e80b1005a0e7c00482d4805b00e48924009803e01fc02b808902e2015401980390012103405880bd023e014488c82630db600b481d847f00f500b60198115008e06940d1802d10e5014601c801f00ae0154017805b00c602f4013807b07724deca3483290ad649b40484027817a009a004c0bd00c6412c23a8009076e4bb2023c0b3081a01dc08a81a919e233ac0718cec805740ec36d40178192005c7d180dd1f49005e07a80ed1f59003602a8057002e029400680472329003605287af010200ac02b8097002e007c06281030a4202fc36a8317016a41d4838806b001a01444f9897713ee0e4c30b40c5870a00e48da806f016a0e7c02c83ec814f01640534017818a00e400b80d5018501ae07d806a816b032c00c806b818e02d200bc057018a01ac01a80a500563c1c1dd81d3066e147c8a28016818b029420687af017d03062b5868701b61b6a015c055018a030403786d5018a030403780a500ae148400f869f243a103c01c809720e20c5c00e802a818b029402b80590816007c34f40c18182029402b801f0d3e096a060c0a500ae011c8ad840f0b6a147c01a80610911020605287af00ae0204023840f0b6a147c8ad8035091201ac06040a5814a06dc20680cf0262442c050804f034a0132050c0c50141033e88080a5881a024a011c0a50046000406e8e6e805b00b46a340bf81a602fc06780ed1ae1034e7fd8fe901ea35aa067c0eb017d03266a58d4901d63532053c06100bd0136064804c814702f400180a3014e037c07b8f808193032406f80f71f49033605e800f081d03267cf80eb1f3502b602c805e807b02b401e8fad015a067c8938e78816b352c05a8d12818f031c70b81a91be1031e0d181a71d7502e602d80630816102400485b50b661acc05c4007a142107c2d88006818b031407580f71c41031671580df1c4902de05e80b6814702f400180a31f09030600190711f3102fe7f780dd1ac102e623780b8817b017405dc66f00063e6205cc02f0ad502de07d80031f15))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30136 : (runProg 6 (evenMask 217) (s30136,get4 s30136 0) p30136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h56 h63 h64 h79 h80 h87 h92 h103 h108 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R Z7811 u64 64),(R u1 Z3 1)⟩,⟨Z897,Z4947,Z897,Z897⟩,⟨Z1754,Z6184,Z1754,Z1754⟩,⟨(R u49 Z2590 49),Z7212,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z161,Z4075,Z161,Z161⟩,⟨(R u29 Z1057 29),Z5353,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1948,(R (R Z6492 u24 24) u64 64),Z1948,Z1948⟩,⟨(R u49 Z2901 49),(R (R Z7394 u55 55) u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z353,(R Z4416 u87 87),Z353,Z353⟩,⟨Z1323,(R Z5521 u87 87),Z1323,Z1323⟩,⟨(R Z2159 u44 44),Z6771,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7489 u24 24),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z541,Z4740,Z541,Z541⟩,⟨(R u93 Z1495 93),Z5708,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6909,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3538,(R Z7654 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,(R Z4973 u87 87),Z933,Z933⟩,⟨(R Z1813 u103 103),Z6264,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2647 56),Z7248,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z185,Z4104,Z185,Z185⟩,⟨Z1125,Z5385,Z1125,Z1125⟩,⟨Z1975,Z6564,Z1975,Z1975⟩,⟨(R Z2972 u60 60),(R (R Z7422 u64 64) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z380,Z4495,Z380,Z380⟩,⟨Z1363,(R Z5549 u87 87),Z1363,Z1363⟩,⟨(R u108 Z2220 108),(R Z6795 u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3331,(R (R Z7518 u55 55) u92 92),Z3331,Z3331⟩⟩,⟨⟨Z573,(R Z4813 u87 87),Z573,Z573⟩,⟨(R u93 Z1530 93),Z5759,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u108 Z2467 108),Z6999,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3614,(R (R Z7693 u55 55) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z988 u87 87),Z5003,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1845,(R Z6344 u80 80),Z1845,Z1845⟩,⟨(R u56 Z2738 56),(R Z7291 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u14 Z249 14),Z4290,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1170 u24 24) u55 55),Z5438,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6660 u55 55),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3034 124),(R (R (R Z7440 u55 55) u80 80) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4548,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5598,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2281 108),(R Z6823 u24 24),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3392,(R Z7572 u24 24),Z3392,Z3392⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),Z4840,(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨Z1618,(R Z5984 u24 24),Z1618,Z1618⟩,⟨(R u113 Z2514 113),Z7082,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,(R (R Z7728 u55 55) u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1021,Z5045,Z1021,Z1021⟩,⟨(R u108 Z1864 108),Z6420,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2783 u120 120),(R Z7341 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z292,Z4344,Z292,Z292⟩,⟨(R u29 Z1261 29),Z5476,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6746,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7462 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z488,Z4651,Z488,Z488⟩,⟨(R Z1439 u60 60),Z5653,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2319 109),(R Z6855 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,(R Z7623 u55 55),Z3491,Z3491⟩⟩,⟨⟨(R u14 Z793 14),Z4874,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6072,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7173 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3737,Z7770,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R (R Z7839 u55 55) u64 64),(R u65 Z20 65)⟩,⟨Z908,Z4955,Z908,Z908⟩,⟨Z1759,Z6204,Z1759,Z1759⟩,⟨(R u113 Z2604 113),(R Z7226 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z165,Z4082,Z165,Z165⟩,⟨(R Z1091 u87 87),Z5358,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1957,(R Z6512 u92 92),Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R Z7402 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z358,Z4430,Z358,Z358⟩,⟨Z1332,(R Z5526 u87 87),Z1332,Z1332⟩,⟨(R u108 Z2178 108),(R Z6780 u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3303 124),Z7496,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4745,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1501 29),Z5715,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z6940 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3566,(R (R Z7663 u24 24) u55 55),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z4980,Z943,Z943⟩,⟨Z1818,(R Z6292 u64 64),Z1818,Z1818⟩,⟨(R u124 Z2669 124),Z7257,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z189,Z4256,Z189,Z189⟩,⟨Z1134,Z5403,Z1134,Z1134⟩,⟨(R u39 Z1984 39),Z6584,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2984 124),(R (R Z7426 u24 24) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨Z1374,(R Z5557 u87 87),Z1374,Z1374⟩,⟨Z2231,(R Z6802 u55 55),Z2231,Z2231⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨Z582,(R Z4820 u87 87),Z582,Z582⟩,⟨Z1553,Z5796,Z1553,Z1553⟩,⟨(R Z2485 u80 80),(R Z7015 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,(R Z7702 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z993,Z5010,Z993,Z993⟩,⟨Z1851,Z6364,Z1851,Z1851⟩,⟨(R u56 Z2748 56),(R Z7301 u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4296,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1238,Z5447,Z1238,Z1238⟩,⟨(R u56 Z2044 56),(R Z6676 u55 55),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3080 124),(R Z7445 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4564,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,Z5603,Z1414,Z1414⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6830 u92 92),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3427,(R Z7578 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z767 79),Z4852,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1630 u24 24) u64 64),Z6000,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3682,(R Z7737 u55 55),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,(R Z5327 u87 87),Z1028,Z1028⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6440,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7345 u92 92),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1286 93),Z5492,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),(R Z6753 u92 92),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7474 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4667,Z500,Z500⟩,⟨(R u29 Z1473 29),Z5661,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),Z6861,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,(R (R Z7633 u24 24) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z797,Z4889,Z797,Z797⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6092,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3756,(R Z7775 u64 64),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,Z4961,Z923,Z923⟩,⟨Z1763,Z6224,Z1763,Z1763⟩,⟨(R u113 Z2614 113),(R (R Z7237 u24 24) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z173,Z4088,Z173,Z173⟩,⟨Z1112,Z5367,Z1112,Z1112⟩,⟨Z1967,(R Z6528 u92 92),Z1967,Z1967⟩,⟨Z2952,(R Z7408 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z366,Z4446,Z366,Z366⟩,⟨(R Z1354 u92 92),(R Z5533 u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2203,(R Z6784 u80 80),Z2203,Z2203⟩,⟨Z3317,(R Z7503 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z557 79),Z4788,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1505 29),Z5723,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6950,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3582,(R (R Z7678 u24 24) u55 55),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1824,(R (R Z6308 u80 80) u92 92),Z1824,Z1824⟩,⟨(R u113 Z2708 113),Z7266,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z193,Z4266,Z193,Z193⟩,⟨Z1140,(R Z5420 u87 87),Z1140,Z1140⟩,⟨Z2030,(R Z6600 u64 64),Z2030,Z2030⟩,⟨Z2991,(R (R Z7431 u24 24) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z395,Z4527,Z395,Z395⟩,⟨Z1382,(R Z5572 u87 87),Z1382,Z1382⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6812,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3353,(R Z7538 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z590 u44 44),Z4827,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1564 29),Z5841,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),(R Z7030 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R (R Z7708 u55 55) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1003,Z5019,Z1003,Z1003⟩,⟨(R u108 Z1855 108),(R Z6388 u55 55),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2768,(R Z7309 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z267 14),Z4318,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1248 u87 87),Z5457,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u56 Z2049 56),(R Z6696 u55 55),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7451 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4582,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1419,Z5615,Z1419,Z1419⟩,⟨(R u45 Z2298 45),(R (R Z6835 u55 55) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3454,(R (R Z7584 u55 55) u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4859,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1647,Z6020,Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z7092,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3708,Z7743,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u92 92),(R Z5338 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1924,(R Z6456 u24 24),Z1924,Z1924⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z7356,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u39 Z307 39),(R Z4378 u87 87),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1307,(R Z5509 u87 87),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6758,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3199,(R (R Z7479 u55 55) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z508 u78 78),Z4702,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1484 93),Z5667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z6873 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3506,(R (R Z7640 u24 24) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4938 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6132,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z7194 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3761,(R Z7787 u55 55),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,(R Z4968 u87 87),Z927,Z927⟩,⟨(R u39 Z1783 39),Z6240,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2626,(R Z7243 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,⟨(R Z1118 u24 24),Z5376,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1971,Z6548,Z1971,Z1971⟩,⟨(R Z2968 u60 60),(R Z7413 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z376 u24 24),Z4470,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1358,(R Z5540 u87 87),Z1358,Z1358⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6789 u55 55) u80 80),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3325,(R Z7512 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z567,Z4800,Z567,Z567⟩,⟨(R u29 Z1509 29),Z5738,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),(R Z6977 u24 24),(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,⟨Z3594,(R (R (R Z7684 u24 24) u55 55) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u87 87),Z4993,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1831,(R Z6328 u80 80),Z1831,Z1831⟩,⟨Z2731,(R Z7279 u55 55),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4278,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1145,(R Z5426 u87 87),Z1145,Z1145⟩,⟨(R u39 Z2034 39),Z6620,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u63 Z3018 63),(R (R Z7435 u80 80) u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z404 u80 80),Z4534,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1386,Z5588,Z1386,Z1386⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6818 u24 24) u92 92),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3373,(R Z7556 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z606 108),Z4832,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5964,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2510 113),(R Z7068 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R (R Z7722 u64 64) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1014 u24 24),Z5036,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1860,(R Z6404 u24 24),Z1860,Z1860⟩,⟨Z2779,Z7318,Z2779,Z2779⟩⟩,⟨⟨Z283,Z4328,Z283,Z283⟩,⟨(R (R Z1252 u87 87) u120 120),Z5468,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2071,(R Z6712 u64 64),Z2071,Z2071⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7457 u55 55) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z475,Z4603,Z475,Z475⟩,⟨Z1427,Z5633,Z1427,Z1427⟩,⟨(R u109 Z2313 109),(R Z6847 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3470,(R Z7604 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u14 Z789 14),Z4866,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R (R Z1657 u80 80) u92 92),Z6040,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2528 49),(R (R Z7124 u55 55) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3721,(R Z7755 u55 55),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u87 87),Z141,Z141⟩,⟨Z1042,Z5343,Z1042,Z1042⟩,⟨Z1940,(R Z6476 u24 24),Z1940,Z1940⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),Z7371,(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R Z321 u15 15),(R Z4401 u87 87),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1315,(R Z5514 u87 87),Z1315,Z1315⟩,⟨Z2146,(R Z6763 u64 64),Z2146,Z2146⟩,⟨Z3208,(R (R (R Z7485 u55 55) u64 64) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z512,Z4736,Z512,Z512⟩,⟨(R u93 Z1489 93),Z5687,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6887,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3528,(R Z7644 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4942,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R Z6156 u55 55),Z1736,Z1736⟩,⟨(R u49 Z2577 49),(R Z7199 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3765,Z7805,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R Z7813 u55 55),(R u1 Z4 1)⟩,⟨Z905,Z4950,Z905,Z905⟩,⟨Z1755,(R Z6192 u92 92),Z1755,Z1755⟩,⟨(R u49 Z2591 49),(R Z7216 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z162,Z4078,Z162,Z162⟩,⟨Z1065,Z5354,Z1065,Z1065⟩,⟨Z1950,(R Z6496 u92 92),Z1950,Z1950⟩,⟨(R u49 Z2902 49),(R Z7398 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨Z1327,(R Z5522 u87 87),Z1327,Z1327⟩,⟨(R u108 Z2164 108),Z6773,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R Z7490 u92 92),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z543 79),Z4741,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1497 93),Z5710,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6921 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R (R Z7656 u24 24) u55 55),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R Z4974 u87 87),Z934,Z934⟩,⟨(R Z1814 u103 103),Z6272,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),Z7249,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z186,Z4114,Z186,Z186⟩,⟨Z1128,Z5388,Z1128,Z1128⟩,⟨Z1976,(R Z6568 u64 64),Z1976,Z1976⟩,⟨(R u124 Z2973 124),(R (R (R Z7423 u24 24) u80 80) u92 92),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z382,Z4496,Z382,Z382⟩,⟨Z1368,(R Z5552 u87 87),Z1368,Z1368⟩,⟨(R u108 Z2223 108),Z6797,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3333,(R Z7520 u92 92),Z3333,Z3333⟩⟩,⟨⟨Z576,(R Z4814 u87 87),Z576,Z576⟩,⟨(R u93 Z1531 93),Z5772,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2472 108),Z7004,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3615,(R Z7697 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,Z5005,Z989,Z989⟩,⟨(R u108 Z1846 108),(R (R Z6348 u64 64) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u56 Z2745 56),(R (R Z7296 u80 80) u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z255 14),Z4293,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5441,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R u39 Z2039 39),Z6664,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3035 124),(R (R Z7442 u80 80) u92 92),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5599,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6825 u24 24) u55 55),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3393,(R (R Z7574 u24 24) u55 55),Z3393,Z3393⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4844,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R Z1627 u24 24),(R Z5988 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2515 113),(R Z7083 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,(R (R (R Z7729 u55 55) u64 64) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1022,Z5049,Z1022,Z1022⟩,⟨Z1867,Z6428,Z1867,Z1867⟩,⟨(R Z2784 u120 120),(R (R Z7342 u24 24) u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4349,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1266 29),Z5479,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6748,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3158,(R (R Z7464 u55 55) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z489,Z4655,Z489,Z489⟩,⟨(R u29 Z1468 29),Z5654,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),Z6857,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,(R (R Z7629 u55 55) u64 64),Z3493,Z3493⟩⟩,⟨⟨Z794,Z4883,Z794,Z794⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7177 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3738,Z7771,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7845 u55 55) u64 64),(R u65 Z21 65)⟩,⟨Z920,Z4956,Z920,Z920⟩,⟨Z1760,Z6212,Z1760,Z1760⟩,⟨(R u113 Z2605 113),(R (R Z7227 u24 24) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z166,Z4083,Z166,Z166⟩,⟨Z1095,Z5361,Z1095,Z1095⟩,⟨Z1962,(R Z6516 u92 92),Z1962,Z1962⟩,⟨(R u113 Z2939 113),(R Z7405 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,Z4436,Z360,Z360⟩,⟨Z1341,(R Z5527 u87 87),Z1341,Z1341⟩,⟨Z2182,(R (R Z6781 u24 24) u80 80),Z2182,Z2182⟩,⟨Z3306,(R Z7497 u55 55),Z3306,Z3306⟩⟩,⟨⟨(R u79 Z551 79),Z4746,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1502 29),Z5718,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z6941 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3572,(R (R Z7666 u24 24) u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z953,Z4981,Z953,Z953⟩,⟨Z1819,(R Z6296 u80 80),Z1819,Z1819⟩,⟨(R u124 Z2674 124),Z7259,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z190,(R Z4258 u87 87),Z190,Z190⟩,⟨Z1136,Z5410,Z1136,Z1136⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6588 u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨(R u124 Z2985 124),(R (R Z7428 u24 24) u80 80),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z389,Z4518,Z389,Z389⟩,⟨Z1375,(R Z5566 u87 87),Z1375,Z1375⟩,⟨Z2235,(R Z6805 u64 64),Z2235,Z2235⟩,⟨Z3341,Z7534,Z3341,Z3341⟩⟩,⟨⟨(R Z587 u44 44),(R Z4821 u87 87),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1554 29),Z5800,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),Z7022,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3620,(R Z7703 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3946,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z5014,Z997,Z997⟩,⟨(R u108 Z1852 108),Z6368,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u56 Z2749 56),(R (R Z7303 u55 55) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z263,Z4306,Z263,Z263⟩,⟨Z1239,Z5449,Z1239,Z1239⟩,⟨Z2045,Z6680,Z2045,Z2045⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7447 u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z455 u77 77),Z4567,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1415,Z5608,Z1415,Z1415⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6831 u92 92),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3434,(R Z7579 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z770 79),Z4853,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨(R (R Z1631 u24 24) u64 64),Z6008,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z7089,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3684,Z7738,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4030,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R Z5328 u87 87),Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z6444,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7349 u55 55) u92 92),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z298 u78 78),Z4362,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),Z5494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2090 45),Z6754,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3183 u61 61),(R (R Z7475 u55 55) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z501,Z4668,Z501,Z501⟩,⟨(R u29 Z1474 29),Z5663,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6862 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3500,(R (R Z7634 u24 24) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z802 u15 15),Z4892,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z7191 u80 80) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3758,(R Z7783 u55 55),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4964,Z924,Z924⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7238 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z175,Z4094,Z175,Z175⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1968,(R (R Z6532 u64 64) u92 92),Z1968,Z1968⟩,⟨Z2953,(R (R Z7410 u64 64) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z368,Z4450,Z368,Z368⟩,⟨(R Z1355 u92 92),(R Z5535 u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2209,(R Z6785 u80 80),Z2209,Z2209⟩,⟨Z3318,(R Z7506 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z562,Z4790,Z562,Z562⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5732,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2435,Z6954,Z2435,Z2435⟩,⟨Z3585,(R (R Z7681 u24 24) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z4989,Z970,Z970⟩,⟨Z1825,(R Z6312 u80 80),Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z7268 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4270,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,(R Z5422 u87 87),Z1142,Z1142⟩,⟨(R u39 Z2031 39),Z6608,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2997,(R (R Z7432 u24 24) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z398,Z4528,Z398,Z398⟩,⟨Z1383,(R Z5575 u87 87),Z1383,Z1383⟩,⟨(R u108 Z2272 108),Z6813,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3355,(R Z7542 u55 55),Z3355,Z3355⟩⟩,⟨⟨Z593,Z4828,Z593,Z593⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5845,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2507 113),(R (R Z7033 u55 55) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R (R Z7711 u64 64) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,Z5022,Z1004,Z1004⟩,⟨Z1857,Z6392,Z1857,Z1857⟩,⟨Z2769,Z7310,Z2769,Z2769⟩⟩,⟨⟨Z270,Z4320,Z270,Z270⟩,⟨(R (R Z1249 u87 87) u120 120),Z5458,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2050 56),(R (R Z6700 u55 55) u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3089 124),(R (R Z7452 u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u14 Z470 14),Z4584,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1421,Z5620,Z1421,Z1421⟩,⟨(R u45 Z2299 45),(R Z6836 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3455,(R Z7585 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4861,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R (R Z1653 u80 80) u92 92),Z6024,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z7093,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R Z7744 u55 55),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1039 u92 92),Z5340,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1934,(R Z6460 u24 24),Z1934,Z1934⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z7358 u55 55),(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4380 u87 87),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1309,(R Z5510 u87 87),Z1309,Z1309⟩,⟨Z2133,Z6759,Z2133,Z2133⟩,⟨Z3205,(R (R Z7482 u64 64) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z509,Z4703,Z509,Z509⟩,⟨(R u93 Z1485 93),Z5670,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R Z6874 u55 55),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3510,(R (R Z7641 u24 24) u92 92),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4939,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z6136,Z1729,Z1729⟩,⟨(R u113 Z2557 113),(R Z7196 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3762,(R (R Z7793 u55 55) u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3843,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R Z4969 u87 87),Z930,Z930⟩,⟨(R u39 Z1784 39),Z6244,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨Z2628,(R (R Z7244 u55 55) u92 92),Z2628,Z2628⟩⟩,⟨⟨Z181,Z4101,Z181,Z181⟩,⟨(R Z1119 u24 24),Z5377,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1972,Z6552,Z1972,Z1972⟩,⟨(R Z2969 u60 60),(R Z7415 u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z377 u24 24),Z4472,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1359 u92 92),(R Z5542 u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6790 u80 80),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3326,(R Z7513 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z568,Z4804,Z568,Z568⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5741,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R (R Z2459 u47 47) u64 64),(R (R Z6978 u24 24) u55 55),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩,⟨Z3595,(R Z7688 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u87 87),Z4997,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1834,(R Z6332 u80 80),Z1834,Z1834⟩,⟨Z2734,(R Z7286 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4280,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,(R Z5429 u87 87),Z1146,Z1146⟩,⟨(R u39 Z2035 39),Z6624,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3023 u60 60),(R (R Z7436 u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4535,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1403,Z5591,Z1403,Z1403⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6819 u24 24),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3375,(R Z7560 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4833,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5972 u80 80),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2511 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,(R (R Z7723 u55 55) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z5037,Z1016,Z1016⟩,⟨(R u108 Z1861 108),(R Z6408 u92 92),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2780,(R Z7320 u24 24),Z2780,Z2780⟩⟩,⟨⟨Z285,Z4332,Z285,Z285⟩,⟨Z1254,Z5471,Z1254,Z1254⟩,⟨Z2074,Z6714,Z2074,Z2074⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7458 u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u14 Z476 14),Z4604,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1430,Z5638,Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z6848,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z790 14),Z4869,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R (R Z1658 u80 80) u92 92),Z6052,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),Z7150,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3722,Z7756,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z158,(R Z4068 u87 87),Z158,Z158⟩,⟨(R u29 Z1044 29),Z5345,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z6480 u24 24) u55 55),Z1943,Z1943⟩,⟨(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R Z7373 u55 55),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4403 u87 87),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1316,(R Z5515 u87 87),Z1316,Z1316⟩,⟨Z2154,(R Z6764 u80 80),Z2154,Z2154⟩,⟨Z3209,(R Z7486 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z522,(R Z4737 u87 87),Z522,Z522⟩,⟨(R u93 Z1490 93),Z5688,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6902 u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3531,(R Z7646 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4943,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,Z6172,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z7201 u64 64) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,(R Z7807 u64 64),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R (R Z7814 u55 55) u64 64),(R u1 Z18 1)⟩,⟨Z906,(R Z4952 u87 87),Z906,Z906⟩,⟨Z1756,Z6196,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R Z7223 u55 55),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z163,Z4079,Z163,Z163⟩,⟨(R u93 Z1076 93),Z5356,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1951,(R Z6500 u92 92),Z1951,Z1951⟩,⟨(R u113 Z2921 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z355,Z4423,Z355,Z355⟩,⟨Z1328,(R Z5523 u87 87),Z1328,Z1328⟩,⟨(R u108 Z2176 108),(R Z6775 u55 55),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7492,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4742,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5711,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2357 109),(R (R Z6934 u24 24) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3542,(R Z7661 u24 24),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z936,(R Z4977 u87 87),Z936,Z936⟩,⟨Z1815,(R Z6280 u55 55),Z1815,Z1815⟩,⟨(R u124 Z2662 124),Z7251,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z187,Z4116,Z187,Z187⟩,⟨Z1132,Z5398,Z1132,Z1132⟩,⟨(R u39 Z1978 39),Z6572,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2976 124),(R (R Z7424 u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z383,Z4506,Z383,Z383⟩,⟨Z1369,(R Z5553 u87 87),Z1369,Z1369⟩,⟨(R u108 Z2224 108),Z6800,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3335,(R (R Z7521 u64 64) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z577,(R Z4815 u87 87),Z577,Z577⟩,⟨(R u93 Z1533 93),Z5774,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u108 Z2473 108),Z7011,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3617,(R Z7699 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z991,Z5006,Z991,Z991⟩,⟨Z1848,Z6352,Z1848,Z1848⟩,⟨(R u56 Z2746 56),(R Z7297 u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u14 Z258 14),Z4294,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5443,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6668,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R Z3051 u127 127),(R (R (R Z7443 u64 64) u80 80) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4562,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),Z5601,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u108 Z2283 108),(R (R Z6828 u24 24) u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3395,(R Z7576 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4849,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5992,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7084 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3677,(R Z7730 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,Z5317,Z1025,Z1025⟩,⟨Z1871,Z6432,Z1871,Z1871⟩,⟨Z2785,(R Z7343 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R Z295 u78 78),Z4350,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1267 29),Z5488,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2082 u120 120),(R Z6749 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7465 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨(R u29 Z1469 29),Z5656,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R Z7631 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z795,Z4884,Z795,Z795⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7188 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3739,(R Z7772 u55 55),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4957,Z921,Z921⟩,⟨Z1761,Z6216,Z1761,Z1761⟩,⟨(R u113 Z2612 113),(R Z7233 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z167,Z4084,Z167,Z167⟩,⟨Z1101,Z5363,Z1101,Z1101⟩,⟨Z1963,(R (R Z6520 u55 55) u92 92),Z1963,Z1963⟩,⟨Z2942,(R Z7406 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z362,Z4442,Z362,Z362⟩,⟨Z1350,(R Z5530 u87 87),Z1350,Z1350⟩,⟨Z2187,(R (R Z6782 u80 80) u92 92),Z2187,Z2187⟩,⟨(R u124 Z3309 124),(R Z7500 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4749,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5719,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2363 109),(R (R Z6942 u55 55) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3575,(R (R Z7674 u24 24) u55 55),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4982,Z954,Z954⟩,⟨Z1821,(R Z6300 u80 80),Z1821,Z1821⟩,⟨(R Z2677 u120 120),(R Z7261 u55 55),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z191,(R Z4260 u87 87),Z191,Z191⟩,⟨Z1137,(R Z5418 u87 87),Z1137,Z1137⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),Z6592,(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨(R u124 Z2987 124),(R (R Z7429 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z391,Z4520,Z391,Z391⟩,⟨Z1380,(R Z5567 u87 87),Z1380,Z1380⟩,⟨Z2241,(R Z6806 u24 24),Z2241,Z2241⟩,⟨Z3351,(R Z7535 u55 55),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u44 44),(R Z4824 u87 87),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u29 Z1555 29),Z5805,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),(R Z7023 u55 55),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3632,(R Z7706 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z5015,Z998,Z998⟩,⟨(R u108 Z1853 108),Z6380,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u56 Z2750 56),(R Z7304 u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u14 Z264 14),Z4308,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1241,Z5454,Z1241,Z1241⟩,⟨(R u56 Z2046 56),(R Z6688 u64 64),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3083 124),(R (R Z7449 u55 55) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨Z1416,Z5610,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z6833 u92 92),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3451,(R Z7582 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4854,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R (R Z1632 u24 24) u64 64),Z6012,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z7090,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3686,(R Z7740 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,(R Z5333 u87 87),Z1034,Z1034⟩,⟨(R u109 Z1906 109),(R Z6448 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7352 u64 64) u92 92),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4364,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1292 93),Z5497,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2095 45),Z6755,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3195,(R Z7476 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z506 u78 78),Z4676,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1477 29),Z5665,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,⟨Z3503,(R (R Z7637 u24 24) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z830,Z4896,Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6112 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7192 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3759,Z7784,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,(R Z4966 u87 87),Z925,Z925⟩,⟨(R u39 Z1770 39),(R Z6232 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2616 113),(R Z7239 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,Z4096,Z177,Z177⟩,⟨(R Z1116 u24 24),Z5373,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1969,Z6536,Z1969,Z1969⟩,⟨Z2964,(R (R Z7411 u24 24) u80 80),Z2964,Z2964⟩⟩,⟨⟨Z371,Z4452,Z371,Z371⟩,⟨(R Z1356 u92 92),(R Z5536 u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6787 u80 80),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3319,(R (R Z7508 u24 24) u55 55),Z3319,Z3319⟩⟩,⟨⟨Z565,Z4794,Z565,Z565⟩,⟨(R u29 Z1507 29),Z5733,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z6960 u92 92),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3589,(R (R Z7682 u24 24) u55 55),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z4991,Z971,Z971⟩,⟨Z1828,(R Z6316 u80 80),Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z7269,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4276,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1143,(R Z5424 u87 87),Z1143,Z1143⟩,⟨(R u39 Z2032 39),Z6612,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2999,(R (R (R Z7433 u24 24) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z400 u80 80),Z4532,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1384,(R Z5579 u87 87),Z1384,Z1384⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6814 u55 55),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z595 108),Z4829,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5855,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2508 113),Z7039,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7718 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3994 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,Z5024,Z1005,Z1005⟩,⟨(R u108 Z1858 108),Z6396,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2777,Z7311,Z2777,Z2777⟩⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨(R (R Z1250 u87 87) u120 120),Z5459,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2067,Z6704,Z2067,Z2067⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7453 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4596,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1424,Z5623,Z1424,Z1424⟩,⟨(R u45 Z2306 45),Z6840,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3456,(R (R Z7587 u64 64) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4862,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z6028 u64 64),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2525 49),(R Z7094 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3718,Z7745,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u92 92),Z5341,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1936,(R Z6464 u24 24),Z1936,Z1936⟩,⟨(R u56 Z2852 56),Z7362,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4384 u87 87),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1310,(R Z5511 u87 87),Z1310,Z1310⟩,⟨Z2136,(R Z6760 u55 55),Z2136,Z2136⟩,⟨Z3206,(R (R Z7483 u55 55) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R Z510 u78 78),Z4704,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),Z5674,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6878 u55 55),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3521,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z6140,Z1730,Z1730⟩,⟨(R u113 Z2558 113),(R Z7197 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3763,Z7803,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,(R Z4970 u87 87),Z931,Z931⟩,⟨Z1789,(R Z6248 u24 24),Z1789,Z1789⟩,⟨(R u56 Z2635 56),(R Z7246 u92 92),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z183,Z4102,Z183,Z183⟩,⟨(R Z1121 u24 24),Z5380,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1973,(R Z6556 u55 55),Z1973,Z1973⟩,⟨(R Z2970 u60 60),(R Z7417 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z378 u24 24),Z4476,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1360,(R Z5544 u87 87),Z1360,Z1360⟩,⟨(R u108 Z2217 108),(R (R Z6792 u64 64) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3327,(R Z7516 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z570,Z4807,Z570,Z570⟩,⟨(R u93 Z1527 93),Z5745,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z6988 u55 55) u92 92),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨Z3596,(R Z7689 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z985 u87 87),Z5000,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1837,(R (R Z6336 u55 55) u80 80),Z1837,Z1837⟩,⟨(R u56 Z2736 56),(R Z7287 u55 55),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z244 u77 77),Z4286,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1147,Z5433,Z1147,Z1147⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6628 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z3028 124),(R (R Z7438 u80 80) u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z406,Z4536,Z406,Z406⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨(R u108 Z2279 108),(R Z6820 u24 24),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3378,(R (R Z7563 u55 55) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u14 Z682 14),Z4838,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z7071 u80 80) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,(R (R Z7726 u64 64) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4006,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z5040,Z1018,Z1018⟩,⟨(R u108 Z1862 108),Z6412,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2781 u120 120),(R (R Z7332 u24 24) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z286,Z4334,Z286,Z286⟩,⟨(R u29 Z1255 29),Z5474,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6726,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7459 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),Z4614,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1435 u60 60),Z5641,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2316 109),Z6850,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3488,(R Z7608 u55 55),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z791 14),Z4870,(R u14 Z791 14),(R u14 Z791 14)⟩,⟨Z1659,(R Z6060 u92 92),Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z7166 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3733,(R Z7758 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,⟨(R u29 Z1051 29),Z5347,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1946,(R Z6484 u24 24),Z1946,Z1946⟩,⟨Z2893,(R Z7376 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z331 79),(R Z4404 u87 87),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1321,(R Z5516 u87 87),Z1321,Z1321⟩,⟨Z2156,(R Z6768 u92 92),Z2156,Z2156⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7487 u64 64) u80 80),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z533 u15 15),Z4738,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u93 Z1492 93),Z5693,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z6907,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3533,(R (R Z7648 u24 24) u55 55),Z3533,Z3533⟩⟩,⟨⟨Z883,Z4945,Z883,Z883⟩,⟨Z1749,(R Z6176 u80 80),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3769,(R Z7808 u55 55),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R Z7833 u55 55),(R u65 Z19 65)⟩,⟨Z907,Z4954,Z907,Z907⟩,⟨Z1757,Z6200,Z1757,Z1757⟩,⟨(R u113 Z2603 113),Z7224,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z164,Z4080,Z164,Z164⟩,⟨(R u93 Z1077 93),Z5357,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,(R Z6504 u92 92),Z1956,Z1956⟩,⟨(R u113 Z2927 113),(R (R Z7400 u80 80) u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,Z4426,Z357,Z357⟩,⟨Z1330,(R Z5525 u87 87),Z1330,Z1330⟩,⟨(R u108 Z2177 108),(R Z6779 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3302 124),Z7495,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4744,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z5712,Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R (R Z6935 u80 80) u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3564,(R Z7662 u24 24),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4979,Z941,Z941⟩,⟨(R Z1817 u103 103),Z6288,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2663 124),(R Z7253 u55 55),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z188,Z4254,Z188,Z188⟩,⟨Z1133,Z5401,Z1133,Z1133⟩,⟨(R u39 Z1981 39),Z6580,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z2983 124),(R (R Z7425 u24 24) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z385,Z4514,Z385,Z385⟩,⟨Z1370,(R Z5554 u87 87),Z1370,Z1370⟩,⟨(R u108 Z2225 108),Z6801,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3337,Z7522,Z3337,Z3337⟩⟩,⟨⟨Z579,(R Z4819 u87 87),Z579,Z579⟩,⟨(R u93 Z1535 93),Z5781,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2478 108),(R Z7012 u55 55),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3618,(R (R Z7701 u55 55) u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z992,Z5007,Z992,Z992⟩,⟨(R u108 Z1849 108),(R Z6360 u92 92),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u56 Z2747 56),(R Z7299 u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 Z261 14),Z4295,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1173 u24 24) u55 55),Z5444,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R u56 Z2042 56),(R Z6672 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3079 124),(R Z7444 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4563,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1411 u92 92),Z5602,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6829 u92 92),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3417,(R (R Z7577 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4850,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1629 u64 64),Z5996,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2517 113),Z7085,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3680,Z7733,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4022,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5322,Z1027,Z1027⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6436 u55 55),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2786 u120 120),(R Z7344 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z296,Z4351,Z296,Z296⟩,⟨(R u93 Z1281 93),Z5489,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6750,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7467 u64 64) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z499,Z4666,Z499,Z499⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z6859 u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R Z7632 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z796,Z4887,Z796,Z796⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6088 u55 55),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7189 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3741,Z7773,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨Z1762,(R Z6220 u55 55),Z1762,Z1762⟩,⟨(R u113 Z2613 113),(R (R Z7234 u24 24) u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z172,Z4086,Z172,Z172⟩,⟨Z1105,Z5366,Z1105,Z1105⟩,⟨Z1966,(R Z6524 u92 92),Z1966,Z1966⟩,⟨Z2946,(R (R Z7407 u55 55) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z364,Z4444,Z364,Z364⟩,⟨Z1353,(R Z5532 u87 87),Z1353,Z1353⟩,⟨Z2189,(R Z6783 u80 80),Z2189,Z2189⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7501 u24 24) u92 92),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4785 u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1504 29),Z5720,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6945 u64 64) u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3581,(R (R Z7677 u24 24) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z959,Z4985,Z959,Z959⟩,⟨Z1822,(R (R Z6304 u24 24) u80 80),Z1822,Z1822⟩,⟨(R (R Z2705 u55 55) u61 61),(R Z7264 u64 64),(R (R Z2705 u55 55) u61 61),(R (R Z2705 u55 55) u61 61)⟩⟩,⟨⟨Z192,Z4262,Z192,Z192⟩,⟨Z1139,(R Z5419 u87 87),Z1139,Z1139⟩,⟨(R (R (R u39 Z2002 39) u47 47) u55 55),Z6596,(R (R (R u39 Z2002 39) u47 47) u55 55),(R (R (R u39 Z2002 39) u47 47) u55 55)⟩,⟨(R u124 Z2988 124),(R (R (R Z7430 u24 24) u55 55) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z392,Z4526,Z392,Z392⟩,⟨Z1381,(R Z5570 u87 87),Z1381,Z1381⟩,⟨(R u108 Z2269 108),(R Z6807 u92 92),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3352,Z7536,Z3352,Z3352⟩⟩,⟨⟨(R Z589 u44 44),Z4826,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5809,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),(R Z7027 u55 55),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7707 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3976,Z88,Z88⟩,⟨Z999,Z5016,Z999,Z999⟩,⟨Z1854,Z6384,Z1854,Z1854⟩,⟨Z2754,Z7307,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z265 14),(R Z4314 u87 87),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1244,Z5455,Z1244,Z1244⟩,⟨(R u56 Z2047 56),(R Z6692 u55 55),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7450 u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u14 Z460 14),Z4572,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1418,Z5612,Z1418,Z1418⟩,⟨(R u108 Z2290 108),(R Z6834 u92 92),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3452,(R Z7583 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4857,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1641,(R Z6016 u55 55),Z1641,Z1641⟩,⟨Z2522,(R Z7091 u55 55),Z2522,Z2522⟩,⟨Z3707,Z7742,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u92 92),(R Z5335 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1920 u103 103),(R (R Z6452 u24 24) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),Z7354,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z300,(R Z4370 u87 87),Z300,Z300⟩,⟨(R u93 Z1293 93),Z5501,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6756,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3198,(R (R Z7478 u64 64) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R Z507 u78 78),Z4701,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5666,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2330 45),(R Z6870 u55 55),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3505,(R (R (R Z7639 u24 24) u55 55) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4937,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6120,Z1712,Z1712⟩,⟨(R u113 Z2555 113),(R Z7193 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3760,(R Z7786 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R Z4967 u87 87),Z926,Z926⟩,⟨(R u39 Z1782 39),(R Z6236 u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2617 113),(R Z7240 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,Z4098,Z178,Z178⟩,⟨(R Z1117 u24 24),Z5375,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1970,Z6540,Z1970,Z1970⟩,⟨Z2965,(R (R Z7412 u80 80) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),Z4462,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1357 u92 92),(R Z5537 u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6788 u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3320,(R (R Z7511 u24 24) u64 64),Z3320,Z3320⟩⟩,⟨⟨Z566,(R Z4799 u87 87),Z566,Z566⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5736,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2457 u44 44) u47 47),(R Z6970 u64 64),(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,⟨Z3591,(R (R Z7683 u24 24) u55 55),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z972,Z4992,Z972,Z972⟩,⟨Z1830,(R Z6320 u80 80),Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R Z7271 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4277,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R Z5425 u87 87),Z1144,Z1144⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6616 u55 55),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u63 Z3012 63),(R (R Z7434 u80 80) u92 92),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z401 u80 80),Z4533,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,Z5587,Z1385,Z1385⟩,⟨(R u108 Z2275 108),(R Z6817 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3372,(R Z7553 u55 55),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z600 108),Z4831,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1580 93),Z5956,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z7054,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R (R Z7719 u55 55) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3996 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,Z5027,Z1009,Z1009⟩,⟨(R u108 Z1859 108),(R Z6400 u64 64),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2778,Z7314,Z2778,Z2778⟩⟩,⟨⟨Z277,Z4326,Z277,Z277⟩,⟨(R (R Z1251 u87 87) u120 120),Z5464,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2069,(R Z6708 u64 64),Z2069,Z2069⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7455 u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4602,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1425,Z5632,Z1425,Z1425⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R Z6844 u55 55),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨Z3458,(R Z7601 u55 55),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z788 14),Z4863,(R u14 Z788 14),(R u14 Z788 14)⟩,⟨(R Z1656 u80 80),Z6032,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7103 u55 55),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3719,(R Z7747 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u92 92),Z5342,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1937,(R Z6472 u24 24),Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R Z7366 u55 55),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2862 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4396 u87 87),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1311,(R Z5512 u87 87),Z1311,Z1311⟩,⟨Z2145,Z6761,Z2145,Z2145⟩,⟨Z3207,(R (R Z7484 u55 55) u80 80),Z3207,Z3207⟩⟩,⟨⟨(R Z511 u78 78),Z4735,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),Z5675,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),(R (R Z6880 u55 55) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3527,(R Z7643 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4941,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,Z6152,Z1735,Z1735⟩,⟨Z2575,(R (R Z7198 u55 55) u80 80),Z2575,Z2575⟩,⟨Z3764,(R Z7804 u55 55),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z4972 u87 87),Z932,Z932⟩,⟨(R Z1812 u103 103),(R Z6252 u92 92),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2641 56),(R (R Z7247 u64 64) u92 92),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z184,Z4103,Z184,Z184⟩,⟨Z1122,Z5383,Z1122,Z1122⟩,⟨Z1974,Z6560,Z1974,Z1974⟩,⟨Z2971,(R (R Z7419 u55 55) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R Z379 u24 24),Z4494,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1362,(R Z5546 u87 87),Z1362,Z1362⟩,⟨(R u108 Z2219 108),Z6793,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3328,(R Z7517 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z571,Z4808,Z571,Z571⟩,⟨(R u93 Z1528 93),Z5754,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2466 108),Z6996,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3613,(R Z7691 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,Z5002,Z986,Z986⟩,⟨(R Z1844 u44 44),(R Z6340 u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2737 56),(R (R Z7289 u55 55) u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z247,Z4288,Z247,Z247⟩,⟨Z1160,Z5434,Z1160,Z1160⟩,⟨(R u39 Z2037 39),Z6656,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3029 124),(R (R Z7439 u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4546,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1407 u92 92),Z5596,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6821 u24 24),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3382,(R (R Z7567 u24 24) u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),Z4839,(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨Z1612,Z5980,Z1612,Z1612⟩,⟨(R u113 Z2513 113),(R (R Z7078 u55 55) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3656,(R (R Z7727 u55 55) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4008,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨Z1863,Z6416,Z1863,Z1863⟩,⟨(R Z2782 u120 120),(R (R Z7339 u24 24) u55 55),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z289,Z4336,Z289,Z289⟩,⟨(R u29 Z1260 29),Z5475,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6727 u55 55),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7460 u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z483,Z4616,Z483,Z483⟩,⟨(R Z1437 u60 60),Z5645,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2318 109),(R Z6852 u55 55),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,(R Z7622 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u14 Z792 14),Z4871,(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6068,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7169 u55 55) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3735,(R (R Z7765 u55 55) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,⟨(R u29 Z1056 29),Z5352,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1947,(R Z6488 u24 24),Z1947,Z1947⟩,⟨(R u49 Z2895 49),(R Z7384 u55 55),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4414 u87 87),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1322,(R Z5519 u87 87),Z1322,Z1322⟩,⟨(R Z2158 u44 44),Z6769,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z7488 u64 64) u80 80),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z539 79),Z4739,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1493 93),Z5700,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6908,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3536,(R Z7652 u24 24),Z3536,Z3536⟩⟩,⟨⟨Z894,Z4946,Z894,Z894⟩,⟨Z1750,Z6180,Z1750,Z1750⟩,⟨(R u49 Z2589 49),(R Z7211 u55 55),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3771,Z7809,Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30136 ok30136)
