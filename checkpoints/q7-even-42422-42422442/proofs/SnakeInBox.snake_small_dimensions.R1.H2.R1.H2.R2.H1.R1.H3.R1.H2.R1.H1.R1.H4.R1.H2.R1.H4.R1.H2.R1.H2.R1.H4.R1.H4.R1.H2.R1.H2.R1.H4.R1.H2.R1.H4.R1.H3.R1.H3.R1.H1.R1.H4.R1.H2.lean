import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134986279256350736) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 7896161319033439420456) (lf 1384489) (lf 1384489)) (node (lf 57730333810761) (lf 91269867634726) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943791) (lf 1099005860212703320) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004101) (lf 1135023662652096547) (lf 13490004101) (lf 13490004101)) (node (lf 3154485265) (lf 8264961095818015064110) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610181) (lf 1130538761970434152) (lf 64327403610181) (lf 64327403610181)) (lf 1693418338862694456)) (node (node (lf 9346855575561) (lf 7379562399781945344016) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 9298122883533751631926) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 1044909887320686600) (lf 6510321741) (lf 6510321741)) (lf 3440927)) (node (node (lf 1515657) (lf 8264961087021922041886) (lf 1515657) (lf 1515657)) (node (lf 4362592311) (lf 698140415009931276) (lf 4362592311) (lf 4362592311)) (node (lf 1876165) (lf 9076861016248450646038) (lf 1876165) (lf 1876165)) (lf 3211609))) (node (node (node (lf 872488965) (lf 963864884029186092) (lf 872488965) (lf 872488965)) (node (lf 15637881001) (lf 7084360466799689891884) (lf 15637881001) (lf 15637881001)) (node (lf 1925323) (lf 1044936279022436408) (lf 1925323) (lf 1925323)) (lf 16577880243)) (node (node (lf 1155085) (lf 7895918111459421437968) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 7896161322331974303790) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9335178535360133824700)) (node (node (lf 1543675923) (lf 8265096187314162008080) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974313) (lf 9298167925027583557696) (lf 101717107974313) (lf 101717107974313)) (node (lf 1826911) (lf 8560117989505461846028) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 10671546511) (lf 9298077834343338311710) (lf 10671546511) (lf 10671546511)) (node (lf 864796144030826654) (lf 1130538755796418572) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1908841) (lf 882806687403638840) (lf 1908841) (lf 1908841)) (lf 3260771))) (node (node (node (lf 1105927) (lf 1008905279020490804) (lf 1105927) (lf 1105927)) (node (lf 7315234859) (lf 7822284272944942678060) (lf 7315234859) (lf 7315234859)) (node (lf 112713566560397) (lf 1071964473856475204) (lf 112713566560397) (lf 112713566560397)) (lf 134705544077493)) (node (node (lf 112711552868493) (lf 6715389541134645952528) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573461) (lf 8265006135112823734324) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 8707502788712033533960) (lf 5973401685) (lf 5973401685)) (lf 3449251)) (node (node (lf 117110136283283) (lf 6420241643651337650206) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 9298167931624653324364) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 8560036925811680657422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506491)) (node (node (lf 15369347241) (lf 9297933724652820332584) (lf 15369347241) (lf 15369347241)) (node (lf 97926681079912863791333380) (lf 1130534357884059662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 9076843020541638803512) (lf 16040943819) (lf 16040943819)) (lf 3449251))) (node (node (node (lf 1122313) (lf 918844280247222339) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 8265105209906579554348) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 17181139024) (lf 53331750395977) (lf 53331750395977)) (lf 135805189939383)) (node (node (lf 9961448981879765196810) (lf 9297942718657935556624) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633159703) (lf 7527136373262611120182) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 828737103596027912) (lf 1810643) (lf 1810643)) (lf 3178773)) (node (node (lf 14429708439) (lf 7895990176750040891422) (lf 14429708439) (lf 14429708439)) (node (lf 4362575917) (lf 137997836746760) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 140747018534926) (lf 1876069) (lf 1876069)) (lf 3162443)) (node (node (lf 88859811084653856798556166) (lf 7896026211044618059816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1761481) (lf 1130511268676403222) (lf 1761481) (lf 1761481)) (node (lf 16980484301) (lf 140750642413636) (lf 16980484301) (lf 16980484301)) (lf 711647910458277904)))) (node (node (node (node (lf 155659) (lf 900806791725080606) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 9298122875837170237480) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098593321028) (lf 1130531060959739942) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 17248936169) (lf 1108015258624950360) (lf 17248936169) (lf 17248936169))) (node (node (lf 7379454313395251101828) (lf 1135024762163740739) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362444841) (lf 7896071250339426730030) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632900) (lf 1130537662727225452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056427)) (node (node (lf 44531361898505) (lf 8265006115321614434320) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 7896107289032050409536) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 140746615881736) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 1269899) (lf 7822284265248361283614) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 1130504670935449612) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 8560118003799113007142) (lf 7449927719) (lf 7449927719)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 819750793317302307) (lf 4630618117) (lf 4630618117)) (node (lf 3154485291) (lf 7896017206044386557996) (lf 3154485291) (lf 3154485291)) (node (lf 44535388921869) (lf 1130534360702631992) (lf 44535388921869) (lf 44535388921869)) (lf 8389566579)) (node (node (lf 3020038157) (lf 6420223621556246741008) (lf 3020038157) (lf 3020038157)) (node (lf 1089971177462849682) (lf 9298122879135705120814) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426781003799) (lf 8559919828922833928200) (lf 65426781003799) (lf 65426781003799)) (lf 210014103650366)) (node (node (lf 14161191059) (lf 9298167898639304491024) (lf 14161191059) (lf 14161191059)) (node (lf 12416639145) (lf 9298077857433082495048) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 882782498684698636) (lf 778327) (lf 778327)) (lf 3277107)) (node (node (lf 1581215) (lf 8265105202209998159902) (lf 1581215) (lf 1581215)) (node (lf 12953575609) (lf 747682759824424974) (lf 12953575609) (lf 12953575609)) (node (lf 15638257833) (lf 1153029269094957112) (lf 15638257833) (lf 15638257833)) (lf 3309929))) (node (node (node (lf 1543626759) (lf 1008906378532118582) (lf 1543626759) (lf 1543626759)) (node (lf 11611234445) (lf 7527172396562072010796) (lf 11611234445) (lf 11611234445)) (node (lf 1062970472097464516) (lf 1107993270875504708) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1103514964915290292)) (node (node (lf 7527046280383705464964) (lf 7822194185559232315408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 7896107282434980642868) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 1152999579059339272) (lf 53332287332425) (lf 53332287332425)) (lf 3178761)) (node (node (lf 117110136283269) (lf 7379472335485979164702) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 9298167937122211463254) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 8560117990604973473806) (lf 17248821469) (lf 17248821469)) (lf 3408193)) (node (node (lf 15369412781) (lf 7379481348182792060968) (lf 15369412781) (lf 15369412781)) (node (lf 125907840344261) (lf 747682760227078164) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429613) (lf 1153055657374416952) (lf 68726792429613) (lf 68726792429613)) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 1008916274136809539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 7084360467899201519662) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513254010118275088) (lf 138004547862616) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 135805122822326)) (node (node (lf 96216999387271) (lf 7527082309176361648144) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407757334) (lf 9298023804341949300790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827027) (lf 882780299124572168) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 100615985488019) (lf 7084360459103108497438) (lf 100615985488019) (lf 100615985488019)) (node (lf 499765) (lf 1130531058946473992) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 828743701202665492) (lf 7852630117) (lf 7852630117)) (lf 3178833)) (node (node (lf 96218610196615) (lf 7822284270745919422504) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430052487) (lf 1044920335768289302) (lf 14430052487) (lf 14430052487)) (node (lf 139104127590573) (lf 1153055658179723332) (lf 139104127590573) (lf 139104127590573)) (lf 810727102260609040)))) (node (node (node (node (lf 1106053) (lf 1008893184392585246) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 7084333445201925619756) (lf 7046897705) (lf 7046897705)) (node (lf 15638012041) (lf 1130537658029604902) (lf 15638012041) (lf 15638012041)) (node (lf 15973843176) (lf 9076861061328427384936) (lf 15973843176) (lf 15973843176))) (node (node (lf 2885804043) (lf 6346391609265000529936) (lf 2885804043) (lf 2885804043)) (node (lf 1369129474180087848) (lf 7822320302841473335342) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 117112149942421) (lf 1130537662861443182) (lf 117112149942421) (lf 117112149942421)) (lf 1711436585126035516)) (node (node (lf 5435957257) (lf 7896107262643771342864) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 7896125303430559924288) (lf 4362543159) (lf 4362543159)) (node (lf 1024093) (lf 1153056753664835592) (lf 1024093) (lf 1024093)) (lf 3309863)) (node (node (lf 156136825651212) (lf 7527172388865490616350) (lf 156136825651212) (lf 156136825651212)) (node (lf 516143) (lf 85221547114508) (lf 516143) (lf 516143)) (node (lf 1908967) (lf 1044926379995037734) (lf 1908967) (lf 1908967)) (lf 3375457))) (node (node (node (lf 1122437) (lf 1008901980485607470) (lf 1122437) (lf 1122437)) (node (lf 11611234443) (lf 7379517379178834346028) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 107762542051396) (lf 44535388872717) (lf 44535388872717)) (lf 7852433461)) (node (node (lf 5167489029) (lf 7379454313390888255504) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 7527091336166825705524) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577650899) (lf 5460875831733246869512) (lf 16577650899) (lf 16577650899)) (lf 141304157438144)) (node (node (lf 3556941843) (lf 6715371534432717832222) (lf 3556941843) (lf 3556941843)) (node (lf 12953526441) (lf 8265105225299742343240) (lf 12953526441) (lf 12953526441)) (node (lf 1843423) (lf 1107962482066587660) (lf 1843423) (lf 1843423)) (lf 3506485)) (node (node (lf 1843393) (lf 6641602578033813061672) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 85221681266702) (lf 565315) (lf 565315)) (node (lf 1049465172316979368) (lf 1107986671322398776) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309933))) (node (node (node (lf 11208302727) (lf 918839882200670272) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 9298059827641410191404) (lf 15906218125) (lf 15906218125)) (node (lf 8707854107422429315212) (lf 16845045840) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974951)) (node (node (lf 1171471) (lf 6641611572038928285712) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 7896125296833490157620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565960) (lf 9076473698983914684424) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293449)) (node (node (lf 47830836371475) (lf 8264916051025648255006) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 78071231807502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)) (node (node (lf 125355869667460) (lf 8264925063722461151272) (lf 125355869667460) (lf 125355869667460)) (node (lf 125908377247941) (lf 1062934734143586324) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726093) (lf 1062957271447371844) (lf 15906726093) (lf 15906726093)) (lf 3506557))) (node (node (node (lf 9731907719) (lf 1008918473160097827) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 7896017207143898185774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 138005219033176) (lf 14430150867) (lf 14430150867)) (lf 7986815065)) (node (node (lf 10671480971) (lf 9297969740255699828752) (lf 10671480971) (lf 10671480971)) (node (lf 100617327796375) (lf 9298059833138968330294) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 9076680864566774104072) (lf 1728715) (lf 1728715)) (lf 3375389)) (node (node (lf 118209782210711) (lf 7896017198347805163550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1024061) (lf 1098963530357309448) (lf 1024061) (lf 1024061)) (node (lf 16443580645) (lf 1107966880113098772) (lf 16443580645) (lf 16443580645)) (lf 3375445)) (node (node (lf 100617059360903) (lf 7527172394363048755240) (lf 100617059360903) (lf 100617059360903)) (node (lf 126458200129670) (lf 1130534358420930582) (lf 126458200129670) (lf 126458200129670)) (node (lf 1957999) (lf 135247849783376) (lf 1957999) (lf 1957999)) (lf 900799095143686160)))) (node (node (node (node (lf 1204359) (lf 864785690951942188) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 7895990184446622285868) (lf 11342766217) (lf 11342766217)) (node (lf 12175328511995280900106) (lf 1130511270958104632) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577896691) (lf 1153056760375722092) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 7084261372214724771856) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 7822338317239982850094) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1130538762775740532) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445872513900345131228)) (node (node (lf 9731956873) (lf 7896125277042280857616) (lf 9731956873) (lf 9731956873)) (node (lf 3825639465) (lf 8265096213702441074752) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 1152999579327774732) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 1288081172555022350) (lf 9298059819944828796958) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575583) (lf 1062934733606715404) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 1107976775717814310) (lf 16040911015) (lf 16040911015)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 900818886352986164) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 8264961094718503436332) (lf 15771984011) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 1044942876092203076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 134706483601589)) (node (node (lf 112709673787531) (lf 8264898028930557345808) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363716799950966136852) (lf 7379562419573154644020) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16577650839) (lf 7231763262812585050120) (lf 16577650839) (lf 16577650839)) (lf 3227907)) (node (node (lf 5704687637) (lf 7822176178857304195102) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 8265096220299510841420) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 140746884317196) (lf 1843297) (lf 1843297)) (lf 3506487)) (node (node (lf 352291) (lf 7527046293573482151976) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960491) (lf 1098979471933505592) (lf 7449960491) (lf 7449960491)) (lf 3342703))) (node (node (node (lf 1171591) (lf 1008911876090232867) (lf 1171591) (lf 1171591)) (node (lf 3154436111) (lf 9298077842039919706156) (lf 3154436111) (lf 3154436111)) (node (lf 1958111) (lf 130852286480464) (lf 1958111) (lf 1958111)) (lf 7986896983)) (node (node (lf 25840603750411) (lf 7527055287578597376016) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772698647) (lf 8265105214304626065460) (lf 31339772698647) (lf 31339772698647)) (node (lf 778323) (lf 747672310840082440) (lf 778323) (lf 778323)) (lf 3244301)) (node (node (lf 12282159251) (lf 7084333437505344225310) (lf 12282159251) (lf 12282159251)) (node (lf 2056363) (lf 1130504670667014152) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1107963581578215438) (lf 1925351) (lf 1925351)) (lf 3260741)) (node (node (lf 30239724216359) (lf 7822230227550390878248) (lf 30239724216359) (lf 30239724216359)) (node (lf 954875284611965060) (lf 140747891441684) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 130307900154029) (lf 1044942872669519940) (lf 130307900154029) (lf 130307900154029)) (lf 3408255))) (node (node (node (lf 13490004103) (lf 963886874261880867) (lf 13490004103) (lf 13490004103)) (node (lf 1071961176664227982) (lf 7379517380278345973806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (lf 7852597305)) (node (node (lf 11745222791) (lf 7822239221555506102288) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 9298077847537477845046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 1071931485487497224) (lf 1663131) (lf 1663131)) (lf 3490077)) (node (node (lf 1237129) (lf 7379517371482252951582) (lf 1237129) (lf 1237129)) (node (lf 12685058221) (lf 140747891343368) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 1044917583902015510) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 1035927981531660455) (lf 9298059825442386935848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120437257) (lf 828753601303609382) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 1108013059601662032) (lf 16040943791) (lf 16040943791)) (lf 963849490866135056))))) (node (node (node (node (node (lf 90117) (lf 1134986279256612880) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 8265096200508301541416) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852041) (lf 91269867700262) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 1108013059601662040) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342585993) (lf 1135023662652096579) (lf 11342585993) (lf 11342585993)) (node (lf 4362461225) (lf 7379562416274619760686) (lf 4362461225) (lf 4362461225)) (node (lf 48933972254741) (lf 140754334580840) (lf 48933972254741) (lf 48933972254741)) (lf 1693417238545760312)) (node (node (lf 1140973581) (lf 7527136352371890192400) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 9298167919530025418806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 1062924286098604040) (lf 8389402717) (lf 8389402717)) (lf 3473695)) (node (node (lf 101165137297544) (lf 9297978755151535980574) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 1153055655092715542) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 1008900880973791267) (lf 1409359877) (lf 1409359877)) (node (lf 15637749897) (lf 7379508371979579588652) (lf 15637749897) (lf 15637749897)) (node (lf 1663115) (lf 1130531062167699512) (lf 1663115) (lf 1663115)) (lf 16309182643)) (node (node (lf 1140957195) (lf 8264852992934283558928) (lf 1140957195) (lf 1140957195)) (node (lf 12282388627) (lf 8265096203806836424750) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 6789032397843495747592) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 210014640652382)) (node (node (lf 3422724115) (lf 9298113855443775946768) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 7822338331533634011208) (lf 12416639157) (lf 12416639157)) (node (lf 6510338135) (lf 9076626823570268815372) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 12819095695) (lf 7896161313535881281566) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 140747891376140) (lf 1581121) (lf 1581121)) (node (lf 7047028777) (lf 882806687940509752) (lf 7047028777) (lf 7047028777)) (lf 3178857))) (node (node (node (lf 1006706695) (lf 864791188308672547) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 7896071249239915102252) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 1130534361507938372) (lf 130306960629957) (lf 130306960629957)) (lf 1135041812513980628)) (node (node (lf 112711552835717) (lf 7084324422609508073488) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685090997) (lf 9298023803242437673012) (lf 12685090997) (lf 12685090997)) (node (lf 53332287348809) (lf 8781289765007005958152) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 12147925125) (lf 6641602572536254922782) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 8265105231896812109908) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 1153012773601722382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522875)) (node (node (lf 12148088965) (lf 6641611585233067819048) (lf 12148088965) (lf 12148088965)) (node (lf 97926681115941660810297348) (lf 1098963530759962638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 1153049060304551992) (lf 16040943787) (lf 16040943787)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 954873077803057219) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943849737030778894) (lf 9298122878036193493036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388905489) (lf 127553751547992) (lf 44535388905489) (lf 44535388905489)) (lf 135805928259798)) (node (node (lf 9961448981879765196806) (lf 6715425569931664982032) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730989123407855654) (lf 7822284278442500816950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 828737104132898824) (lf 1810635) (lf 1810635)) (lf 3195157)) (node (node (lf 12282159239) (lf 8264925058224903012382) (lf 12282159239) (lf 12282159239)) (node (lf 532541) (lf 85221278679048) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 9076842997451894620174) (lf 7315726437) (lf 7315726437)) (lf 3293515)) (node (node (lf 88859811120682653817520134) (lf 8264961092519480180776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1892553) (lf 85222218137622) (lf 1892553) (lf 1892553)) (node (lf 16980484269) (lf 8707908145663846449220) (lf 16980484269) (lf 16980484269)) (lf 774698303698001936)))) (node (node (node (node (lf 548875) (lf 918821190502998046) (lf 548875) (lf 548875)) (node (lf 57728185999399) (lf 9298167911833444024360) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101460473106039078920) (lf 1062940781927301158) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17248919785) (lf 1108019656671527000) (lf 17248919785) (lf 17248919785))) (node (node (lf 1138699) (lf 1135030259721961507) (lf 1138699) (lf 1138699)) (node (lf 3020234769) (lf 8265006131814288850990) (lf 3020234769) (lf 3020234769)) (node (lf 102762974726248130400632852) (lf 1108015261108060268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072701)) (node (node (lf 5435957263) (lf 9298023783451228373008) (lf 5435957263) (lf 5435957263)) (node (lf 31339772813353) (lf 8265042170506912530496) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 1153049057083326472) (lf 761941) (lf 761941)) (lf 3211559)) (node (node (lf 156134677839884) (lf 7896071241543333707806) (lf 156134677839884) (lf 156134677839884)) (node (lf 4228309023) (lf 882790748511567884) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 9076626837863919976486) (lf 7986798631) (lf 7986798631)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 864786790262095907) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 8264952087519248678956) (lf 7181033515) (lf 7181033515)) (node (lf 42336231399437) (lf 1130538758749208632) (lf 42336231399437) (lf 42336231399437)) (lf 8389566565)) (node (node (lf 5167521805) (lf 6641584550441164013584) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 9298167915131978907694) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315822162) (lf 9002641686692668473352) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 1720439936224313406)) (node (node (lf 14161207443) (lf 6346436652957855711262) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703145) (lf 7896161336625625464904) (lf 106115288703145) (lf 106115288703145)) (node (lf 6376054815) (lf 8560172032700990390284) (lf 6376054815) (lf 6376054815)) (lf 3309875)) (node (node (lf 1843359) (lf 9298122870339612098590) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 1130504671069667342) (lf 17248559295) (lf 17248559295)) (node (lf 15638241481) (lf 101160975990840) (lf 15638241481) (lf 15638241481)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 900825483422728227) (lf 2617368583) (lf 2617368583)) (node (lf 15906218155) (lf 7822320301741961707564) (lf 15906218155) (lf 15906218155)) (node (lf 990904631520952460) (lf 1130538759554515012) (lf 990904631520952460) (lf 990904631520952460)) (lf 1135041811574325428)) (node (node (lf 918828891648401546) (lf 7895981161854204739600) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12685058197) (lf 8265042163909842763828) (lf 12685058197) (lf 12685058197)) (node (lf 6510288981) (lf 666607517010395144) (lf 6510288981) (lf 6510288981)) (lf 3211529)) (node (node (lf 954862087049461892) (lf 7527046288075924013086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 698134917183275016) (lf 1564843) (lf 1564843)) (node (lf 140752589668572) (lf 9076626824669780443150) (lf 140752589668572) (lf 140752589668572)) (lf 3440961)) (node (node (lf 15369347205) (lf 7527055300772736909352) (lf 15369347205) (lf 15369347205)) (node (lf 112713432342661) (lf 882790749048438804) (lf 112713432342661) (lf 112713432342661)) (node (lf 68726792233005) (lf 1153056756886061112) (lf 68726792233005) (lf 68726792233005)) (lf 3416479))) (node (node (node (lf 9740205152082650513412) (lf 1135017065582231619) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 7379508373079091216430) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513262256791027728) (lf 130852286480472) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 7986913385)) (node (node (lf 9731956871) (lf 7822230214356251344912) (lf 9731956871) (lf 9731956871)) (node (lf 105015777091751) (lf 7527172402059630149686) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 882780299661443080) (lf 1827019) (lf 1827019)) (lf 3211543)) (node (node (lf 118208171532435) (lf 7379508364282998194206) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 1062934733338279944) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 9076626827968315326484) (lf 7315693637) (lf 7315693637)) (lf 3244369)) (node (node (lf 127005338443943) (lf 7896071247040891846696) (lf 127005338443943) (lf 127005338443943)) (node (lf 1892567) (lf 1130531059885998102) (lf 1892567) (lf 1892567)) (node (lf 130307497500845) (lf 127550328864848) (lf 130307497500845) (lf 130307497500845)) (lf 819734300642795536)))) (node (node (node (node (lf 1138821) (lf 1134993975838007326) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 7379481350381815316524) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 1130538757541249062) (lf 128106595131529) (lf 128106595131529)) (node (lf 17181819116) (lf 9076897090125446414440) (lf 17181819116) (lf 17181819116))) (node (node (lf 5033287691) (lf 6420178585559972954128) (lf 5033287691) (lf 5033287691)) (node (lf 1369119578441187344) (lf 7896107279136445759534) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 134705007206597) (lf 1108016360619688046) (lf 134705007206597) (lf 134705007206597)) (lf 141304224719085)) (node (node (lf 10035389073414974177288) (lf 8265042144118633463824) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825655849) (lf 8265060184905422045248) (lf 3825655849) (lf 3825655849)) (node (lf 15101305045) (lf 639588118269378572) (lf 15101305045) (lf 15101305045)) (lf 3326247)) (node (node (lf 1279072875734794252) (lf 7822320294045380313118) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 516127) (lf 137998105247756) (lf 516127) (lf 516127)) (node (lf 15638257831) (lf 1071947978161913894) (lf 15638257831) (lf 15638257831)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1135002771931029550) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 7527091331768779194412) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 138001863278660) (lf 59928820162573) (lf 59928820162573)) (lf 68727329169461)) (node (node (lf 5167751181) (lf 7527028265980833103888) (lf 5167751181) (lf 5167751181)) (node (lf 11363464596172608782356) (lf 7822239241346715402292) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430134423) (lf 5534662808028219293704) (lf 14430134423) (lf 14430134423)) (lf 3162371)) (node (node (lf 5704425491) (lf 7084306415907579953182) (lf 5704425491) (lf 5704425491)) (node (lf 864792845495992488) (lf 9298122893429356281928) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827031) (lf 140746884251660) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 15101075601) (lf 6715389554328785485864) (lf 15101075601) (lf 15101075601)) (node (lf 614467) (lf 137998239399950) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1044936275599753272) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 1122439) (lf 954868679756505152) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674252) (lf 7822338316140471222316) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 127553751547984) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 974935)) (node (node (lf 17043571204107) (lf 6715398548333900709904) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (lf 3326217)) (node (node (lf 47832447049751) (lf 9297933719155262193694) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 747682759421771784) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 1044913185855504398) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 125356406538372) (lf 9297942731852075089960) (lf 125356406538372) (lf 125356406538372)) (node (lf 117111747289221) (lf 1130533258775068692) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906726061) (lf 1098986069003206724) (lf 15906726061) (lf 15906726061)) (lf 3539325))) (node (node (node (lf 92918464454791) (lf 1008918473160097859) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260774) (lf 8264952088618760306734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 17181139032) (lf 16309199059) (lf 16309199059)) (lf 7986815033)) (node (node (lf 11745222795) (lf 7084369458605781860368) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 7822338321638029361206) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1153029265873731592) (lf 2056403) (lf 2056403)) (lf 3391773)) (node (node (lf 7896026205551422750854) (lf 8264952079822667284510) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 9076861015148939018260) (lf 15638241477) (lf 15638241477)) (lf 3391829)) (node (node (lf 127005875364007) (lf 7822320299542938452008) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1130537656955863062) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 17180590160) (lf 7449960495) (lf 7449960495)) (lf 918813493921341456)))) (node (node (node (node (lf 1204363) (lf 900814488306286627) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 8264925065921484406828) (lf 15637749927) (lf 15637749927)) (node (lf 1679563) (lf 101165472284728) (lf 1679563) (lf 1679563)) (lf 16443662547)) (node (node (lf 11476787339) (lf 7379409277394614468624) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 7896125293534955274286) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 140753864188020) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445872513900345131196)) (node (node (lf 9731940489) (lf 8265060158517142978576) (lf 9731940489) (lf 9731940489)) (node (lf 4362543145) (lf 9298113881832055013440) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 747674509326467084) (lf 16980353237) (lf 16980353237)) (lf 3457325)) (node (node (lf 1288081174635470870) (lf 7822338308443889827870) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292335) (lf 1071941932861472780) (lf 12819292335) (lf 12819292335)) (node (lf 2023655) (lf 9076843010646034153510) (lf 2023655) (lf 2023655)) (lf 3514795))) (node (node (node (lf 1220741) (lf 918833285130903604) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438154) (lf 9297978762848117375020) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100344827939107644646129676) (lf 1130531062973005892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104664461525)) (node (node (lf 112711552835723) (lf 9297915697060171284496) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622771) (lf 7527136372163099492404) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553951382) (lf 639585919246123016) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260675)) (node (node (lf 10182981059645083369476) (lf 7895963155152276619294) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 9298113888429124780108) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 9076842996352382992396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277113)) (node (node (lf 417827) (lf 7822194198753371848744) (lf 417827) (lf 417827)) (node (lf 42336097181701) (lf 1062934733740933134) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040960235) (lf 1107986671322464312) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 1008911876090257472) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 7896161321232462676012) (lf 7449468967) (lf 7449468967)) (node (lf 1826959) (lf 138004682096720) (lf 1826959) (lf 1826959)) (lf 7986798679)) (node (node (lf 25840603750407) (lf 7822203192758487072784) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424767508519) (lf 9298122882434240004148) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011)) (lf 3162383)) (node (node (lf 14429642899) (lf 7379481342685233922078) (lf 14429642899) (lf 14429642899)) (node (lf 2056347) (lf 882790748243132424) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 140747018469390) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 25841275035655) (lf 8264952085320225423400) (lf 25841275035655) (lf 25841275035655)) (node (lf 1026932878649892996) (lf 747682760361295894) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980484325) (lf 1062957271447437380) (lf 16980484325) (lf 16980484325)) (lf 3441023))) (node (node (node (lf 9731907717) (lf 963886874261880899) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 7527091332868290822190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 1071984265065775208) (lf 16309182611) (lf 16309182611)) (lf 7852466233)) (node (node (lf 11745353871) (lf 7896026197850478526480) (lf 11745353871) (lf 11745353871)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1098953083654373384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522845)) (node (node (lf 1515671) (lf 7527091324072197799966) (lf 1515671) (lf 1515671)) (node (lf 16980091061) (lf 698136016963354636) (lf 16980091061) (lf 16980091061)) (node (lf 1941733) (lf 1107967979624726550) (lf 1941733) (lf 1941733)) (lf 3408215)) (node (node (lf 1035923583082487942) (lf 7896125290236420390952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57730333745221) (lf 1130504672680280102) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 1108015258624950352) (lf 1958119) (lf 1958119)) (lf 963849490866397200))))) (node (node (node (node (node (lf 90119) (lf 810734798842003486) (lf 90119) (lf 90119)) (node (lf 2751782921) (lf 9298113868637915480104) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 137999850078246) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960233) (lf 140753058463832) (lf 16040960233) (lf 16040960233))) (node (node (lf 13490069641) (lf 1008923970718318659) (lf 13490069641) (lf 13490069641)) (node (lf 3154452497) (lf 7527136368864564609070) (lf 3154452497) (lf 3154452497)) (node (lf 64327403610133) (lf 1071986464089030764) (lf 64327403610133) (lf 64327403610133)) (lf 2072827)) (node (node (lf 44531361898509) (lf 7822284257551779889168) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653868811560468630) (lf 7527172407557188288576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794717) (lf 1098953083654438920) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 1302683) (lf 7379562407478526738462) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 1130494775330652172) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 828753596270444582) (lf 7449944167) (lf 7449944167)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 1008900880973979692) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 7527082324569524437036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 1062950677531951160) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138)) (node (node (lf 3020005387) (lf 9297870661063897497616) (lf 3020005387) (lf 3020005387)) (node (lf 16308953267) (lf 9298113871936450363438) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 630578719991365640) (lf 1761367) (lf 1761367)) (lf 210014640652350)) (node (node (lf 3422740499) (lf 8265105194513416765456) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719529) (lf 7896125307828606435400) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 1153022669072302092) (lf 794719) (lf 794719)) (lf 3309873)) (node (node (lf 8191210140077751713934) (lf 8265096195010743402526) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 698140415144149006) (lf 4362592313) (lf 4362592313)) (node (lf 13282128667113555558440) (lf 9002893914660080746552) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625))) (node (node (node (lf 1543577607) (lf 963870381587324982) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 8265006130714777223212) (lf 7315234829) (lf 7315234829)) (node (lf 121509793800333) (lf 1098986071620747332) (lf 121509793800333) (lf 121509793800333)) (lf 1135041812513980596)) (node (node (lf 774698310208405636) (lf 7379472327789397770256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416622741) (lf 7527172400960118521908) (lf 12416622741) (lf 12416622741)) (node (lf 6510288983) (lf 9002650693891923230728) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 14295408773) (lf 6715389548831227346974) (lf 14295408773) (lf 14295408773)) (node (lf 1548443) (lf 9298122900026426048596) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 828740402130911246) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 15369412777) (lf 6715398561528040243240) (lf 15369412777) (lf 15369412777)) (node (lf 97926681115943859833552900) (lf 1130537656418992142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 9076861034940148318264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))) (node (node (node (lf 9740061023700435124228) (lf 963880277192015939) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 9298167914032467279916) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 138004279394392) (lf 53331750395921) (lf 53331750395921)) (lf 135805928259766)) (node (node (lf 96216999387275) (lf 7084360451406527102992) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 7896071254737473241142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 8560117987306438590472) (lf 2056413) (lf 2056413)) (lf 3277077)) (node (node (lf 14429642887) (lf 9297942726354516951070) (lf 14429642887) (lf 14429642887)) (node (lf 8389140541) (lf 137997836812296) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 9076861011850404134926) (lf 7852597349) (lf 7852597349)) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 9297978760649094119464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646727) (lf 137998776270870) (lf 1646727) (lf 1646727)) (node (lf 15906480301) (lf 9003056050843736145988) (lf 15906480301) (lf 15906480301)) (lf 774698305241579536)))) (node (node (node (node (lf 548883) (lf 954849988058832926) (lf 548883) (lf 548883)) (node (lf 57727112241161) (lf 6641611587432091074604) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 1130533259983028262) (lf 15638012101) (lf 15638012101)) (node (lf 140753462198504) (lf 140753863868504) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1006739467) (lf 1135030259721961539) (lf 1006739467) (lf 1006739467)) (node (lf 4362444817) (lf 9298023799943902789678) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400518164) (lf 1130538762238869612) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1711436585663037532)) (node (node (lf 1140957193) (lf 7527172381168909221904) (lf 1140957193) (lf 1140957193)) (node (lf 3825655861) (lf 9298059838636526469184) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 9076861008551869251592) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 156136825323532) (lf 8265006123018195828766) (lf 156136825323532) (lf 156136825323532)) (node (lf 516151) (lf 85221547048972) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 1153022670817132582) (lf 16040927463) (lf 16040927463)) (lf 3539291))) (node (node (node (lf 9463472261) (lf 954858784151855150) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9297969755648862617644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 140749837656120) (lf 59928551710733) (lf 59928551710733)) (lf 8389566549)) (node (node (lf 42334217707533) (lf 6715371526736136437776) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 7084369478396991160372) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 9076428662987640897544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050849)) (node (node (lf 7748434236364146507923) (lf 6420223629252828135454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 8265096218100487585864) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 76971720179724) (lf 778271) (lf 778271)) (lf 3375413)) (node (node (lf 1581201) (lf 9298167906335885885470) (lf 1581201) (lf 1581201)) (node (lf 17248559289) (lf 882790748645785614) (lf 17248559289) (lf 17248559289)) (node (lf 15638241449) (lf 1044936275599687736) (lf 15638241449) (lf 15638241449)) (lf 3195245))) (node (node (node (lf 2617434119) (lf 900825483422752832) (lf 2617434119) (lf 2617434119)) (node (lf 12684992653) (lf 7896107278036934131756) (lf 12684992653) (lf 12684992653)) (node (lf 1062962225558880396) (lf 140750642962500) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 8264916043329066860560) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16443220149) (lf 9298059832039456702516) (lf 16443220149) (lf 16443220149)) (node (lf 5973385289) (lf 9076464691784659927048) (lf 5973385289) (lf 5973385289)) (lf 3227913)) (node (node (lf 1237015) (lf 7822194193255813709854) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 698136016694919176) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1153022669206519822) (lf 843877) (lf 843877)) (lf 3506497)) (node (node (lf 98967590600836) (lf 7822203205952626606120) (lf 98967590600836) (lf 98967590600836)) (node (lf 125908377215173) (lf 1044920335634071572) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429720636300764741676) (lf 107758045757508) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441021))) (node (node (node (lf 9740205152083120300038) (lf 954875276826345539) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131404458746023) (lf 7527082325669036064814) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 138004682096728) (lf 1728595) (lf 1728595)) (lf 7986913369)) (node (node (lf 11745239183) (lf 7896017190651223769104) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 8560172030501967134728) (lf 2056415) (lf 2056415)) (lf 3227927)) (node (node (lf 118209782145171) (lf 7527082316872943042590) (lf 118209782145171) (lf 118209782145171)) (node (lf 499757) (lf 1071941932593037320) (lf 499757) (lf 499757)) (node (lf 7852564549) (lf 81369766690836) (lf 7852564549) (lf 7852564549)) (lf 3260753)) (node (node (lf 100616656707719) (lf 8265006128515753967656) (lf 100616656707719) (lf 100616656707719)) (node (lf 1761415) (lf 1062934734277804054) (lf 1761415) (lf 1761415)) (node (lf 139104127393965) (lf 129749620555856) (lf 139104127393965) (lf 139104127393965)) (lf 819734301515366416)))) (node (node (node (node (lf 1204357) (lf 774711497837576227) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7527055302971760164908) (lf 57728185999369) (lf 57728185999369)) (node (lf 127556839309448) (lf 140748629696550) (lf 127556839309448) (lf 127556839309448)) (node (lf 17181819112) (lf 9076870070726705397868) (lf 17181819112) (lf 17181819112))) (node (node (lf 9597722763) (lf 6641539514444890226704) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474180055056) (lf 8265042160611307880494) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 121510330671253) (lf 1130538762373087342) (lf 121510330671253) (lf 121510330671253)) (lf 141304224719069)) (node (node (lf 79724190736521) (lf 9298059812248247402512) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 9298077853035035983936) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 639588118806249484) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 1302559) (lf 7896107270340352737310) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1044920335097200652) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 1044926379995103270) (lf 16577847527) (lf 16577847527)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 864790088797028387) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 7822239236948668891180) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 107762542116932) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576213)) (node (node (lf 81000834017446539126980612) (lf 7822176171160722800656) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11363716799950966136882) (lf 7896026217641687826484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16577716439) (lf 6124958618387998687240) (lf 16577716439) (lf 16577716439)) (lf 3195139)) (node (node (lf 3556941829) (lf 7379454321087469649950) (lf 3556941829) (lf 3556941829)) (node (lf 516157) (lf 9298167929425630068808) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 1062926485121859596) (lf 14967038111) (lf 14967038111)) (lf 3408183)) (node (node (lf 123158188507280) (lf 7084324435803647606824) (lf 123158188507280) (lf 123158188507280)) (node (lf 680003) (lf 137998239465486) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 1062950674377670712) (lf 7315742763) (lf 7315742763)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 963875879145439267) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 1958091) (lf 138004279394384) (lf 1958091) (lf 1958091)) (lf 974903)) (node (node (lf 17043571204103) (lf 7084333429808762830864) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772796951) (lf 7896161325630509187124) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 7231871349203642138632) (lf 761939) (lf 761939)) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 6641611579735509680158) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 1130494775062216712) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 1071934784022380558) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 125356406571140) (lf 7084360464600666636328) (lf 125356406571140) (lf 125356406571140)) (node (lf 125908377182341) (lf 1071941933398343700) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104127639757) (lf 1107993268392165444) (lf 139104127639757) (lf 139104127639757)) (lf 3359103))) (node (node (node (lf 110510650499207) (lf 1135019264605519907) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 9297969756748374245422) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 17181925464) (lf 14295916691) (lf 14295916691)) (lf 7986683961)) (node (node (lf 96217938911367) (lf 7379517363785671557136) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015642742935) (lf 7896125297933001785398) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 74772696924168) (lf 1728667) (lf 1728667)) (lf 3440925)) (node (node (lf 1237141) (lf 9297969747952281223198) (lf 1237141) (lf 1237141)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 1908965) (lf 1153055654958497812) (lf 1908965) (lf 1908965)) (lf 3424597)) (node (node (lf 127005875298439) (lf 7896107275837910876200) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852101) (lf 1107970730551590934) (lf 48933703852101) (lf 48933703852101)) (node (lf 1648378493627318318) (lf 1062977062656868432) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 954842291477176336)))) (node (node (node (node (lf 80273610948740) (lf 900814488306475052) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160359) (lf 9297942734051098345516) (lf 128105521160359) (lf 128105521160359)) (node (lf 15772262603) (lf 138001057972280) (lf 15772262603) (lf 15772262603)) (lf 16443662515)) (node (node (lf 13624270987) (lf 7526983229984559317008) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 8265060175009817395246) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 140753998405750) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445872513900345000124)) (node (node (lf 79724123619464) (lf 9298077826646756917264) (lf 79724123619464) (lf 79724123619464)) (node (lf 11511056563710617616424) (lf 8265105220901695832128) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 16980353229) (lf 828739302619283468) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 1288081174635470862) (lf 7896125284738862252062) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292319) (lf 1130534357749841932) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 1153049059096592422) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 963869282075697204) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1062957274601717828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104664461493)) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170901) (lf 7822284277342989189172) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 639585919782993928) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 12147925139) (lf 8264898036627138740254) (lf 12147925139) (lf 12147925139)) (node (lf 1414164371881738282) (lf 8265105227498765598796) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 12986944728738600517712) (lf 9076861010750892507148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 12148121769) (lf 7895981175048344272936) (lf 12148121769) (lf 12148121769)) (node (lf 97926681115943860034904130) (lf 1130533258372415502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906726091) (lf 140749837107256) (lf 15906726091) (lf 15906726091)) (lf 3252619))) (node (node (node (lf 1237127) (lf 1135012667535654947) (lf 1237127) (lf 1237127)) (node (lf 7449468943) (lf 8265096202707324796972) (lf 7449468943) (lf 7449468943)) (node (lf 1958031) (lf 138005084799056) (lf 1958031) (lf 1958031)) (lf 7986667575)) (node (node (lf 81604190059559036492267526) (lf 7895990169053459496976) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424767508503) (lf 9298167918430513791028) (lf 65424767508503) (lf 65424767508503)) (node (lf 1558297154291384394) (lf 1153012773199069192) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3244303)) (node (node (lf 10671546503) (lf 7527055295275178770462) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 1130511267736879112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 1044913185855569934) (lf 1990891) (lf 1990891)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 9297969753449839362088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276696404100) (lf 1130494776001740822) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906676941) (lf 1098986069003272260) (lf 15906676941) (lf 15906676941)) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 1008922871206674467) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154485289) (lf 7822239238048180518958) (lf 3154485289) (lf 3154485289)) (node (lf 1089988771796639890) (lf 1130534363923857512) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7047159865)) (node (node (lf 6420178585566483398790) (lf 8264961079325340647440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925158) (lf 9298113876334496874550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1107960283043332104) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 1220745) (lf 7822239229252087496734) (lf 1220745) (lf 1220745)) (node (lf 16980091053) (lf 698139315498287116) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 1107967979624792086) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 1035927981128999046) (lf 8265060171711282511912) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 48933166948361) (lf 882796796832153638) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 140753863868496) (lf 16040911023) (lf 16040911023)) (lf 1008885487810928656))))) (node (node (node (node (node (lf 548871) (lf 864777994370547742) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 8265105207707556298792) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 1044926383417786406) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248936173) (lf 1099008059235991640) (lf 17248936173) (lf 17248936173))) (node (node (lf 13490266249) (lf 1135024762163740707) (lf 13490266249) (lf 13490266249)) (node (lf 4362461201) (lf 7822284274044454305838) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 1130534364192292972) (lf 64327135043605) (lf 64327135043605)) (lf 2056435)) (node (node (lf 1140973577) (lf 7896071233846752313360) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 7822320312737077985344) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 1107960283043397640) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 1269907) (lf 7527136360068471586846) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 828747552983023628) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 828753596807315494) (lf 7047274535) (lf 7047274535)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 810743593928343587) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130533261190987832) (lf 1679437) (lf 1679437)) (lf 2007157)) (node (node (lf 5167489035) (lf 6346436645261274316816) (lf 5167489035) (lf 5167489035)) (node (lf 16308920467) (lf 8265105211006091182126) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 630578720528236552) (lf 65426915254295) (lf 65426915254295)) (lf 210014640521278)) (node (node (lf 12013707411) (lf 9298122862643030704144) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 8265060189303468556360) (lf 12953526455) (lf 12953526455)) (node (lf 6510338079) (lf 882782498147827724) (lf 6510338079) (lf 6510338079)) (lf 3195187)) (node (node (lf 1302673) (lf 9298113863140357341214) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 1130485979371716622) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257865) (lf 9076680890955053170744) (lf 15638257865) (lf 15638257865)) (lf 3228009))) (node (node (node (lf 2617319431) (lf 1008906378532012067) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 9298023798844391161900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1130537660042870852) (lf 130305886822541) (lf 130305886822541)) (lf 1135041812513849524)) (node (node (lf 918813498284261508) (lf 7527046280379342618640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16443187381) (lf 7822320306140008218676) (lf 16443187381) (lf 16443187381)) (node (lf 5973401673) (lf 9076437670186895654920) (lf 5973401673) (lf 5973401673)) (lf 3383707)) (node (node (lf 14295670933) (lf 7084324430306089467934) (lf 14295670933) (lf 14295670933)) (node (lf 2056381) (lf 9298167936022699835476) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 828740402667782158) (lf 17248821471) (lf 17248821471)) (lf 3375425)) (node (node (lf 12148121733) (lf 7084333443002902364200) (lf 12148121733) (lf 12148121733)) (node (lf 117111747322053) (lf 1107970730014720014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 9076897063737167347768) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809507) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 6715425586424339398702) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 129752774836312) (lf 53331750363153) (lf 53331750363153)) (lf 135805928128694)) (node (node (lf 9731956875) (lf 7379508356586416799760) (lf 9731956875) (lf 9731956875)) (node (lf 93696104703966975552176150) (lf 8265006136212335362102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810587) (lf 1153022668803866632) (lf 1810587) (lf 1810587)) (lf 3293461)) (node (node (lf 14429905047) (lf 6715425577628246376478) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 1044920334828765192) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1153056754067488782) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 100617059377319) (lf 7379562412976084877352) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909065) (lf 137998776336406) (lf 15503909065) (lf 15503909065)) (node (lf 139104127590605) (lf 9076861041537218084932) (lf 139104127590605) (lf 139104127590605)) (lf 783705504496336912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857187447791646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 6715398563727063498796) (lf 3825541129) (lf 3825541129)) (node (lf 13490495625) (lf 1071947981182058534) (lf 13490495625) (lf 13490495625)) (node (lf 140753462198504) (lf 140753998102616) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5033271307) (lf 6198817656675055681552) (lf 5033271307) (lf 5033271307)) (node (lf 4362412049) (lf 7527172397661583638574) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319301) (lf 1099009161364930670) (lf 134704470319301) (lf 134704470319301)) (lf 1711436585662906428)) (node (node (lf 5435957261) (lf 7822320286348798918672) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558569) (lf 7822338327135587500096) (lf 35737953558569) (lf 35737953558569)) (node (lf 761933) (lf 1153055654153191432) (lf 761933) (lf 761933)) (lf 3260711)) (node (node (lf 156136825651220) (lf 9298023791147809767454) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228243487) (lf 137998105182220) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 91265371340838) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1008901980485435427) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 140754334187576) (lf 59928820162629) (lf 59928820162629)) (lf 8389566517)) (node (node (lf 3020005381) (lf 7084306408210998558736) (lf 3020005381) (lf 3020005381)) (node (lf 64324987412501) (lf 7379517383576880857140) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 1152998479547695112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050817)) (node (node (lf 1220629) (lf 6641584558137745408030) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 9298113886230101524552) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 1044912086343876620) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 1843345) (lf 6420241649148895789096) (lf 1843345) (lf 1843345)) (node (lf 1153027620231151800) (lf 1130511268139532302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638012073) (lf 1098979471933440056) (lf 15638012073) (lf 15638012073)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 918839882200645667) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 8265042159511796252716) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472097464460) (lf 10402594896) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974963)) (node (node (lf 918828891648401540) (lf 9297933711458680799248) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443154581) (lf 7822338320538517733428) (lf 16443154581) (lf 16443154581)) (node (lf 6510288969) (lf 675614716265152520) (lf 6510288969) (lf 6510288969)) (lf 3260681)) (node (node (lf 30238650327059) (lf 7895981169550786134046) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 698139315229851656) (lf 2056383) (lf 2056383)) (node (lf 843843) (lf 882783597659455502) (lf 843843) (lf 843843)) (lf 3522881)) (node (node (lf 125356406571176) (lf 7895990182247599030312) (lf 125356406571176) (lf 125356406571176)) (node (lf 117111478853765) (lf 1130531059751780372) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484331) (lf 1044942872669454404) (lf 16980484331) (lf 16980484331)) (lf 3473789))) (node (node (node (lf 9740205152083120300036) (lf 963882476215304259) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 7822230230848925761582) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 138005084799064) (lf 5839167571) (lf 5839167571)) (lf 7986913337)) (node (node (lf 96217938911371) (lf 8264952072126085890064) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 9002893888271801679880) (lf 1826971) (lf 1826971)) (lf 3277079)) (node (node (lf 100615985488007) (lf 7822230222052832739358) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1044916484390387732) (lf 15906709733) (lf 15906709733)) (lf 3342673)) (node (node (lf 127005875314855) (lf 9298023796645367906344) (lf 127005875314855) (lf 127005875314855)) (node (lf 1892487) (lf 1130533258909286422) (lf 1892487) (lf 1892487)) (node (lf 9298226494919463764140) (lf 134148203937872) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 864770297789153296)))) (node (node (node (node (lf 1138823) (lf 1008898681950724136) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 7822203208151649861676) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 882806692436803640) (lf 1663051) (lf 1663051)) (node (lf 17181802728) (lf 9076897092324469669996) (lf 17181802728) (lf 17181802728))) (node (node (lf 11476770955) (lf 6715326490739862650896) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298059828740921819182) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 140753461534830) (lf 134704470204565) (lf 134704470204565)) (lf 141304224653533)) (node (node (lf 9731956877) (lf 7822338300747308433424) (lf 9731956877) (lf 9731956877)) (node (lf 4362543157) (lf 7896161332227578953792) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 9076437672385918910476) (lf 16980386013) (lf 16980386013)) (lf 3326251)) (node (node (lf 1288063580368977934) (lf 8265042151815214858270) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 1130531059214909452) (lf 12953575599) (lf 12953575599)) (node (lf 1958119) (lf 1071947978161979430) (lf 1958119) (lf 1958119)) (lf 3473761))) (node (node (node (lf 1155205) (lf 900818886352863267) (lf 1155205) (lf 1155205)) (node (lf 15772016811) (lf 7896026213243641315372) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 138001863344196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104664576181)) (node (node (lf 95117487743115) (lf 7895963147455695224848) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 8264961099116549947444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038103) (lf 6789041405042750504968) (lf 14967038103) (lf 14967038103)) (lf 3219847)) (node (node (lf 5704425477) (lf 7527028273677414498334) (lf 5704425477) (lf 5704425477)) (node (lf 499763) (lf 7896161338824648720460) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 1107962482066653196) (lf 1826975) (lf 1826975)) (lf 3424567)) (node (node (lf 319523) (lf 7379472340983537303592) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 1071957873766629432) (lf 7449960523) (lf 7449960523)) (lf 3309935))) (node (node (node (lf 11208351879) (lf 963875879145463872) (lf 11208351879) (lf 11208351879)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 1663119) (lf 129752774836304) (lf 1663119) (lf 1663119)) (lf 7986667575)) (node (node (lf 25840603766799) (lf 7379481334988652527632) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508531) (lf 8265096207105371308084) (lf 65424767508531) (lf 65424767508531)) (node (lf 761931) (lf 747672310303211528) (lf 761931) (lf 761931)) (lf 3195149)) (node (node (lf 10671546515) (lf 6715398556030482104350) (lf 10671546515) (lf 10671546515)) (node (lf 1400987) (lf 828747552714588168) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 1098956382189256718) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 1368103) (lf 7379508369780556333096) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 1130534358286712852) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 139104127639725) (lf 140750642348100) (lf 139104127639725) (lf 139104127639725)) (lf 3383707))) (node (node (node (lf 11342520455) (lf 1135019264605519939) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260750) (lf 7084369475098456277038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1062977065811017832) (lf 16309215443) (lf 16309215443)) (lf 7852597337)) (node (node (lf 10671480967) (lf 7527091316375616405520) (lf 10671480967) (lf 10671480967)) (node (lf 135802505322663) (lf 8265060179407863906358) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1044909887320621064) (lf 2056395) (lf 2056395)) (lf 3473693)) (node (node (lf 12416376981) (lf 7084369466302363254814) (lf 12416376981) (lf 12416376981)) (node (lf 16980123837) (lf 1130538755527983112) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 82469278318614) (lf 16443613413) (lf 16443613413)) (lf 3539285)) (node (node (lf 819750800968704134) (lf 8265042157312772997160) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729796874309) (lf 1130538756467507222) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 1099005860212703312) (lf 1958123) (lf 1958123)) (lf 954842291477438480)))) (node (node (node (node (lf 1089541) (lf 954857684640227372) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 6715425585324827770924) (lf 12416524425) (lf 12416524425)) (node (lf 13758980235) (lf 138001058037816) (lf 13758980235) (lf 13758980235)) (lf 16577880275)) (node (node (lf 7453250302387237781643) (lf 7822131135164449013776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 9298077843139431333934) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 5239505895649074839560) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445872513899808129212)) (node (node (lf 1204243) (lf 7896161305839299887120) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 9298122889031309770816) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232471756) (lf 828739303156154380) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3178801)) (node (node (lf 10551960982613777367054) (lf 8265060166213724373022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 1107970729880502284) (lf 12819226783) (lf 12819226783)) (node (lf 1892519) (lf 9076861025044543668262) (lf 1892519) (lf 1892519)) (lf 3228003))) (node (node (node (lf 1613957) (lf 1008905279020367907) (lf 1613957) (lf 1613957)) (node (lf 3020251149) (lf 7527136367765052981292) (lf 3020251149) (lf 3020251149)) (node (lf 130305886871749) (lf 1130533261996294212) (lf 130305886871749) (lf 130305886871749)) (lf 139104664330421)) (node (node (lf 112709673787525) (lf 6641602564839673528336) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154611) (lf 7896071253637961613364) (lf 16443154611) (lf 16443154611)) (node (lf 48934106603593) (lf 8559928836122088685576) (lf 48934106603593) (lf 48934106603593)) (lf 3416479)) (node (node (lf 14295408787) (lf 9297915704756752678942) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 9298122895628379537484) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 747675608838094862) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803)) (node (node (lf 11611218053) (lf 8264916056523206393896) (lf 11611218053) (lf 11611218053)) (node (lf 97926090784102505085681668) (lf 1071941932995690510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726059) (lf 9003056044246666379320) (lf 15906726059) (lf 15906726059)) (lf 3424633))) (node (node (node (lf 1368199) (lf 1135012667535679552) (lf 1368199) (lf 1368199)) (node (lf 61026049810471) (lf 9298113870836938735660) (lf 61026049810471) (lf 61026049810471)) (node (lf 130856783528078) (lf 138005219033168) (lf 130856783528078) (lf 130856783528078)) (lf 135805995245751)) (node (node (lf 9961448974183116652550) (lf 8264925050528321617936) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65424633258007) (lf 7379562420672666271798) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 7231952413996934955016) (lf 1827037) (lf 1827037)) (lf 3457297)) (node (node (lf 12282224791) (lf 7822203200455068467230) (lf 12282224791) (lf 12282224791)) (node (lf 4362575925) (lf 85221278613512) (lf 4362575925) (lf 4362575925)) (node (lf 133056612319460) (lf 1107963581578280974) (lf 133056612319460) (lf 133056612319460)) (lf 3375433)) (node (node (lf 88859811120685952419553314) (lf 7822239234749645635624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026937276964839556) (lf 1130504671606538262) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676909) (lf 1107993268392230980) (lf 15906676909) (lf 15906676909)) (lf 3539327))) (node (node (node (lf 11342520453) (lf 1008922871206674499) (lf 11342520453) (lf 11342520453)) (node (lf 4362461229) (lf 7896026214343152943150) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 1130537662458789992) (lf 1744981) (lf 1744981)) (lf 1693418338862825528)) (node (node (lf 1187857) (lf 9297978747454954586128) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8265105215404137693238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 140746615816200) (lf 6510321749) (lf 6510321749)) (lf 3408159)) (node (node (lf 1515669) (lf 7896026205547059920926) (lf 1515669) (lf 1515669)) (node (lf 1564735) (lf 1130484879725854732) (lf 1564735) (lf 1564735)) (node (lf 2007269) (lf 9076843001849941131286) (lf 2007269) (lf 2007269)) (lf 3490135)) (node (node (lf 1035927981531652230) (lf 9298077839840896450600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 1130511269750145062) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958063) (lf 140753998102608) (lf 1958063) (lf 1958063)) (lf 1008885487811190800))))))
set_option maxRecDepth 524288 in
private def p35579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bd279cc5771e713dc630c86649edf03cc00e4f2f8bfe07ea3c3c1b71e5d1df625584dd0efa1f043c342ed85da39ba7b6c5871e653dae04c84fa9ed3159c2c285a49e77167479d4ecd8b3a198a36dcecd0db51eae3d586d29e7f0aac7a844b5896a3cfa392c065048a1b4636882930f1e1c92384c7090f863d9e36480649ecb11141ed4f6388b613ea7b0c05d09720fc2387c04d0e1d3d7e28c849c8013002406f4eaf8a4a3aba7aec49503053d6e1ca82fe8f5b1f143d64f59883613ea7abc0df1eab1f0c36d4f4d848a15ac21a8f488f731c7c149473d836e3d32389c5f50e261d143dc46ef8fae1cf419e46cf8dde1ed43674f53836e041c12c80011db607727a8c121090600ac09d4f33836e081479944a38a62152a24fc49f09c2128a7a7c55f046e17e413b4f4d83c20a5438fc71f0e111ba63e186e89e8700e47a14f4b8836117a036c1b700d93c66023858b1e313d262d985cc9e8f18843324f45824205527a1c44707b53d06222844109f53cfe25884fa9e7b14cc27d4e0b806a031a179c2f305ee0d72037c591081a15cc2d8406d8b16382a000c06d000201ba79dc2ef03f93ce630c86930c853b4e11b835c8eab3b4c3aa4f2b804a3caa79bc6190cc53cd60db858b05c2078a373c5930dcd3b760db82d91dba01b2799c25903c13cc627584489e5f096c0f04f2d8aba190a795c3b10ada12041e14ec7881e3b1a794c47109753c9e30c857d0abd3c9624183c29e4700940354f1785c23c5a790c78f0da13c7e2cd830380a60fc2180c30106920c0a78ec5710b613c5e0db8f169e371c3436ec7bd0db93c660db820903c23b6c0354f178b0e01340f1470f836e048416c81e302aa1c3c78ac7b50ddd3c4e29283931e231a9c787ce27033539be02f8e6e9e1b058429a84ba8f9f1f3c561836f14411f3e1b2835f06c228b2325c0370399191e32585570c8d1c6e3e787bb0e353c2e317863116353c262c081d49e0f124427d4f05812a0312781c6190c893c0630c857d0c893bfe1ce839f03fd3bf61cd82fa9b5f36bc77f8efd1bd53bfe6d78dac9dfb19ec6fb47ab8e8a1eaa6d7cdaf1bde19e46d54daf8cfa19dc6d74efb8c32394a77cc09501f93bde04a80c88cd31a1435846678cce156c3344ef58b3a07fa779c3971cf93bc6289851507bd3bbe3ef8743867a1d443a142e585ca3bb63ed87378f821cda775c095018d3ba60c480c69dcf11cc3124ee584620072705c2db03c5371e6e386790cee36ea6e3cdc70cfa382a771c29d06b93b86337866d1b653b7e2cc855e9dbb078c76dc74f0d913b660278ebc9daf043c0888cac9dab3b54478862d11d53b56317863112453b4e3e286ca8e471ef43914ed18b4a0784767c74f0f451c7e3e1871e9d9b1f0c36447d58faa1f5c3b84ecb845e09c2764c4890f9a1dd63e087749d8f00cc1ee47c98abe1a1c30f84fa8d1b144434686bf8f921afc762c7930a7d1a36288868c8f7f0d8c1d346c18d821efa1e0c3b107813b0e27384f908953afe3438ebe9d830ec42b383f707813afe30d84fa9d7b08bc04d80fc9d7718fc34e40cf82c214d40d240cb8196004c0674eb98a320f1c2254eb78c7618d42af44d786de172c348443d8f321e6c3a644398872135c21e4eb5895a39a43804eb38a7e12140c7469f8a3a1a7a758c0310afe0b1c10f81d28d6f00f41ec46b5801e1adc35a4eaf8a823ab63548eab9c4a1e42754c57307ad1b9e176821d03f91af635e86e69d4f123c24984fa9d4b14e40da4ea38136099407e4ea1854a0d726cdc519089d36666cc8d950cea366a6ccc67d0ce6366274fc29d05f935766ae8dab1b5a19c46d84d5d9aba37ac33a8df89abb19f43398df09a9335246b18d5f0cfa352a6a4cd491aba19cc6a34d498cea19c46a4473b8f6a1cea74ec03f00393a6e15f82cd06b93a662bc844307ad3a5e2bc844307bd3a5628c84fa8dc71f143714bc186e606d25dfcbc1177e13ea749c581007e0f6a3adc78f0eb5049e093835c813f062404f4e918a2a3a3e20d844a9d1b06fc00e4e8b8a2214145324e81803605ca37ece810df93a262f882768d8f1bf43638e878f221502742c59d03f93a0e07d82769d031f5c3c84e7f827e051400e4e7d845e09da73dc519093539e62cf81fe8db31d5c3de86d88dcb1ed437247af8f7a1eba73bc5e10bca299273ac51706f639ce342869e9ce31f143aa4e6f8b3e07f23bcc7d70ef139b637987928e331f2c38c4e6b9c5a1e4a3bfc79b0efd39a6360877c9ccf0dd47274e658e5e1f0437a4e638eaa1f143d24e61870e0e445414e5f8c5e0dac3474e5d8e5e1f043e64e5b845e09ca72cc5530cc9395e36187d09cab02842e38e4e9ca71654332414982920f4c2514e519c4a1f1a725c3691c95393e11782529c9b1a141be85ed0d41392e288862f0d1d38d61c08e349c9338dc1d34e478e921bce3e586f29c8b0d941b08a509c871304237848a9c8311bc2564e3f825e189c24e4e3d853a38ee117837906b938e6288818e9c6f38b43a44e3585320b92719c5110d1d38c62be83dc8e9f1f0c38446c58d8a1d3a38ec7bb0e3938be238849c9c5b1f2c3e44e2b8e8e38a63eb86fc9c4f1f74382c79b0e0938963eb87d49c4702841294e218faa1f5c3a346c38d861be270fc50506c6063a70ec527070a066a2a2c41d0891150e2a284d30a85386e2e2835709f5) (ReplayFast.packedGroup 6 0x1b24366874f0e461dac7ab82951a793d5e01d8f5708d13d8e10d8fda9eaf109c2188de70f0f15cc7fb42959c2a3fc41758d9f000601642c88295043607ea373c4571ec50bae2c48786852b00d40018ff104aa0a4c11e81171e09000e7f88e15092634346b2804304ba041c0018dc51eae3fe43a78f55052a367c2c9821d01be022c0468d3d00be39bc0fd82eb04ee08bc3738035019a109c6fd8fff00d2401e2348fb38ed61b32373cd65000637142498d0d1c2a3fe43a782951b3e08747aa8043020e097406f808d1a7a39bc175859300be07ec37380371f653fe60018dc51eae124c686810700863fc47b34f578926343400f80231ae61c66110857501230b140e94003892634340838ff11c2a02440018e090e321b2400084031bf51c662498d0d020e09740218f56852b16243c540919c2a3fc412e84931a1a041c7fc8043200e1b2436687231eaa038406f809105260a541b083a50a5a1a9c3ec8719048d3fe62498d0d020e385412e80431fe200840468ff9200f124c0328d0ca00b051c168441d883a1712801c29d05fd3ffe2498d0d07f201bc6f34ff58b22103478e4edb80d23b6c0f04ff19fe23fd470890031ffe00dc69e500387e608042498d0d040a367c2c990018aea16c27ffcff51c22007c2498d0d040a083c0868d9f1b8a1b9c01f8d811bce011403386cd0ed637ec7fec4931a1a04347fdc43108d13fe67ab86c89fef10341ed4ff58926084c6864ff38b3e07ea7f8c4931a1a3fc41028d9e9fe308042498d0d191a322c1098e1100be3f6a7f6c04d05b2078a7f2c57f03a53f3e14e839b05fd3f3626f84ba89273f340298fed1f9e124c7f24fef86f2393a7f2c6110b2e38443088f8308ba07ec6b28fe51b3d3fb67e78feb8aea10447eec5910b61124e7e780311c12323464583f31fba38442ba8f3303a614cc6fd83f51bce3a4c1ee84930a323fa60a38e2e9fbb3f747044fe782b604b27e7c2231c22382410f8fce9fcb081c12c89c89fc715d40e84e179c2e38227f0c4711e793f7e28c8f7c9fbb10046fd4e178cee385a7e6ce091f9a19f42088e109fb7164c2ba8fd983fa07ec0e98e3d03a13f5e2c081d29fab014c0444fd38b0207427e8c02b076204843e08f509f9f19f46e24ecf8b0e3b3a7e6c1811b89114e2c3820d03c1113622684e308a50efe01583be9f97167c07681fa9f9317943084fc784de3f162cc81fe8f8709bc3e14e639cc6386a7e1c39d05fd3f0623d862102593efe3c8853e9f5716fc7d54fbd872a0eba7ddc53f0e561e4a7dcc59d03f53ede3ec86a89f6b08dc2af4fb384ee0d4411a801d025a3ec627484f108bd038e77f8fac81c3038c00280e09f5f125c1ef4fad8a6e06922e1c5c31f57025c11d46d98ad602340148245016a1b641e04fa98b0e081c3e24fa7885e3b027c4cf8908d10efe24183be9f4b106c2244fa38e821bc27d0c51309353b3e7678ed08b2b18642ca4f9f828204b270dc0291c353e7629b839d03493e6e12c81e09f1b3e3406f4f998ae60f6a3e2c2590f893e5e2c785b09f2b117c20d8099018d3b862418ee09f27163c79b4f91854604b27c7c54d07813e3636e86b89f17126c278844a9f131dac3ab4f81811a1ad27b6c5791ef93d4e24b8e309e67014c3dd4f25883e027a182c35106093c6e21883c09cc7398c75d4ecf9d9e3aea770cebb0ace00ac3d28e7107853b76211845e9da3012c12c858703c13aee2b385a49d67165c1f84e35847e0ab43934e1b88623b023ebc57907b51f2e211801c8f8b037c78d81e08f8716640fd47c18dca003a3dec59f07e11eee2c883f08f6b14147594493881e124a3d0c2051ea51e7e1048edc8f37161c76847998ac63e023c7c6891c351e360218f6c8f17011c79947898cd63b823c2c6851d75052628c8148877b0ec41de43bf87620efa1e2c3b107891e0e1848e3483cb06dc0f241dd836e07720f0c1b703c1077e0db81de8ea30fec79247078ea21c1a37dc7510df51cfe3cd873e8e8b1e6c3cc46bb8e8a1aea369c7450da51ca63c787288ecf1eec3b346df8f761b7a397c7c10e5d1cae3e5872a8e4f1f2c39347658f961d923a0c7d70e811cce3eb87328e2b1ed438a422d8f7a08b23b5c7bd0ed51c5e3e287168daf1f1436b44198f861062359c7c30d6515463d085508ec71e7c2a844dd8f1a13723b0c78909b91d063c184dc8e7f1e2c26e472b8f0a137220cc76108311ca63b18418867b1d0419e47278e7e0cf214dc72b05351c5e393829a8e2b1ca414d422d8e2a08b235dc7170459003e35d800e8d731ae400746b38d66003a773c6871dcd033e0c280ce8d3f1a1434f4ea380ae3a8a096c1870259189634386248b8b1a242e2469d8d0a1a7234dc6850d351a663428698834b06140d246a18d0a1a82719c3711c653a1602d8e849ec3166c7b046e780b61b9a73cc05f1cf1393628e8e4c9f0f0d441a582fc9f0b055c00e4f5989c6117a249c0330afa3b1c1ed8493091e3d627c1c5ff0c213c960158f249da3081c7684f438af23d0a71ec39b1c791be637c833d0f361d027c0c2110b493dfe20f844e9efb106c22745958b2a198a768c1b704b63b427bdcecf0b493a1617c8e848ee71f2c3b94f258762159c7924f799d7e13ec095847c9eef04a427d4f07892a3c1a1e1c3b107853dd622a84fa83c706dc0f14f73820201a277ac05b05f2)) (q (ReplayFast.packedGroup 6 0x2f5421a82450b66070c51281390936294a2d9c9b9040a084c6078c7b0b2607ea1e2c4e709f206240c38e9d08a2433c018801f068a0d5c12985b3078a1d6c5a587131fe62e0a389c2050e251d6e12290d3086a15ac7a68a150f62096c3ad83c121aa2d4c1fc8c00a1ab07ec2c98610a1a709145ad90d31fe62ff2869c25b040a26ba1e2c03b006206240c38e9d003e08040e190d3048a0f145ad810d21aa2ff412d8589008e0a4c38f81e0a1ab08040c481871d3a085c10d8c17187216145e687990f563fc25e6c40518610f1612284350ad63d3450a8a250f62096c3ad83c1078a04e45e48b4f04360ffc5e650d3840216cc0188189030e3a7400f8b8b16961c4c5c1821704362e1c5ca83ff0b0a1e645c687a51ce23e9a389c25b0b12011c38981e0a1a301a475dc7ab1d752efe5df825d04b2303a5dfc4f909de139c27a8ba904b62efa867c18703120072866c385074d432e8658433085e2e2a865cb8d086a30c2864c43118ad1e1628d837b0f093f662cf805f1fb1073e16381cea18f02cc0c850c583ce0ca411250c3828e0cbc0c150c18ba217742af50bf91b6132446b50bd8a06392434850bb8d12170427d50b98796105285bc5451d6d42d629285050e5542ce238849aa1630b3c13c50af846a09da856c5db0b9e157a855c6370c7a157a854c5251d363aac29f50a78ab6154c32450a58bc21142851c1e71dfa08941a8860904e5428628290909d370e3474d509f8a0a424484ece6d0a7d426e2829091213339b42a0509789e213ac25d5095833a424e37e853ea1230db40548190a11f079c13a508d8aa615642f7861084f315fc0ea427584f20d2c13a508b81da42262ff8276955f0c5c1888aaea10f079c842cf8704e5420e36284dc895b194c25650818be2075c1cb8272a0ff140c72f507d88f204b283dc3771ce541e627084baa0ef015c0fb5075872614b4354507386ce0c6415c50718846027a837c57b03a140be097902ea0db0b24322506b8caa0a6477786a68c3f187c23e4e8981a23a22834c57b039d419e0f38272a0cb0a6418682b4a0c7073c2bf857b0d413a6e2928e9a89af143426b506183d2007282fc5ff01da117a256c46f098212b282ec42301ce027a82dc1f11df938363238e0ca0b3177c82bc5d30abd40de2949036a0ab0e1c35350538fa64062319c36b0c661a3a3eac46f0982194c24587d50d4d384629583930ca6384480c503986fa40e2828c0bd016e0072827c29d05a14136275844ea09715e41ee50498c9a0534180504783da0bea822c52d1e65410e278844ea083075c1714e5d86d6397434750398a2e40e281fc57d07b507e62cc81f8a07b3894354503b88ea04b23bbc6fb0eed40e63569028a06f194c35350358af6074a819c3710a22171c3484eed8caa0a640ec86a71dda0b8a818c3eb0abd40be31382d0a05b0764171502b80ae0072814c5e31ce5409e2f280c104a540962628542a0470e4c35390219c4e067280fc0a10b8e094a72ece5d056d40763ec8e2d1cbd406e284862d0d1d40663168e32a02f3944347500f8d021b043ed4fdb8e7e1f726efc3b9097e377a7e3c46f09553d4e32e86a69e670e3474dc6550d4d37ee6fd84369c2f0d9c28380b3032704e40c94e119ca21a9a704c59303f137ee3b386f68eff1dfc3ee4de78afe073a0cfc393033e1a9c6e2c14d0c9a0bfa6cfc1e704e136062ba803103a135ce2088f329acb00d40a54d0d82220002249c0571f8d000e249845d00051f0e3d485a48e33004c04d8e9b03a5125602b87c2892735cc0bf8dc5092a124c6868d65008638246cf87191b020b643d0471982ea35ca24ac4951bce124c68683f91bf512566b9803d0e32125269ec6c90e9e1e32646c6d300011c666b98e091b3e124c6868209041a371438c8e10892b35942498d0d1bf604247ed900f1c12367c2498d0d1aca1b243a784950f1a384224ac4951a7a35cc01e8003191a322c2b9840d1fee0f7422084591e0d12566b9803d092a384480b8f531c2d405e7048d9f0926343424a8e110b0e359410683f31ee61b243a7804303c6406480b8dc4a03338246cf8d7305b205d46c0501782fe35ca24ac5731ae600f47fb841b1ae615cc01e840d07ba12547fb80a1089d3d9601c8f649c3300dc0e84d739ae6386480b8e109eaf16047ab50179c12367c2498d0d041a008c6b28043020e1c247684e199c32000a80ac03b0e31404e10d81d2a0230d7430e82a89fb3160401f8fd8a01700ec2bf82cf03a5402601c83d89c134024704900aa01f124c0008d0c9c13085c6e2867d1c1140362c0803f07bd402e0018e111c33182470c500980063cbe2cc805f1e5d3ffe11d835c9ffb15742aa86489ee700840218f729ff3085c1764ff1821a00027abc03f07b9000e00186109c2b1ea479080008007124c6868003022237ea3b0c03d1ea50a563b387608007000c7f884931a1a323464580591bf60a540238d9f1c12100c00086cd1ff21dac7fe42959bf6124c6868f571c2a3fc42498d0d052a35cc01180650d921d3c1758d9f0d9a1dac0018dfb00b232346458ff91ffb379c7fe8d3d006e3d8a7fcc6cd0ed637ec2068469084e3a4a14ac0031bf601642498d0d191a322c7ed8295003e00940108de71a7a15d420683dd1d261eec24a84411fc13f6e2498d0d1eaf100c70442959bf63fc42498d0d00d2) (ReplayFast.packedGroup 6 0x20b40e949b996a22d4c1a6835316ae0bec10182d9138920b615584e709ea40541638b63169e12745b884850242009c41687c18f8204ea3e2c75b008a0d5c008834504a63f8a3adc04500be2d4c12c834d01a20d5c1388b4b0e4a0d143ad825316d6091408e88bc8eb71d6c06886cc8eb70804022805f16a62d2c046872500822d9c2c387c48e4b1c843ad872516951e2e011817f16f91d6e390810d0eb51c8602980448db32edc12c8c068d9b13e427782ec877f061c0c4803300390bb6302845e843b243405988c4808b1c84022417780620072035c357069a06240c280fd00cf11741394045830e062474e806b00ce314c5b38725172a06240c386cd003a007c61c83f9086205dc0228be882ef2e54629843107f21c947fc8c21041e2e1a033c0050c0a00140c481870d9a007400f84f906ae13bc1a684e709ea05dc22583bf043a0bb47f98f3b04ee12ec3dd8fcb0db21c94033860b18c1019e033860b1899019e27784f509760fcc3c58b9f17ea10c4022c04508d23ecc033478b8f1610c43058ba28f17194c48c46d989de13d425d84f909ce112c5a58b5f16b62d444dc8b6316ea10c42538918877f00143058177077e2de462683f918c10efe0bb8189030e0074002878b0c162e8c6168c73041e1b643658e7118c23134218803b077e2f623c5c78b00092e463268b8b8a5a408a5c3d0070db12db60b381828f17182c5bc46cd830e0624366878b1d3a2d7c5ad83f516c51e2e3c580050c0a2e1c3668b530f160d5c0c3834d031209cc5b6825b1d3a2d7c5a584f909ce112c5ad8431139616bc5474b878d9a2d4c5af8b4b0f16001427c8357030e0d3427384f50312080c5ab8e9d202a112c5ad8b4f09362d8c21884830c0a09cc5b6825b15311b363c5818703121c943668205041e2e0c6008bf91d3a008480a8bcd17fa2f246018431077e1d740bd86d317b6011403346cd8e4a1e2c00286cd1706011c5c38177172201a4364874f05d618145cd4b878d9a2e340c3818907f23a745c546cd8d9a2e1c600840318052e1e3668b87182e31642018c6a970f2e1c3c54c1780421c943844bcd98020fe45fe4709808e1c241754b878c0a0012366c7250f1600140bb860500422e1c02380690d921b343a7876b05d631647fd8c40970f30045fe8431200e00023c5c06b030e06245ca8b6718a6301c5e68c1718f6011c102810d004210c41fc80690d961b24738874f078215343c58b86982f011c102810d0042061c0c482eb0e223c8403483f9179b3a7461c4b91804200945c54b8788ba2eda5c0c03b21611d463a883ff17991d465af83f716b501ae035875116be10045b14751880e1014627406b8ea201ac5c88213030e06246278e9d186a321470d475182ee2d6c5a58b5f1c3610c40878f8882ef061c0c48e9c80d701ac0028187031219f433b86711d3a05da36cc0011fe243520bbc4e709ea305c6228c4d02ee3122035c005076e19f433b86710db2084c03546d989ce13d45ab8b7116f22dd40bbc5771e721864349906d093501ae002867d0db201ac73887a51ed234340bb46d9804a19c433b85670d963c8473887a907863da423f86d91d76161c3038c9d1e9a326a36ccc93192e3ce46474177971a31647b986d880d7084c012875100d62e1c70d8c1a80d73fc45be817700d601145c04f4f859e052a7a6c5770c323ce464b8c151cc716ec76f45598ab217ba642c75d0da63fc20e7c8c501562922002c005219e073c0188b6a839f00141a2835704a6433c01f8c3d173200ec0e78c7704260ffc7a6845d190a16147318c569e9b00141a2835704a6433c01f8c3d173200ec0e78c7707fe084c5dd8f730d9639c470d8c56839f30f40e790d31e99073e2ba84f906ae0d341008205041e302c612859303f6073c2af85c5092a3d3a7a6cf4d0d9639c45e88c3d18ce43241df50d387f2315a7a6cf4d18cd432e02280649e9b3fc42018c568f5b0fcc0004005a19e00c4867800521961eb4122834506ae094c27c84e7089e2d7c219810f1e99432e86990cf003e061c0c48b8d02223a745c590cb0ad60fe47c483c0a1ab04445c650d3a19e434c01f90caa1a713e4273844f021a09140308005068a0d5c1298f4d918e2f5622e811c8f63149c1c990948db311745d843c5886a1b620e7c35309ea3cec0e74005868a0d5c12984f909de0d3427384f50f1e0f14139800504021ec4109820f1e9a0d4c27a8b95170e15d42c98f3b17a93d3627384f9219e0d5c1a683c50f6200fc2288277068a094c08690cb048a03b44634bd58abe073e0e786248f63433c5ea83b70f612f563908b4b048a0d141ab8253069a0f1413b84f909ce11445ad843501da26e446347218062433a002c3c5219e00141a2835704a60954390803113732d2c3adc10f16bd1c863ad87210f5b00c45a54721848a0a4c39087ad1e9a1ec601f803116b51d6e27c84e717362db4122803308a2310421a89b900fa231a002c3c5219e0014392c111021a2e32002c189030e3a7412a801f000a1d6c39287b08eb706240c38e9d0eb601a2002c189030e3a7400280010eb71b2c3668e710e460a4c1228b8b0ad6432c1e04005800a1d6c3d8cb8b07f22e323adc24505261c8436b90cb01691c4e29390948b6701147a243c5a19e0d141ab825309f2061c27384f503123a74018803b08a20f146208b9b16da))) (q (q (ReplayFast.packedGroup 6 0x1b3602c8ef88d9300dc12881d4882310fc22184fa85d315dc73142e785d20ce417342ed807a3eba149c51908363f8206ec0dd042608146a040dd996a081c65f406b9ef60782020c05502e50016020800500d61b32020c04101ba2d8c5af8b67080201ac5a6810b0eb61044002818905da162c5a982591d9e3b445ad870d088e1c8c066823d052516161fd8ee080d701642c2806b01ba0104416875a8b0b010406e81170eb503765e88721179a0372229c1790975037606e800485db00dc3ad40dd831203142f280c68083010400284f909de0374022805905d9078e02c806a81bb03742c5845300b2078a229c0050d9a01020f1c11700d50376008803700890106030800501ba01041f98f430ea2010406e800507e63d0c61c83f918a5010602087c5180e011c06e81e318720094208800503121614008805908a62edc03486cb0d920944738874f019a3e6c2138f8e8b0b01b406e454f806e0072229c11118a5078e002818900721b62020c0dd000a062436b8041003e00943d040418dae0374229804103c62daa020c0dd0dae114c02081e38b1600e461840418dae114c0208411030e062474e8bfd0b0a011c5d6810700d22efc0f140418822010402f854e88a71b5c20887c508a601042a7c0590a9e3002229c7c50dae114c5b5cc01008e104422e854f9762041c2a744538f8a159c1db86d7082216145df8b6b0086078c083806883c71b24790874f0f52114c0f14b6b975231645abc0470f351616030806b18b203fc2c28c01008e2dd2416c0370b151f162c5803701b91b5e06e80370dad1e362b3878b8b0e169236bc7c501ba104400281870312162c36b8427088e044441680690d961b24738874f1d822ff43c6801d00b21e2a416c1870312010400e46d781ba00140c486d68f8b037403080050312007c01280230b161b645e5857b177609440ea82c504491e8636b844718611e2e0c48bad0db3111c36bc2510199153e69e806883c7301c6078f6917f90376030804500be153c112805900ba010439281e301ba2edc2028bb081bb104406e840517c62e34600802116d503765ca8be9180e1b64010808d01b9078e02c805d00be010420881e3172a2fa45db8c070db21e820f1c4110082017c02e805903c613e427786d708bd078e5d88be3171a30043c58021011a078a36bc0050b7615ec2cb855f00b2017402f804108221b5c5d48ba516f6161c01080690d923c843a787a91e2e16945e385650c322f0a36bc05f008210443c586cb0d9239c436b874f1da22e0c010808d1c362ff4002857b00221f1405a842707ca3a4a3c5c0691ee61e2a2a7c04500b2017c39280610822153c36c882d00b20f9408e88b0905b101460082591761153e1a6804500b20d5c02f82710e4a018408e88a888230014100882d08222d5c5dd854e882310441008bbb0eb520b6208820117761d6c5b8804500be20b25b8cb9b040215bc5dd80450022074c7cb8b71063e0fa43334b9b973608045dd805d00892e6e305841104022eec3ad8bd90b262e6a5ecc201177601140088fe30ade074c1a984f517b60b1c5ec482d840a20b25edc35309ea08045dd804500223f8c2b784110ba6157c312900b03052f663129056977700dc5dd4009801205525ddc57b04a20742208cbbb04022f342088fd517a3046c038804497772eec5e6c011005a01125ddcbcd030230845dd8203180d2f360c08bbb0422081c5fc4bbb830e0624028801c9733125c7a74005800a315a5b5c08d04b2037606e8f668f4300847b9808d01ba1b223cfc1890da300dc063458b830e062402f801c821313e427381890196031401c8448800b00145cc8187031200dc00e80410b162f646058005173200dc27c84e70312014c02c8b6b177604243cf8c3d08920094066823d04b2081436880688f3f01745f680591776014c5b580410b162f646058357069a06143cf827104b2081449689c907d2273c0a987a08f3f2eec0848bed0b162f646058005173200dc1008bcd18ee161c3cf8c2504b21e3438687110e463c841498069047a008c78482c517a12f365f68bbb18160d5c1a68353081a08841388c2505f6096416c8a788b17162c5e68b6a8b17014c2c54bd980be162e0028b9900db00dc867400580da2eec0508059000901b60368b6b0142014c002406d814201b42a7c05f008901b66058205014201b427c84e7089e10141fc8c77187a15cc7fb8011000901b604681050086302c0368bed00423dcc0f1c6c904b20372036cc0b0042010c2a78bcd1ee61b2c3648e710b161d3c0f182d300d9162e2a685870b1631dc6458f61081a3c6c61e4bcd8806319a036c043030e061402e81730972000c036817b1849153e1028c0a81bb06dc7aa874f03c2077406e854f029e1aca5e4c52d03392e8e2b1820d0b492dd63a890d118612dc65b88b74973f14441b886909737081460a4b879c560e9a5bec05f1fe52dd65ba8b4e96f306140da4b7596e2181c27784e7030a152c0da804500e204725b8c05900892d5e1028213180d2d4603889b8969f13e4277845e96970cb41d749b981d60472416c20f17f11ee612d87b905d51d6e022875b00b22d323e2c23d065e07523adcb4b0e4a0114020808d00be2d4c3ad8fa916cd1d6e022805f00ba0d34068835704e22d4c12c875b137206dc5a88b4b011a010400887c50ade) (ReplayFast.packedGroup 6 0x29843268529097d398e197837b0a3a39dc350863f0c6e18f461a8e63053a0e6c5e381e7211e057c17e80d117222542731c363070e28e418883a70e8e1d2471286f31cc543f636b909114ad3a0e2ff8e829cc743f432a8bd121ce398a86cca5714ba293c05590d89cc725445df89a4974b30bc1c3828f174a0c1c1978363074e0b1c3a48e4d0de6398a5d2cc2f0bc60a3c342838701fe2e940de8dc713fa3fbc1b186d7006e3ba43798e3d0e9240ac1d34ba5837a393431e86370c7e178c14783871b8e280c1178fef186a0d8c285841d014200dc5d2819121561bc43798e250e9240dc1d38a072056059c0f98efc9e1317c4784510582ea0692881c0a10315097e12f86a4a1ef19342f886aa985f16d487b80ff0d6216d45bc8363050e2aac8818b03053a0c8c71e8c2f063606d487c8a0aa2070e1c1888655074e1d1c712903717a22d2487189ac9f870a741918fc2a2031a8485590ff846e3eba315c62b13a143f651c8bbf15f543ee037844ca1f3079c5a950f7851a299287ac5e10d3d437e1b186d68cff168433f4f0981a23d2a2dac5b5060e0d941c383a70e920cbc784836521be3caa879c39f036943c601c849aa1df274406b893ca1db05cc0c150eba1c606d2874c1792189439664787dea1a3434451c50d988c60ee421c4ba586920d445d245b58b6a43641c390e5053a0e6c1468f2b03ce2f1c17e8b53029a19344a8852d1e2137165e88dc50335439607f81b50b6a43641468a39073e43a43788e251786439453050e9a1b216d414683650dae295c873c5370bfe03ec7a550e581f6033a2dad0d9051e16d2864c387219116d61c383650b6a06f41cd822f21be1f6437f9015127a3a2683a8e89179116d60de85b48ea314443a84bb18d861f122dac38704aa0d944f185b521be0e9c3ec86ff1786281c871893d0a5a2ec2871c1610349438680a81b4a1bf38b437985110f8a1a4405090dd8b8e3fba826c4df2099407e71686f306f214445e687c50d220d4480f50db8c4e38ca86ccf4d037a371a86bc68904660d7286ac5331e95434682289509d9f14b476750c98f8e1f4c7fccbb7191d3e160ae8f848b6b14442da4e41809e02222dac7490b6a434225fc4bf1c811ece6268a1a82af055c81d46bb81ee3fe2315c93d2192281a2e6c0ff036916d63a48e2d0de60de411e8e330f8a1b5c86a862b014616d435d87b30b9943563a48747179a0a5c377425f8676097c17150d3871e0672868ce2d0d213dbe07c8f6ea197061c14f8e3a9fe314441b890c7031d03d607a8ff0a193035c1c78c84a18f395c7194c7389d631ca815c31b205542f636b8af6a163071c77550a5878e42ca836cf0705a1415e5e686fea05f190c1684e2b9c56065a815c31113c5408e1a88272a02b057c0d24d9f8a32367a69ec5af1a79404e1e3844ca00f300424f4ffb9c5606727fcc0f100393fde18889809fe70d441a183571ea53fc6077801c9fa70a843124fcb85a200ec0e84faf884217127d4c29f00393e7671d82a10abd316628c83c718b212627cdca4505022a2a391c36f0a221c8c6264f8f948a0cbc7bd4f8982f606927bdc28b13d93dce11a801c9edb2ce426b8a5c9e7709cc79d82768213139c27c8109089d3d9e01c84149ea73ed41ae4f4f870a0e044c04f4d850e0a3450d4f43806e3c12770c3831dc13cee02b81fc9e570a3c14689be9e372a2c14289ec9e2f0f7c20a4f09865e371a770c38115013b46150835c9d9f035c0ce4ec18dae2ce275dc35d0466157a75ac3790575398e36b89fc9c3700e41ef4dc7851e0a1c4e84d9f878e11226c0c09b047535061e3849e85770aec1ae4d3d83ce021c1124c9d88e6126264dc2330839325e0508e8e99270e047244c8f8d8a0e9a645c5af0c213216295819c98f70e140ce4c77873a0d72639c2330b8931ae0a98c678a56066a630c3c718ad3166278844898af051c24f4c4d8a224242624c29d02be0bfa622c5f7188317ec2af4c3d853a3f0a61cc53308bd30d62fc85fd0abd1c660c487188e1308143844ba38b0e2e8a618c36521792ea620d8ba896d7148c5b54c2d8046432a612c1030789308628e90a4853706ec14d471583761c5238bc1bb0e2d1aee0dc86ba845b06e4116472987661ca220cc3b308312fb61b68bec97a314b45e84bc3871a2f0a60dc5311e95305e2988b828f8b0dc43e24c158a2a3df2319c5090c65303e1fe8f2a981715d48094c07840e3b42601cdc70cd619cc3388db8834b14dc0d246c98af61b22176c57d05d9300601f8fd297fb088c6c047bd80be1ef25fcc03f1e112fd61c98e291c4a14b45e8819b0c9a053425d4bed8a1e431a5f4c50f074e391c8634be38a5a1f1c7148e2517b706745ecc25d20e92f461c986a6979b0dc428886f31c5a063c8178e3297970dec0a3863f05a12f1e0f38efc978714a47a94bbf8a1642425dbc52d1c5238945d8c19b05ba1a9a36bc50f0dad06961cf80fb03492eb6292853e97533db42254ba5853e2d325cdc1eb0bfa396a5cac5230a0a14fa5c6c1711f392e0e28a854a96f73ad40cd47c1811a009c3e04b758a7e2dc675586a696d712f47204b5b8736367a5a9c15f073a0bea5a6c27304ee0254815482d86ca406a3e2c51103211e862f282528eb702ac582475183221c8e37d87d30d211b36366845e8e4317b434f46d98d8e067236bc0ab0321)) (q (ReplayFast.packedGroup 6 0x45c622f84212061457e23e86e69c33456470c4dc58a5a0e4c7148e251b8945662bf82d0a22341c400e44db89b6122286cc41b08be17dc8af5047873a411a63bc29d18ed0cf619e8ece9e9b3d347cd433d8e0a0cf2760c2430e4d30be2bd8fca977f0dbc80d47b38a3a1eca21ccbbf087245ca5dfc43922e11ece2f086a08ecb38945e8443988720a0421c8ec10f660dec357869d09fa1a6c2ed85cf0b8e43d43c282e107221d9437f81a9185d1d961708a570de61d948a890d9025e0b4415083e30abd10e63d9837b0d5e43d43c282e1143602a45df86f10dee38a43b381a91d821ecc1bd86af21ea2a7434d85c70f0a2a8c17089630a5a0e4c0ce915902160ebc21c8349076e0ee41688a9502fa16bc20a47b3a2221eca8bcc5c71fbd097e1c48e250e66097c377517782820b428bacf7d0892415e01c8f048f670b843d98f9a9c4f04bc0a3905314b91ece1b987b303520e4414082e120ae0a7471347b386e63b041708aab0f661bc437d8e250fa64064551814705a20a7454090450352258a8b8c4bf15153b0676082e122e245ce14082e1097e29128b8cf4d151545be71b8e32a2db146422451658a6e3d2a7adc59b0cc93b060d4916522da0a047ad4bbf86da2efc7604f5ba2da18fc5518bbf0de2389471489630a5a0e4c0cd814d17a2193432a8a81053a3d6a8b6c2e106e61abc50d8951071e0ebc1ca8e26a2cb06a48b2516b8d861f728b3c6e1027545961b99165072245ac14e9166a18f431c626516ba2ca0b841c882811c4d45a689a89ac9c4f30bc71390d0a2cf0a0482bc2e114ca415c61751658c4e0b8455590c70f653ffe27b809d08423ffa8b1c5770ae218328b0c0a912a1457e22f85fb0abe43042be8448a2bb13cc272849aa2b71bc41c88e291d9d45668ac8281050a26fa8acc9d10516286a8abce47074d455632b8f9d88de2dee2958b7a85c306f41704f1b9df200447754eb58b4e18425bcc3eb22750e660b1905a85c30e6475a82e10d0a3c6c865822f01fe071c0da8b7901ea3e7413b50f3857e38ea78dceb5073203fc8794eb58732371e6e38f1a873306f41cc45b58d0a0de475a84e70b690e6619682e107320de48a9c3970d5e0eba1ccc1a907311a7e1bc863d0bd21a6a1ccc39912c60a1449e43998d3e0e6288cc52d07260a7417e914b1e2319340a68f1087330b841bc86af075e0e541cc469f85c20e2c34f89d11d9e14b438287dd06f21abc2f183af0d3641ec1a586370c7a138c32a86ab0be24462307c6af0bc6183a34fc69f05c14546055818c8d3f0b4c1bc80ff0d5e178c34f8e73075e1a6c271834b0c6e18f412981c71dd60c4c88c8e530caa352c0858db0a233183c2e2862b8b22157a170c1bd0c560b8488c839b1cdd45361b886d6a2330b84888862b06fe0e5c1cf898d07362b9c88c914c9b13083c10982051b1145062f89074a2330344889c5ff04e942f63298b8a87530dc471c42e185c244448a042e18c560ea431583951cf20b821ccca81050a278a170c1bd0c560e641ca837f0696444c1bc82e11502260476786ff0de60dc43e291192179453e2f28612a277416435ccfaf0abd08b611686b8a23302843d042e18c560e641bf834922260de48a7862b07560b841898d8c85c318ac1cc837f0692444c1bc81d912c614b488c8bcd05c244ea8a7c9d1127a415c767514d97921c143ee9044a2430e4c2968f0f9e1e41d2315c1bd0c552bfe3298afe8c57453431591211cde453631585ff1cb5443e1c9910ea2970a7417d462ba222452c54582852222452c315832f13d9452e196862a976302845d851499d7a0d723a8c3710ea1451e86387c4a28b1f1c8a1ce25178545060de8f1a8c5706f4888862b1e3544fe35d8fac8c5706f45be862aa27b2d641088b68a2771bfc0cd462b837a18aa877c5a90abd18ae88990ef053a0bf4326862b0352258c14e8379179a1f645e8462ba1de444c0d4829d05f60de40b3828520ae18aa89cc35104a544ce75e8ef904a543be88981a921de2a044b18655208a44cc5c550ef83520a144f190ef226f24f489ac655171544ce3ec810322631bcc3e2505386e238e437d9052a25f013c044801301f944b61498172a25711f427d5129890a1f02893c52b07262f0c0a98f0ea24b0e4481b5123857a0d7288dc12f030544663538bcd0fb1407e1b8901ea2274444590832d037a282c8888b2122360e548899119224307c40f991210d0e1a240e4855ea24303fc71e90cb03121c9400e80c30f3d444e8888b2122360e5414e9113135a0bf489191211555448e326822f04e203445c55121a2360a748888b21072a0bf43269113135a035c5c5511f80aa3af2887c22f04e2396c06885f1221e2f2288dd111164206f488989ad22360e5c1178b030caa2e2c844c0d12111447679d859304e5446e5059119850a2aaa88bc27704e2166402881fc9f3b07242fc85fd186a1a1c7ce5115872e17fc73e5113a22206a45904fc580a23f12888c3a3097d443e7139074a08f05bc823510d890a1a3a885c22f1d0544261cf8e3a9d070e7c74151078a1a10cc3485103825e440a73bc5191c5d398e1b2868e985f25447678a1a974b0dec2f185b5858e1a8225fcc2f0b6a2e941468f4d1e560cbc1b183871cc6295c36b86f10de61de43a483a7062228e414e839b1a7a2f1c0f38bcb149e05340b382fd14ba) (q (ReplayFast.packedGroup 6 0x1a42914c36b04bd489e23b84fa8f93166c3e4522583ce444a87ec6ab169643f4171522384520d9c39352218a1a397a788c39b03ce0e4c2968bc71e220bf2390c37d0e41487e2f891fea43b0df41ae521b83ce0ca45a95219825613ea877c5ad21dd485e1b48f8f233d47461ba91d0a42b3c0424e52138c622d1a908c61d0c891be61c482990df1483e72a87488c47188c23c82a8a41b0c248ce45ed86fa17b457f8e4ca417178c57f869aa35f0e5c1ba91aea4132adc1b1919d240f195421c5205a40a2b041888ab6a40b0c5c1868ae6a4070a9417e520183ce0e6c8874f5989be3d628ffc1e723fb0e6c72d4efb870e3bea8fdc47b0c4932be8fb810f022232ba8fccd5b020e33fa8fbcd33021a33fa8fac01b002a031a8f9ce291c4a3a228f8c35f23b147be355825b05c547b60818b4a84bf0a6412f51eb8be2453a8f4c6850a3611c437351e78de6467a8f2c3091605478e8cf8e570c6547860af8faca3bf0dc43ec87df231e323a7c7c1391f1d477601680c6a3b70a8c17f4e398f8e1bc41b48e39055e38ca12fc65504bd47661c391d7862e0e9a3c1c5e10d31197632e8782a3ab1d1c7129036a083195482051d38b5e185a8ddd1bb044941061c6830d053214b45e88b8b20d61f6c06882270e6e410413851d186620eba8e7c395064a0eba8e6c5af078e10528e5c51d0bc23df28bac51d0bc2106c8ba51c98c32429c3325089969642241a191c6a10b0e6c0f3832523921c143ee8bd120ea19342f89084a3930c941c9852d1696066c068814d238b47145ad51c786623fca8e2c351178d470e2ff908ea1d343a45e351c18a6a05c479451bf8c9a3c328c7c371231d45e60509178a37b0a8c5e351bb806209e2172c38d0cba0b945e151b38af646ca8dcc1f104e146de01b91b58aea074a8d9c03103a546c67148e251b8a0d4474451af845e39543ec86ff1d1146b67258e51206d46ae81084f11d7146a637d87d31c95469e0b391a58a663ca28d1c573093d468629b8f28a33f0da42858139031d46761c083a69cab0dc428886f31c5a3952744c3931d1131ae1c58c6aa33718bc86351998aa619128cbc7c71cbd39563e28e550d2146562889193a03a41128c8c6f3031d3f5e01f8fd685671bd439782b2a31f1bcc7168e39056238ca8c6d18d156e0c54573518d86160c3c5604ff3872e0eba7c7ce65056d2bfe12984bf806e3f92250c65515fd10e63b2874685c319548074169894210e407f81b51f1e05a4134c32f04d105a67c784a101fe12fc1708a45036a05a41bd843915ce3fcc3d98b13231a2fb27f9c1690d0a10e431b863d073e3a0c88981eb1fe53e3e17084a11f1d46363788e251786438c58e518b9f260b425dbc38d176e1bc28c4c52d0726066a8c3c37b0c7e146c350518587262eda5e4c17d22d12d2e1c98bc8894310e41cb81690d5e0dec5a544518a32114427884a0a2d300c438d51618de245067129044a26f17fc7a5420b84163372889c0fb22253e3e795914082d344dc0b482e1097e3e3a8a0cf7b148944de1968168a1fb075c87cc5f121a3034413a50a39cde09d2830c47120430f1c73d4f6d8b961c8a77dd0e50d513b4e11a907099573dbc6554e8b88423f82713d075072614b4810471ba2b20742123c71b048d34862d486109a2f07ac13a4cada2d61aa22cac6891da5067e7129141071638a47128bc90b320344377822704ed05a607f8169033e06d2134c29d21f1067e17084bf148a2c8462686fb0fa610e426b90e7162505a6134829d06e610e41cb819f051632b450581e7178e44644d68595208e06840b482d116b600ec7b94cad86e610e41cb8cad075d32ae13a90af03e200722cac6272312079c5e38cab05fa05c42ca4cad853a10e41cb8373218e189c168817502fa051c8518d1699572f1c0d0908e833f0a741708a6506e62f3437f87d908720e5c0d48e2712a20b44296819f0c4e040c8c54599871a14b45e882df033509a621c8cad015217fc656828b04d20dcc21c859905c206a46558e8b01a244dc8b48efb0e4631342e386fb0fa63db41cb82730cde19ac10d8d209df70dcc21c828b0352034489b82e10e4631342e386fb0fa63bec7b6c35104ca0b440e181c502fa051c11285af07ba11343168f6c9df71c941b98439072e3b4413981eb0cca348c10d86791a753a2e1b9839704ee09d4857835105a2050c09e81471d1641845054e8ba0c2345e3168a0299570a2c21c9189230a03440838275043232aa656c2e122c229943168a5d06e23a2c2cc8cad0de21f1c87e91790d2132b671281a921a109a61b98439072e0ebc2cc87250c4e45848c68cad0c0e3bec0018245174234c415f810b06ba09a468b4cad8c4e45840d4918501a2040c6565185a18e45a68b48b02995b06a421c83970c4e458414591890b3209dc13a823703d6189c1459189231a15fc10c90c71606157c8b48619020e32b28b0c43905c2462c0819185230e439c8b0459981fe0b841b98439072e00dc78280c50b32062411a90af1da2071461a4ed18d0e3b428c6d0c70caa2c0a8c5d14714c946268638a0aa26f44dc4f15187a26a28e20fec1fd04ed166678280c5002e08d485781fd84e216640fe5185815202ac52b51838b5e18528c0c6f3212110e621c82e1065a3d328bfc653206e11bc8bec77f095545ee23c84faa2e70b448ac8ebf0c85) (ReplayFast.packedGroup 6 0x4c8627f90a89b2b08141098d94a63f182c224912b8ae60f7200fc01f037a44aa98ec50309fe2c6a98dce6b0d1d4c661bd87b3201944ae00f85af0c22171c00283e322560dcc1958225250a174486093131da209946c05313872a0e5c73c512b8a72007c2d7861108ae116c1f085c7000a1ac41bd86970d2644ac19782d1258606d2988c4c50996268a987cca3021e3382966c057226545ce14f81729d2f0dec85586a09b1326cc4de91271255346e85488ac834714945ba401f87c20f8c22d84570a72007c0d18373065a362468d860b082a15e474b83df22564c4268dcd890d5e0f8402c845b08ae18442d5806f1a3536262c581e29a370cb41b983ab0352346c272851f089a02547828ef91f5238ea68dd12b22e604f495d801d2266026c7e58ed10c85068e00f85390d62068c30885db0bc23c5a0d1c5390d6219a41f1860b0b5601bc0d18ce5836a336e96192c68347016422b93171dd6011429c81b502f605fc0d180fb01e23ea400e812d08f63aec384401f87c20f8c02c845b08ae0fcc29c814326320dcc357832d006e011498786110b8e4c4c925902f00b201141968373003e0eac0d48ed125d6099412a8d1b259a334e6c48cdb040e08446694cdb9b12336c1018ce49a37346c78c8cf719fa19cc6704f199dae043c65486731945346e088810d1a62346c78c8d1ca61f182c98753198a7206d407d81c70e114c5e28e8448a2570a7c895531589c23f4a989c015054244ac860851ea6233f248608ebf185d4c3e00a803721f6147c895803b22e544ae1aa82a122554c361b190cca6134c24448530b8c1616a42d690ff0abd4c265f6889c8333149c3638198a60f182c2d686b8a60b00dc0665303899e2c22599c4cf16654c064c392ff97da251a97ec94f1356172c4ce52fb817e00727cfc29f1f3d495692a928b212a0e3c4e34fe7853e3f9a2acc5530ab14be624786e6a5ef494c92c52f591a631ac46e52f39d264b8a978c891051249da977c6391dcd4bb620a83c7079a17ba975c013002203f2974c46516094b9e48a84651651279e4f392e7051e0a1454152e792020a0c46b49e79162272414389e6a5cb1a4445d86d713fd4b8e0a3849aa2ef18e48bb4ebb86f23aea87dd0fb0c212cae26284cb16554b860e181bd01994b7e6c380b304fe34a46538d2d07f2256a96ec6f317d94b6e4a5895d04fe261a96cd28d24ce00a296bc57907ad377e4c2898712ee26244c586571bbd386e2bc8e1aa4cf499c18d831112614b56946928ba4a64a2a92ac71324a94b4e146828f24c54a6e13f88cea17f49b494d90bf09960a0c45a52d1836a03ec38452cf80a600c404446fd8dfa066a966d2990d1b223c45a868d1175424e293909303354b2e05492c89ff70e147fd52c981662272161c0311c810aee16182baa58f06840c152c382864b0a962c46708c222ca961c13d0d754b062be864291534a0445452bf8c1616b41ee844ca57b13142658b16a57704f40a18f6ea56f0a7c95b52b989621b9a95bc13d02593e5e2ba8f9680ab015402b914a8d1b149c316868ca56b0a3449552b391b24ac613f88c6a55f140c28089a0a55b140c73152ab98d623ca954c4c514314a9e1408a88a54b140c2808b14a547119c59452a19f520d7294fc7450a814a762628a08a5370a1c14784cb13994a6693c929787c24a5626584cf121d49e626284cb123d49d693c85270a8149a626589171192135c4915249862222b26cbc107021633d2454c94724ea2562384c8a924d2492438449af84ba09646cb48a9935e22a2949c55b0aa6190a948c055009e060a341c4cb134d168e2d18682a51b4a34389528f850622ea946d095071e0e2c53b4933a51a24cc143828f12594a3644988990506223a499c959050a24ca92ad255251724cc4ac827d128d4a2641683651c914a1e2d79285a01a1052941c28724dd4a069408941050e2242940c27f051a224a93fc527070a1b6293ec28d24f7132c44f5277a4ee24ca93cd2571b6e135c92f5277928e0a2c44c527585022262939cb87033949c61c78712a4cf24cc18989769b6f2524266894c9b0f0c444a24709a4ce26d2014cd871b6e368c68f8ce300520434384526f88ce1194547526d899e132c583526b88ca27c2934c8d5138e0a2c508502d871240b2933c27d050222ba932c4cb1191498e4db84cd13754986281850109fe2cea92fc4cf133149762938523132a13344d1525b898a2b9292cc4c51315495e265899aa4ab4254929d253125a09fc495525385060a244a050958a4e0e1484a524b85a21864817d159205d22a692588bd051222a24d7c28d050e0a3c4d7525186c20d94467524f8b5e3aa2926cd4719c6040468f524b84fe0a0c4535249850a09f44614e899c4a38a4117839b1d11491e00c80110295366e20d80c11b35491622f84fb08e630d2776c30b1dd941a660090690c97192c22652438a363adc34e52418c62485a91fc1e701da09c2911c299244548c62bf8644a42748c49098adca46318bc918523d9d460bca91dcbf903aa15ec2244041a47201028c6d18d13c6276c18489eca3cb479456e52398036006407e42a985520d7291bc327075d48a631082a883270da42858192a32f48a48cb51bd82b246f2172c15305c948d61b49040a4670e4476751b1873646c2918c62d15ad48be1af82b6a45b14cc5fa522b86ca))))) (q (q (q (ReplayFast.packedGroup 6 0x42b47b08fd2874b2de400f8c2523c214dc3038f4b0c160894669926b0749478630385371e96182c9424edf88ce4ca26dac37b0d41351e94f87dc96e32dc42a04d1f8a4a41520fcc39d23c105be0fc81fb073a05bc7d64d03854231121d2c01f0a0a032c3849015073e033c1d2926d25a649e21d2c5431b661e4468d8e25249a0e94292909f13690e961d2828d206e26f2612cb79003e14e46818c250c1217fc2fd85f7044a07140d486b121563a5c270805f1dbe038c77a8fd29a0706a461285ff0e11309629b801f08be1844271842103524afa1e2c3c5041e340c6758ca7184a32f21e2cd471b46347c1e28db4a57f164429c90f39d2e1ac2858c5f70bf6339628e8e9696f30eb41978f890e1124c61bc90b104a51c661bc900d058e1eca00fc45d003d174e1c38eae808342a4498401f803e010466d85390d621c6411781c9072e09cc2e9841b0bca3f248b68593078e4bc22e9c01f19ca14e40208cdb0d621c641cb81c9257e174c2e38005028e071c1bc934307b6127c8ae90f28e33010429c801f19b61ac45bc93070b8e00142ef85d30bca33941d58718a523015c99b4719828e06f4975837925224d0c07e83db093e457438c53078082007c6728b7906f244cc0a39290a1d3140c28089fe9e773a4c24f404199ca2de400f8539260e01040da83730d5e0eac0a380f301f218442e3800503063cec20d85190bba17448749351053e44b29a8c2d10c72157c2cf83eb044a4d3e9a08172a1d30a748748e19269b30042254f3b8b8e00142ac934d1e76070c7d4534d8b2a45642f740418a72007c9838ce516f206d41b986af0756051c97592390c22171c0028183252203f404d8ed100824304896871b0b3e0892896c355053a44b2020c147252203f404d86110b8e001402092eb0fae457424f82bf06b901060a3818325da0f8434485bf1dc60102983c01f0c164c1c20d85191efa45b41e98f04a617119c14089c8a60f14e400f860b230e1ac41d5837319ca2de498380f921fe4d3406580451fba051c9a78ea31da24c2a9a7c27306a20b4431c930a9fbb15d47ee534d8b4e16ac6458f3b1f9618e42af4f3b86a20a7479d5307803e33945bc92eb0aea4d342d783db0b52051c24f92910c7203f404d9306a69b2de400f8ce50a72051c2ba860b230e4bac35883730e360d441508faf0c554d2e1b88a46a69339e41125341802a0a7c0a0871a9e33044478c4ce583522de429c8ce496f314e45bc9340a68f42a44a25345a152225a9a1c05907c63af4768855e9f3f11d47cf5341875a06d2977c2a125dd4ca699490a911e94cfe1ff8dcca67b42a4460532d882a4bb41e786890b7e4a8263bc18518ed2fa61b68be896f3007c29c83ad16f244f63588cdb8bc6461a5bcc3ad01f60cbc3844199a27a083c1098c22803f066400f8cdb16f14bc60de85b0a577179499d4cdb837a3f242c881c90b612de666d83ad03320de435783ab16f203e4079822f0da201140e38ed125763ea48174b7999b64bc40cc86af0756498400f80d1265a4cf430885c70bbe001492e805916f14976988925d24f24b1499a533d86f2182c99dc05922654cd63638b4aa65b4bc466d8f1b0d5e06641d683ab003e4cb25bcc3791d7a3b445bc532d86f201640228ebd226606f476881c90c16190c993cdb3264b49ac6d752f18352336a973c5250a814afe07986d11fdd336e29c8cdb03694ad61b1819099b714e40cc86b10bc6007c30881c919b60cbc7ee52778a0213fc5875275a1522b7a87dd27721f60a3c97850fba56a223a651c57b0bdd08467ab844c8333007c29c8211033245d4358837303520cbc1d58f4303864afc65186110b8e0012651d2bf0c2208947518ed119453f9e23c8fe683330664357853904220cbc672506f918e118446247b181564284346c4cf1491066610885390d624c9c0d4801f01a2066493092690d1a36dc3d888909b6f2fb437986fb0f261f4c2a184d708c24b9a346c7b11139066629c86b103524984197868d258a24ac8508db70a4e06642a0814d0f26060c716812f22a24cb2495d26124e91a3629c86b103524984749868d0a861e4c3798e2d21424cb4055914d1a4e29441dc8a5e8d1b119c23287b11321084629c801f20de45d4358832d06e60eac0d485051e8643ec2e3860b0d1a4a64108892b24c61c8c26789f892574cd49928cd28d1b14e400f906f22ea1ac41968f4321f6171c30581a901a236cc34693390a861e443c98e290de642845a5892a9947167c8604211821e4ce40888ca90422328a99cc46713f21c8c4db5337a0ee3ee480152758de61bec3c987d324e94cd61458cd31b6e3a8c29393338a8247cc3c85269a4d2499426587d1122e4cc63618beca65b296480c8a529edb498c968828113a63db44e55119a232223a992c05726594b4626588b4a0df41bc357853925a144760b3914aa0df14e4358832d06e60eac0d4911d0c2215647968c2f06a20a7479d92eb20dd447629c86b1003e0cb40d483ab06e64c941a8829d223a4bac7f152c588ce11942658b22a4d74b1493588b0a65f11ec817532d83f6156c9964db39b66083c1088d009b67338c1098db2a65b015c0fd90770aa60a743218fcaa6574b5c3085323a64633d40868d2ca653118485488f69e5b15dc79685eea64f00dc77b53258aea16c47e5855b0c854c8e088810f194d) (ReplayFast.packedGroup 6 0x40c0858ca483a330e41f687ca80b7016c35840e389da13dc22f405b8c123d642c8860b1b2a31cc74b401f83a2340c1d683ab04760f1402d83790c0e17dc2fd85ff037a038c00f8b7d19a6141439d83c9079a050c0a3813d13e60fb4772801d0176094a1e6c3790bee17ec0c1816f038e01740fd82bf1fce4564772801d0abe062476843c9a4d607246ae855f0c3236ba1e2c05b06f208ec2fb85fb0bfe17c40e88d03075a06f41d580e3003e10541f083e508b211545be8cd30a0a0f141e390b90792157c34382a1219e0d74772847b027a04b427d814d088a1db478c43c58bee17ec0e4900d0abe051c31c816e8477074402d8d03075a06f41d586af01c6007c3088fc91de62df42e38cd3000a43a411d926b0e7614942a087910f2638a43798e2d25ca0cd41b888bb24be3b3c4e9423b86f20f8c82c824b1da1074602d859103a2072497841d18a72038c02d801f0c123d642c881d107560eb477983790c163ec41f983e107ca16ac20685af169e44ec35c8b7d1da23e94971850504621b440e38ee5027a04b40a6823b24f24c44293839324c10c76088810f193d08ee99183c51a2907463058609039244ec2ae90f280b7074429c801f01c63b7c11d8607230e17ec2ff8609028e060c358837300b607ec7f3816502ce07fc669822508aa3d846ae926b0a320424227912d1c31016e0a38183082a0f841f283cd079e0c741128c450c72016a18ed3410e360a740b9423b828e060c7ac8fb100ba127424d863f0c8218e43588373075608ec18e82bd1ec201743de82251d3e4d3a18ec7bb057b14cc8b8423b878e10341e780cb0c2216fc022801b265907ee02e83f083a314842fd85ff0c0e17c47f18edf01c6007c29c81b507460dcc35783ab0a0a074411d8109057a0fb410885c31da231140e281fb19a60c7439dccd31b2e345218ed2d124c60a049858eaf072624b215ec607021217ec2ff8edf01c6007c15e85c31da2198c1678c45038a07ec6698e9f13e6346c6c4930b25a50b3e00b8011018908ee28282cf063a060c097823b24d24b1449587b103190c7629c851f019605940b3906d03fe334c1128f6c859f032c28282bd8f7a3cb211dc5390a3e032c282906d057a0a7429280cb264614fc83787931b6e2f3448e41d18a0a3b7c2fb85ff0c0e17c4071801f07e610541f083e5201a109c85c8109079231141508ed10b8608ec00d81d1059e49e49888393264a3aba167c2ab1b664c8c8888225059e39e4169831d08d236ba0e8c2ab03060744925814d02e60804169873b0edb4c4429383931e1d1cee991831d08d2357218ec76d0ede1cec369831d0002338a15ec12f057a2de237ec6fd0a812de60658b790a861e4c5e686f3119e2474059818c80b7060c168805b053a45ca888cdb316f24442796ccd3044a27cc78ccb791a2914862908fe31dbe038c00f85391e32171c0da86af0756141479680cb006e106c0628c39215e1ef4669822513e6446499c92d29e5b3d647968e8f007e412a796cf2d24ba30e42108ca2a4bb1ef4669822513e64c9a7e3c59f0abd3c667f186108a433f8c76f80e3003e14e41f1841507c206d41b986af0756184470d900d1e96430429082a124ba3f1c78c9278a4c3066c71493369e333c646ae4fc78a0a4c8c29f8fc70f262f343298926a4bb141432686671f8e49e49888dc517161e449424fc78a0a4c8c29f87910f261de45e689271f8e248a7f1cedf01c6007c29c86090c163d647f181b50d5e0eac92e841b1efa00dc98f525d8a0a3d6474980cb24ba49848369299258a24ac3d887c521220634693848314bd4986299829d02ce0bfc2ba865f22e149763de87bb00ba452c836927924ba4b14081810719493f8e304801f0b223d643058edf01c614e41f983e10b5610342d78b4f0d7206d41b986af07563f2c321855d1da23e9428280cb24c249e498885271fc6428c6e293378f221504992c10f0216044464f4fe38476004c7f152ed8a4e1bc43798e290f260674942c10b0a8149860659323078a444645a88bb111e384445b45bfa5da16fc888524d80720f6a88ccb7d1a2b446468d4b7996f232f40868d14a17f30e41f84e1b888e386a836cf7d26464984994933d1bda09146964fad884630e235cc35105421ae276fc3ad1a07038c75247198bc24a121d2c2390b8905be1bc82d10392340a071d24d0c121c6400f85ff0bf6038c0de816f19a60e940d48ede9b2f365c969811119793b7e2fb85fb0c12181c29c86b1216242ac9924719874a493407186070bee17ec2ff85f1003e14e41d686b119b642c474b90ab09c213f40e481bd188a3f4c7b08fad06fe0e7485f89e71dbe3aba1d2d24d01c60de43048537030a007c29c841508aa0e9438c83cd188a1a1c150863920d91c6692686090a72181c2fd85f7082a06a43588e970a3a40321d2c3ad0d620e9438c49f3a66e27cc25e89f4a66f13242618a00a60f00fc1ec513b8abe08cc89d524d803e038c29c81a90a6e4932969cd971aa1493692686b0a57f178c3084d958bc6164422f84e308423a5a66ccd951a02081c66c524d88be10842f184e31b6a178c8f0c6110b2242aa612c55307e12de60818107194d038e071801f0a7206a41d2c5370d62461c31f851b0c0e117c27881470939038e0d48539003e30948f086070a6e117c27886b10d260e942cf805f01c6)) (q (ReplayFast.packedGroup 6 0x30146038bb49c47159c2b28c4680d7012c103825900d5014602880310432022270cc57d185d01ae2c3806a97c70e1c2818be29bbf132c27f8bac9b6f1d243a68db38de638b43a287b51c653656188919c9b13106c74a44bf858e12fa6c0c03d0e3f00cc0c142918e3e0a426a3cd330206356a69ec047040a01a268dc4bd1729345687290549a0714946a390549a03394482a4ceb89e2138c24c4cd989d2152a656c52516e1327e28c84988a7b39b429e4c7386ee1a6a617c5131c5d2f8e1b28bad03461e4c3ce8e2d0d8a2dd6731866f074d2d3e14e832320092cae1bb86af21e927ce2a1843d23b117562ea841c935f179c31d86a092570e4c81b47d586be475a3dfc523098a14fa3d8c369031d1c6e1c881a28e33143c8a84697865234f222bc36308ad19a619491bc82af04fc0ab460181e63b4a2e2c60121fd0d161ab80050b8e0d1412945c38a521f5222dc38d20d50f3e1e783c59f3e0072160c38d14ed016e1b1805a85770e0c5f1418d8a4a3ab429f416f99d60fdc680404186de1a3a014c36d0321007e00f80290c0e17fc020816f08ba14e419686b1064604740d383a1049216d20b7c02908ba00a4303853900820cb435885ff003e04740d390b10a720cb42e18323074200dc33480cd03120aea020c02908ba00a400f8539023a06b40208609038617fc0de85c3038a08942fb85fb0c0e1ac4334816f03da0b040c680cd1d3a0a7e20d9316831b0dec0c48e970abe42ac179931482df17fc73c4041803e00a408e80a1034e06b42fb85fb0bfe182430385390d6219a48c38b7d19a6149402080b7017a141414f82c102de14fc855801d263210541f689f282df1e4c37985f70bf642ac0b7812f03190a7e1bd83a11d2e139c0e48249053d0106014801f0bf617dc29c81ad0d620dec02090ab0f65010600f8029023a17fc2e181a70c12181c2fd85f70a7206b43588b7d19a614948c3837b0cd217c428293050026005c00d818921563a5c27084df00820a7438d835d263204bc0ba837f082a0c043268b7524da1aa48b58e1e808314142e185390d620dec33485f107420d7476882971ca6116c0ba84bb0a4a362402092bd26220d841c383c520ea08a477740418f62010222dc5050142060c22d817307c249b4931852506c20e1c656819089f30cfc17f445b8a4a14fc3c88e2520ea4a2a22bc36d26950fbe5e18976858304f40ac8182853f4a8476883ef0abd02fe00b80110199025e8548a2e80b7455c0c840298a7224ac358801f1a0602fc014829d0646016c07580e7012e059c35c818303a3050c00e4097803e14e449586b11a0602fc014829d0646016c0758117008a0dec33480970bc6094c30881c706963d8c17d8f8702ea462a04bc01f0a7224ac3588d03017e00a414e832300b603ac08b804501ce025c30881d1250e1eea0e8c3230a721ac41bd829d0aea19a47e586370d2a115c22d40978a721ac41bd8693185e0b440e1813d0039016e08e803700b603347d6809680b7016c95f4097806e3d64066809703a2182c2c88faf1d2d07461bd86110d2630bc38c87bd044902fe20d85e1262e14747be80bf0c2215cc20683dc805324ac00f81a70a721ac468181d1074219a4014817b065e0a7c29983ed0d720fac1f082c1022e115c02284f92002184227cc697244e42b2160c3eb0a660fb41bd8f591f62047461c84bb09f210843328e971da241447d5429f80520cbc183892b003e069c29c86b11a06074433382c101a203ac08b8045053e182c2e281c9058e36d42708fd30b2244ea2e2c5050b890a7e1d085390d620dec33486110d2e173c2f18d811da20d7414f915e858300a429c892b0d623d64160860b058e36d22e2d2d5257a4c441c98b4b1c521d1c3df42c1803e14e449586b11a06074473c8029065e069c30885e30e3231cc16089f324da0a0c14492a8858333644d74029803e14e449586b11a0607440d38d150c160b042d49287249e171406880eb01ce045c0ff81bd038600a400e86b9827a3f9a014c6670052133c59540298a0a4a340148ddf25be4b6a2e2cf59023a3a5c2e292e085833454305801f0a7224ac358837b0582016c0e480eb022e094c0e3835104663f742d383e11dca157c855866723f50b0668a82c107c23f72160cd150c16340c00f85051256069c29c86b103a20e841bd8669193e169c2d58b4f01d6045c02282c10d723f2a160c37b0c6e1a5468d829f058243b268dcfff08b7116c3738f7908fa04a60948182969f047435c8b4f260a025c1ae4c9f9d26346c068811720ee4b6493689f32622327c93f4d1b9eb2164478e8db49a2b24ac00f81a70a721ac468181d1269214e4358837b0c221a4c2ed85e30b9e14147e582a1206218442f187191cf2334c4f99255135f4a2c4d783c483a30dec07682751eb20474851859f2202182c2f085e30e32070c3de80cd00360742681c01f0a7224ac35881470c7e146c24f849d08ea3ec407580e71d3931ce28292d525ee1494639927f193e362413f83c4993f0a0c1448a1508c2284a639d25b0716067438287dd1d352de67128e9a925706b400f45c58842025c2e247b18f6214fa3e5c0d724e11ec63c88e2520e91db672b84d68e771a443e8874517591b461a88bcc8b7f2f343e283511c45148615086390c490f3697a88928793035c86943c5939e449c4e2423b820e) (q (ReplayFast.packedGroup 6 0x1dae33c85c7058a1a2434386110b2e157c2bf876b182219dc602476b840e161c21785630b4a1e943d187a71ce21d3c3b5845d176a0ef4234810b17891e2e3d086890d0e2da45b785970abe15fc3c547a18b8e1dbe2f886108eab1d5469e473d840a04340238eda8b1316245c946799732315433c8b9918aa1a2427b835b09da13942bf87c90e7a317c3398c1c8e1f1a243428ca28cf3317433b8c5087ff15fc1ff4091807602421ffc0010d0e1a14805915d0c850d1e0008347177613dc2728448868f000427b84e5269a0d641a387a0858b0fcc162867907fe1e6438783f30cf20ffc00092cf06b20d1c3b7479980024b3c5cc8359068e30ec3b7cc01204e3a4a33cc2c5173219e461d870d973216045ef8c09000230041028baa8cf30b142028407186e19e43358a790e7a317233cc4ed09ca1a2427b835b0b021f2462f45898ce619ac60c873d188d0ffe5cc870d16d1077e5b78b5506b20d3c139820703bd0b1616283b70e1d0b165cc8c5507ea31920efc25b138900060ef82c5043600042cf84810b120ffc5f08b6887ff0ffc1fb8b608b132d7461d8405186500061628bdf0afe000410b821b18aa307433c8c5c80030b14000857f17bd00062c482c504362ee43cc859f09022f7c2b0820102221dbc2348001085e3c843e18c3a8edf32343b74b65804a3e9a3cccbd717721624162821704022f942bd8c2716ca1e625f2c2c517bf1a243438fc697af0b1410d86890d0e31e42cf8bde97731624162821704361a24343858309022ee45eb8bdf18f12f5e162821b042e16242c1848117721a243438bd717bf15ec2af4bd79d9e309a5dccbb9183230ec33c8c46977315343abc025085e0f043ab876b022211a22c4c2c5042e086c0ef86890d0e2da45ac859f0abe15fc33c8b72858b16241628ba7980a1a2427b835b09da13943388c130f9215fc5d34bb389da1604272868909ee0d6c3e48c130e7a19ac6084ba78cee30425b2c1111c291e363438f5a8e1b2d842008b64858b077c16285890e1a1e2e5b987118cee2d92386c73d174d0b16162874f0f461c4479085890b0e2e9c10086870d0a1e3438685658b021a2427b835b09da13943c5856518de1f243388c988f1b1cf4023878d153f311c33b8c368f171e2c20285a48f171a2427b835b09da139462e87c90cd6317a162c0470b1208041628405180e0bac62d845d17650b165d386870d0a1c3410080470b120b143c587a91e421e3402382010b120b141758c07188611745d7478b9c4608043c5473d8d0e1a1438642c5808e16242c38ba704020bac54f8c5b02221cf416382c519222f5c2b280230f5716943d58d3c8e7b011c17585810d1213dc1ad84ed09ca1cf43e48c948e7b011c17586870d0a19ac39e4a9f8b2e120239ed23119211c3616392308b132f7c5d3822103be2da46048047040231540888a9f0b12117463e45898d0a162412d82eb0e7a1c341d1876b08d614e43588c82953f2e9c1108c0918aa1a241ac8687069e139434282711772038c12c85970902157c61d857b0afe071463c8fa518fe10bc54f862f14d92f7e5d3822103be2da45ef8c3b17c30fe462a4bdf974e088460481df16d208045d58bdd865e2fe25d5c23d0902011c2cb8c7d18aa04443dc4ba783be2e641124aaf955e2b7c1868ab8973315d4315c6890d0e18aa5c9c68909ee0d6c27684e50f92312a5bfc02100462dfa576c03f17311e361ff8f228ea7194c53f41df8d0e0d3c1aa8219043e05e417d8f5b03bd1c3e3a98c3707ee31420efc21906aa0d3c10f817905f61c3c0ef83f3044600c41ac84ed09e6014c25d8eb304e6038c08c817d025a007404a8d5d0802301460f8c7118da2e4c16d825b021e234a3a9c3fb080230ca387c223043230240ef821f040205e43a98c0918462fac1f9878d08ba31f42c4817d18ca2f3c38784a5094e3c7c640478d9812308c5f582d906aa0d3c17d835904e2038c344868709ca165c240855f18aa30ec2bd8fa518f210bc53d475384b61e320efc2230432087c0ef82010ea61d3c6118c0915da05e45f54aed809a0b6417581dd0f1b3bbc63e41df8ea61d3c10f821904021e343d28e7102f22bb42c38c0703be01347f682eb1756117461441df97be2e9c5f381df17ee1a2427b835b09da13942cd87c9090215ec2bf8be117de2fcc1de8be483bf0b6c0ef825b08ba2fc2576c17904322f7410f8bfb06aa0d3c17d84ed09e63a542cd8c13180a12ec25382dd010e2bb274ac6890d0e157c2bf8ede94f319cc3388c1e8ea71e8c3a9821f043208043c68a7889031a2434385810abd0ef62b48481085e0ef253cc2230432087c34484f706b613b42728e95187629e464087c90ac215ec2bf8c6518f231fc24083bd085e315253cc2230432087c61186890d0e0d3c1aa864d05fa29e42af857f0cde31fa777c25908ba2ee253ccc0905b60d641a7859704e631f412d808714f13a566048c230d120d6427b868706b613b41a784e506aa160420787c90abe320417e859705b609cc63e825b14f11e3634484f706b613b4272878d0b021f2474a478d9dde2fec3c68c189ddf1a2427b868706b613b42728eef0f92157c2cb8f0f0ce6312a787cf690ce63252777c57b0afe1e642c38edf8cf230423ccc7991d9f19e46444ead8ce6304a74ace95185719f43388c2a9d2b307c3398c70976b) (ReplayFast.packedGroup 6 0x8bc1b98ed10002432c0e48c35006e2d32603c0011c7a0e5c71d822f037a071c6038fa901e607f2606ce6f0ac130260b48912980f0dcc11783971fde15ec7688c351de6015c2b0406d80da016402f8270980b03d413b4bff802e00440634bfb898245525c3cb8703352fde0a38c2e97e70a7419182d097e3143c055805a97df0d8c3ec87dd0de61c148f6819097d70d448f945d5846e1752246c4cd0772141c246443b8a0e0ee421d416b88f205ac25d4be7a06e2f9671087c297c314145d64bdf8a4e0f2237ec3630dfa1f0a5ebc14d17a738a470e4bcf8de638b41d48e3f0d1d2f161bd869c8917142c09c848a977b092c127835c80f3020403c801c88a318fc71742e998021142032c2e90b7618d42f740438b763102010c0430042019216ac12505aa1c5c3758154977713fc29f47c187521f043e24bb38a5a2eca5dcc6f10f8e2ed63e28b9f0142171c60a4bb3872638a47128b4b0d522ebe06885f118352eae0ac816316e509e601b824d059a09e25d3c2211f2d2e8e0198053081e0fc4763829307b52e8601d8f628b0700c42c14b9d8a0614940d1853f066a4c6a39dc5030e752e6601983d883ef3ee417f81f689cb1a1c272868509e61914323857d09352e5e3238f0109352e4e22e86109713154c3314b85870a0d8c28292ed03212dfe238849896ef094c04a8e8c80ab0e6c1178e3d219606241a28037003a01548dc4b7381724bea022c06d00892dbe5898ad30e1e2cf2218c43116de34b42178d2896df10cc21a8dcc886337b469a84311bb50cde19b83a693e70d7c4f94b6b86463f3a5b4c30723612d9626281a296bb2eb45acc7911c4a2a7e2928a9e96af0d8c6ca4b55873a057c1919002953f194c82a4a798c9a2daa21ec505175a10f43e149f1a12a09740c647c386c60b1a18fc395063d1ee626590a88b1314942c4431f863e400a3d5c4c5213d0cf61c9833c8f5303b413a47a78a4a427a3d2ce5109ad1c461b987108f43028408e424586da09140c8453d8a7a467a3cdc43d074d1e661ce8c488f17142c3188e428edf0df42f1869a8edb0df4814448ba33e1ddc245476b862e18bc1b28e5f1cba1f4c19c8c8e8ebb146c3abc6af0bc641ea3aac6af0f091cf671b90cc8e1f0e1c3874711863e3ef2369c3730da51c3e1af91d523b10b9614c830d05c91c3628d849a8dfb391c0c746d3853a0c7c16846cb9cda150a33cc391031919ae1c381a28b1311942a045838446074a2b5c1ab01f9159e728882c8acb0e5c7654561872e396a27bc51709db14bc2a5449582f235da240c52707161bf20efc1df07510ffe3b68bec87830c8c88e43bd837206ec3934359815637ea1a3c79317590b1e1c383a6858b0c6c02d421386e21bcc71691070f89077e72b8b9e833302843a840e3805a3d9a032c10100c9024631f8b4e80d7126c81f849c80d3166c7934047807e00042c58fd88003000433c402582d222e2000c0250902166c000402386e239245cf4001808e0004615834718d20244636860718e900060348023004a160400084e509e63ac403540918be2008c0008025081e4b3c08c80e280d300942c08ec70045011e0118025076e103c3cc4023804a066438680250b022f7c0488bb3004a12040008fd703321604109811109da139434484f706b61f2404882c7068e160c1628047004601a479087a90ac9066600080251fae02441638b7317321c445b44091804a12042c080010d1213dc1ad84ed069e13941aa809116b22e645ef87c90b2e2da45aa82fd16ee0b6c0ef4091804a12042cf80250e1a04441a380010b4206640488bbb0b42044401284810b060004600823d0b020b1434484f706b613b427287c90b2e0d641de83c1185219ac5fd43c19d5a011c33987b9192902460008025180208f42408c0d0b2e011c3dc8c868047168401285810002008c1de8bbb00062f4c3398091184d0ef60128581000200845bf809106b10d1e2e3834686b32e5c5d0867317110d1e01284811732165c308406b81221272012c02517be15841a38b9906b219e4162806b0eae30ea035c34706b219e4162806b16ca1d7436982131a1901ae0128bdf0afe2a7a012c34717320d6433c82c5004a158c1de8bff00d6011c5d7879b08ba310a1dec679068e0b141ac8b99004a2d9473887a517462e9a012cc3b181200942b5842f02221d541e0434797320d6433c82c5068e30fc63c80250ace0ef4606820d0b0e04443d543bd868e1a1c34483ff190e165c2af857f19120d6461f80250cf20b140008495077a2ef4088804300d21b2c7388c0f18d10ffe1a38b990edd0d1e1ff8b9906b219e41a382c500021a1c5dd857b0e1e41645ef85970b1210c45cb8b9d170a159c5ab45898af62e642c48c3a8cd7096c39e43ff86b201845cc8415068e0b1400089f1077b2e641ac83470d0e084c1028c7918121c3c2cf905886b32e641de8359068e1a1c1ff866b0cee19c46448c990e1e166c82c466b8d1213dc1ad84ed09ca31a4637857b0cd61f246384359877a19e41a382c500021a241ac8687069e31e461d8b69177615ec5cb8bdf0abe10c46048597021e31f4139825b151e021446c43bd8cf20b1434486870f421e2c3b58c3b18fa165c2af857f18fe31941de87590dca05e40be818117d62f3c61182b11ea11dae3b58c37030219f460c476b8ed6171c30880011e5d)))) (q (q (ReplayFast.packedGroup 6 0x106c7f084710312061c1f687fb9cfe00741e9849a8fd306bc3f447f797662ee23f4c7e90fee13343fd47e988fe2ecc5dc87e88ff710dc34c8fbc8fd314541c281af0fee200c5d983590e8e1fec8f88c070fd11a6620d85150bc21ab48e593170d3200e471847ed90661f9e2538bd08c07106c28a81850a62069407d8c1b0c0607ec259800109f5102e1ed8b7e85bb0b74205851318451dc6356854a86b3131c7cb42dd835610dc0d78359070e14341da83b30ee214b46e188330e7e1cac26e8307029a1f743e886ff0df641d45e88e331696437c638864d05ba09743f682b10fce3f3c3f4477b876a0ecc39f87dd0fa21d345ba8bd086b321ac1ac8802881706ac21b840b0ef6218c0d783590fed1dee0d78507086e0ed41d983630ee214b43a086f10f8e31c486f84850ef61a3c40147719f8e2022205c771101a14b421b886307620ed41d9850f06c60d643a0872b0fee1bc43af87c70dfe4ad45f68b4b0142207c068903911060474030910708151dc62838437076a0ecc2848771103a2024296874118851dc60d787711f8f0d643f047718a0e0ec41da83b30a5a1d0439587470ee21f642448bd10cde1f0a1acc46306b13ef63fb850910053eae2968740903b10dc43590391039370e1da83b30a1a420c410477f8e8e47c2257c529206e1dfc25744379b8610dc0d58c2710253e9e1c38f96891718c42454f97876a14a4329917d206d2ec60d5880a83330f1c5d8862718b233ac2e381991d71370e0d583e11b8610dc4078f8b8a223e2a7c6c31125113e2e1c383b5076614a47b6c72b0fb240da797c6270d22171c62c4ec98de645326e1c1b1086e32760d5880686b30ec41d990df0a1e0d623f2c3c71b3e3adc2f38c9d008512be1da8653095d1dee1da83b30a1e06bc3a086f120722fb43f24437984e1dea14ac295086d20ce1da83b309ba1c1c0cd482186ca43323bdc77b104214b476488330a22208242fce290e0a1d1c3ee90cd0cea4152419c3b507661d0439587c70fb2398c3368bd090431dec0d781b11006217c1c283b5076614b4410819d079203444198f2f1b861372797c5310a1e44dc43b48218a5a0e1471487050e8e1f7435386750f851dee410877b07c22222082c3b50766137438386fb033a04140c84f2d8362215a410cec90a1220840d787f717ef14b428883b5076613743a086fb1772437c436486f810a060a410c77b0a5a3b2428888209077107c73f4821876a0ecc26e873f0d8a1bec3e88e632456397c31385c718b220845fb81af1076437c3f4482190de20f426b814710420de45ab8bf310893b2629683b5076606bc0d887ef0a2213743a086fb17724534428450987620ed431685091d9220b26e1c6fb02064ad25bdc6570716054c5bd477b8a560ed432984ab0ef63cbc6cecf2d0efe24aa5bac365070a2dd2685c169125108266e18d0b041236722a7c3410546153c7274f698736079c1398c5b06a20c1c7884f67a5462d027b1ce291c4a2f627adcf191ea339b463a4f358a1a1622797c3b3076a1caa116c1b9047e08b2796c4d509a6194c2554bb18a323fc4719812f0fa22ec47c54f2780b21eea791c503203a3a6a192c39b064a421a790c38706ca2f8c28183a70cea19ec80b8d1e9e3f17947334f198a021622604cc091595077612c804b03b93c3e2bb85bd0abd3bbe0268f349ddb021400f4edf9b3e13c481047838a3a1e0a76dd2331c522ee2767c5f120793ac67128e290a5a3ac40cd4ecba02e24aa761ce291c4a4624758d04917a100ee600803b093d0f5678383d5219d3ab60f480f904e93aae86389989d3f18542dd86169d2b0bd4178835c9d1b048402486b29ce301240468f8c9cbb0a8c83e4e5b80be385272bc2930f79394601f840d0f761e1c1498f5689d713ac2748eb922064082724c4731b110bce126824905e5390e7eb844c9c7f0c5c3cd4e3b82721bf2655c39b19552ef60008bbc88a3146c2284bfb87162fea5d0c00117411e2e09c878a9c6f06148844e2f873648fa711c0011fb138560008f6289db144c276416b8a6a05aa5bfc51316fd02461bd8090935f14744d74dfb8ae23c0a2c1c5750b05326e2ec8c9a9bdb0e247764ddb988a44ea69ec2a122ed34d61498189030e0fb45b9801d07a63b0a694c2a50c49344e2338d0d899e27ca64cc533226d32568128c939d5624aa648d1b10e8d1e6e3cd853e991f0c5c02d4c8d8a221f1437d87d31cbd3226342921c990f02ac3a84c5b98b643325eccbd91695320e287805a99030c2414c922e98ff007c0b44c7d82fe126a63cc50b02720c5c37e4c7586d21b5a638c3630a1e063a637c4c3172931b60508e90986f189c61b4c69a0f2152a632c50b0df90c76190831c98bb1d943784be7870e2f9a62dc7471c5238946234c5586ca324c347473d86ca0c5c39e8e5e98a339ac3df4c4ba2de0e9a5fdc15317f531261b18c3e988f2d2c87c907498871bc45f64c4189962eea61fc5270a0a0e9c02d8747014238a4619819c9877140c29f4c37825e30ba619c0d1023930ae29286a898530f8423e4c278a2e308e35684a296f342845bc86f0983f2de43a34c1d88721f0a60cc25d04b6350a609c22906ce116a608c6f31c5a2ed2607c0011b11301e31f8fe8863b079c74f423b84760c7465d810d1a252d3632a88fc80db2d341a28397045e01b25a6cc07072e) (ReplayFast.packedGroup 6 0xe9c068830904ee0e6c47d47ef876a241c1b1839305121b4445b8e291c4a311c0f388fb219216645cf82410ddd1fb61b1852d07260de40de8e55116e1f6437f87490d4e46241d3864d029a0c1c1878fcf11f50ed61da89270fda1abc4768369072e410447d8377246d1fb61da89270ef70ddc39f43b5872e1fe41b891af11960ed447686d11c52067c275d18909d62d2a368c5110de21f1c1228b9e876b1dec1968373235e232c1ff8919072e0ed43c887930da247ca3bdc1b112491cfe357832d1fe51bb6287839319062edc95a46dd86963712275c0070c5e01247258ff10fa2048409a86c302aa1f147c086ea895f1bfc3ec8bd1231219340a6831e876b14442928c410a7e247c267819912210ece3578710852b11dc2af41058de21e443e387c5220e150206fc79d001b1b145ab400b81060472003c2950a0a00340058007076a0ecc29290b5095e3eec3ec86ff0f2615043bd87ef09d61cfc83a87ed07262d2c8c48bd1029a19343ff8e9b108a05541ca832701220bfc376883d052e1b741b48743020a098406f47ff876a0ecc14a90b50fb21cfc3f0cbd10c9a1bfc8c4814d20ea21845a5473f8fde13ac28d877b052a14141da83b30a4a3eec25786fb216a1e4c39f81a9180e201426787b1101204bc85281ad10163c643f0473f8ef60a5428283b5076642d43c987bf0352203a275c77b0e7e06a4275473f852a149428283b5076642d47dd873f0fa21bfc3ec9075169646245e885f101a2053432688530fe22142275c7ef052a149428283b5076642d43c985410e7e1f4425786fb1f76204c267837109d61f147199107101204bc3138d4110151fc63368e328fdf1dec14a85250a0a0ed41d990b51f761bfc3ec88390352203483a8b4b23122f443f2c5f10fdd1dee3f2877b052a149428283b5076642d47dd86ff0fb2201c83a87ed169646245e885f110ae1fbe068814d0c9a214a3f2c1a7052a149428283b5076642d43c985411f7612bc37d877b0fde207423390a1109a206420d85e51b3e0f8440f477b852a149428283b5076642d47dd87490fb20d8c1c38d1f0a1319d41d344dd86ee490a257c2950a0a0ed41d9852509b90b9e238922c852b0a54257885b0a1214b42948811110a069c87182e70ffd1c1e05091ca8a130a54257885b070e142418387070f861d1c712886520aa40dc285864d0caa221443f91a710911c1e2848307052a12bc3bd885a8a130a54257885b0a12205c18d87070ef71dec3a387c28ef70a5440884af10b60e1c1da83b31c4a1d0482a90370a16193432a888510fe47044244707852a12bc42d8509102e0c6c1b18387170e1f0c0a687471c4a219482a90370a16193444291a510fd142614a84af10b61424424877b10621f943ff81a710221c1c28585110a1e21fc446887301221a144208d350e1e2212383c295095e216c1c383b507661cfc26e87dd0e0e2f6a3f2c295095e21da3bdc2950a122124257885b06c60e6c0f387e50ffe05a4420877b062e204477d921b0be2408a3f2c2950ef6069c408477b83ce0a54257885b06c63c4462d829d0ef5142614a84af10b60c4432a8be520a912be0d684ae89d70ed41d98508895f0a543ff82950fe221fc4128511111a143c4398685095e200c44244af852a1fc443f88250a2222342578849012221041b486530a1e21cc27e841b035220446ce892b1716131c3ec80d110d21bcc6cf84eb1e9616ec1f187e4895f0a541c684af02a621b2412c29510da0ecc1da829517621d04378816910820da40c880a118ea21cc848882509ba1c1c9198f1f10612ec614a852d10d91fc614a850b17621bc48cf87f097630a54432886c975f189c5f94b7586c6054c2958b869113106c75c488388ee3f4a43dc299061a490243bc28710b521b60d4881090d719b434748038a32200a3f8c7f1108121961da83b31f55218e03f866900ee0072430c5f101a2214e84b8c3890a313144444839898a132c43d47ed876a0ecc7ed87ec90670f8c86047ed87261fb240fc857097a214a406c4cb101920763f7846510a11fc60b481ad0ffd1fa632691a68efb0004149477b862e210221bc50318a2397a1d8cd8908ea1aea173c28710610b760298c251d8d07660ec82e6852b0b7414a81b10762327416e8437109a131c6ce4771825e1b4a14ac29505ba3cb21d8c29505ba10dc4268857098e0ed41d985290ca61df214ac1b105ba0ec442882dd086e21340d781ab0fde201c231852d0a1e0a521d8c2dd036214541da83b30002200c42981ab0a16201c296873f09ba1f743839075175e2d2a14ac3b1076a0ecc05582948a130ea42888fa286b338b437983a9186e38ca16ec43706b20b7443083b5076606bc0d587f1101214b428488630a160a343a08bb9103914261ac84370a1221947c5870f10d620e434cc6ad0f0914261ac843705ba2184000851510050d661ac82dd0a12305c5d8450986b20b745d883590ee206ac21b880d099a142434c88128ee31524000880306b206ac40784c71f4d1d7e2978f2886b30b7429883590ebe21b4289854b0d5a21dc29685110ef51d7e16e83590a62133428488770813145c3b843598a2a1fa460b86ad00020d64401881f099a0e141d883630a1614b45d9810517de1d1c3af840917a219cc3e1481f97ee220a1accc170d5a0e145d983590de21f1c5da88889007)) (q (ReplayFast.packedGroup 6 0x28486e8abe902714b471291f31e66204a422c51117de2f42404c2570efe14442b48809050e21244b08bef17a220743fb8844903b144486f8bf10df619bc3e98e62901323ec544477f835615a612b88090ad229840b4919b15b115a612b856910121dfc0d48525103a21dc233909f0e46247c97e886d262121de48f894e8eff1dfc5308281154d1dfe0d4891f0efd20262b48257101221dc4768aa690ef06a44d4923302d21bfc56c8e2d1c9520262b4837504ae202403681a90a4a22dc23288ca901315a412b81a910ee247c404896090ef06a448f852506e22464354899d10ee119c446491f8a4e140c1c992ed0f8a043c08193348ea71d4c142865513c115a62b481b49143043c2a0456984ae247c88588a1051a298448c90e714a90b162b482c49143290c1ff88a0923f203c48f892594320a1c521491f923e0a1c5538919153617945538525070e0d9435886131d9e201a48fc185163a2a24142837113d6149429b89191622179400086b10c26185c35485ad162e39246224919a29a39b479a491186d20642483cf19167e106c2f285050a7e31045998d9f168923ee4c58edb24662c4476486fe90c716b443190c4858b0b147a448ed835246bc4d4481d8a060e5c0d485250a821e443c986f31c5a20741b9832d189a2f345f5894e903b140c626881c9197232c2f28f1f018617fc46ecf8318161582465d1af133922de281880b0a8122868738b10911b21b44d147f18722140c06b87f117bd16fe37985be910b195451b487f88ce426a43bc8690f26150c9888873899e21b60cc899490d338b47258215837a25c2105c21504151fc65c586ff0e2638b43f8486586de1aa23a9c6550ea5218632a8af490b7456c8a647af815602a452a46c78a4e1b1c5ef47638d0e3a82162c7af0ec508b616283dc800f001c1164857800e3a32428c0071ce11f0600387c0909b001c894400f800e003a359c0070d651d8e00387628aa3001c2a846b5800e1ad2424c38507062582422c2871535210660a904b1d2120f61cf81850bca0de411781c91fde3b4400080c3186a432c6024839821e3462418cfb108ea3dba064c0e301923bdc76e4825876e122240fc5f11df51dc63b883a8903b397c514481988ca439c59f48179e5e1a3a409c39b15c920465c28103021e49fa407c28d254d202e72a879290130a1449d47ffa3621e423bfc94f050225822a7d0590a9d0ace5f6813905320c2c15942c5802a11f212bc257058a2284292877e8f6b1d245ab477f8356249212bc257124a0b140d588a08d53406c7358c40855f02846474257855e095c35789070efe310448f851b0a0a150416288a10d52232c1be85e30eda246423089110d4218d431d83e31bb51dfe1c38363058a22843c8879d1c4a1b1474d9055074e47c447d864d060e1e64476476d8bc614dc34281851c9a14748e5841b262e3afc2be8ea70186376c1f183dc8d530e1c16288a10d52246413f8be911ba0c4480a88fa8d530b1445090e70ffd0abe12b853910121ac212bc77f04ae249c390837d058a22840c285e30ede0abc46e822f073e393c644857f006e3bac30e8c3504ed0abe12b89270efe1db428d891f0e422464157846112220ac4476919f07671bcc3c98c4085631dbc2f1869f0c6e31146ed85a70c190abe1c88257124e1dfc3b6851b123e14142a087910f26389437986a7233e23b432a88fb0766241c14181bd116d095e3bf85051012241c157854104ae1e4c3ce88dd0de638b43628e55075238cc3e18379056223b2157c809120e1aa448c82130e923c8212bc38706e214142e985410506095c3c88793116e1bbc3798e2d037a0ea471982af11d91aa64048907070e1dfc1b887b51c4a47ac354477f9012241c4658505070e1dfc48c8be917da1bc43798e250f26415433a853e8eff202448383871196202c49390f50bc20dec476877f1c4a1aa42f88612901b15043ce86c523e1202e16288a107fe246487388dd101209fc4834809858a06a445048078e8e1e443e383a7100b30ec33d92ac8fff09fc46e47f9865a1fe22ccc3931c5238942cc86ee8f6b1bc43c887c717721f145cf8e33124a02842e387b51fbe247a3fcc373053a2f3425742c5858a23747b186f10ffe1fe447682c511ba3d8c3a3880523e2241a402c7f911da0b1446e8f630de2201449387570a36467c48f48058ff223b416288dd1ec61f1c72547f9858a23747b186f10ff21ffe465827f120e1b444938b2b17da24623fcc2c511ba3d8c3c8852d0ff240e466d89251882247a3fcc92706f20b1446e8f630f8e1bc43e283a9173e38cc050812f0b8e189c12981bd06a222dc1688283065a241a0e6c1cd1bce00ea3f7c29d06423c423f6c3651e6638846ca43b5800238f2162c52d07260ed448382c511da1fb44658289116e1dfc7148e25188e1a9c0f3865511f51fb616288ed0fda249c1da890707260df481c85e31c9e24940508505191d0b163f68927076a241c1b1837b058a232c14488b70fde246487a85e10f661ab48c386370c7a249448f8c350a0a132c7b490a911f51fbe1c98be917da02cc37683070de246c447d42c58fda249c1bd83b5120e0e4c0de88b72072178c72789250142141416247ed876a241c1b1852d07261fbc465822f0fda23b48ef86a90be21fe472a918f067e1f0c8f987468ff30e4c37f87491696) (q (ReplayFast.packedGroup 6 0x133c48a876b11cd1e5e2f1851b06fa1a8431d87198c6a1b7e1f58dda8d971b2c031460d971a197c078845d1bb6416473f860d22c6468a365c4711e1a193400081850526442c6db4589899e2402284c4651ecd018e75283e100c61db4282850917624a541a3450980c61db4323910b0a721ac42848bdb0b123672284c50915ea2f8c1438a748b13119c6fe4509899e132c6c240638a72018c0da4113806e3baa031c50906fa178c03183e1252a058408989051206239448084610d96467a089d2950a0a2eb43ce86c50f261bcc335864d16ae10f495a8bb5060e02841ce913905fd018e1f0858924da23ec2a187970dbe1e4c379850500c631d43d88139161d018e47d926d1572223455d8b8d02e202ac38c80d1022604bc030806303060ca44ea4589a21616245c285430f261bcc4f990df050e29b25c2c46508ce2b1457ac3170879162628292c5099e14942a087930de60a1c5478c7514d5142629c81b50a0a14245d887490f26149457a8b850a7d14261f08e230c8e14245ed88fb1bf914268858e23250637cc28292c5099e0d8c5b88e610b121422711c5390d61379e23286c69b8723a4473889508c20b9c7434db78a0a149482a87dd0e8a4a0c2a04d9d960e2ae48f18b0c9b0b0a1c5484d67850a27a22c4c5250a0a14e43a687450a8216247b3846706e236dc5914d199c523894689cb4b1e1241d264ec51b180a13ea3ebc0330fad301628d842108463adc73f849c97631bcc7168bb1180a248c8cf88f0921f243c8cf88e699371aec4834c8f830e45ea628c96b1eb6264261dce0b03052dc62928e6116e130de44a889f23c62292483c90701760072612cd8f05b236aa611c3850fa9301676a8e6297ef33841028d848db3149c36c4beb854e41f25f2c4cb150d2f6e7858ac30c5a2af25dbc4cb11f12ed68f888e297670e1c3c88ff90f3918ce44f863311292ec6482890b0c6623925cdc1a30cd60e344794b8589963c844824b0189c23f3257acddf12452b4644f8899105a2292493c66b1216249c4724ab58cd617ae38d88d48bb317ac2ec855e920f241c00e4aad8a0613fc491420b84160822526c10b020634ca4f5c00122450b061c383910581278635d84790dcd26f623b84ba924f18bc5ce4925a176326a483cee51e4923ee23392e891db193433548cb82ce2daa45bc35f241921a60b28868912f178c727488d957a4c8455648858996262243bc4ff0a02266a189c313205921b644a8f23112d21a60ad801c90c3132c58d44ef907a03d413d83770bc61dbc434875309de393c25f8ff28ea70e5491b44ef81ea09ec3ab851b107a1c84282825709de095c41e80f50e422124434866704f61d5c28d85e30a0a0ddc19683af06960dfc498875310c2042c6b348618ea621840d1486981ea09ec3ab851b107a1c84282837704ae473c0de84ef90d21194277486995ea2b4443d8b3689df13bc9734861a622149c2a087911c522f7c2658aa0909306a413d483d81ea1abc13d483b8242055409a85d689df1e443c98e250de631d4277481da0ae3e9213dc0f5184e09ea00cc01907e109ee0da827b04ae2c741438aa722160a34530477f88423ada30ec41b1d7e43622b4d0131b3e3b7c167883a84f7095c07a827b0ad218743bf85e10a3a1714146828f1f0626f42d785a91d2e28a46898a4c8eff095c30e877e9033132c52d461d81ea15a413d8257103218740da48198bc214747be876d01420a1c5c289608c3b39342bf837d0bc2393c01b822f030a20f41cf8fe519122e6c30e8c350f5f326c2af456984f6095c2b485050f5e206478c87930de64ad240cc28d14a915a613d82570ad20a1c54d880fa1be39b478c44ef9d362ad213dc0f504ae203c588851d0bc2149413d8a43213e20647d2427b8a0a178428e841b0eda3e944c58393103242a4389818d15ca034406b85f108be2a24277822f24020e6c711827a90334af426783c71611203e07a868504ae11942928f191eb6426c3c88793157e290c7148e250de60dec36b8719066a04bc74d8ae506460a745f991590c6e376c0de8809131648cc75881f31511202614e83231c6e07e40af839d25222d4a2f4c1550baf3c5400742158bd2175c2af40f584ae085407a880914c6203c28290a1035226ac1c992ec901303d40d8821501ea095c404806d15b608bc1cb8b490a4a06a44d5850506d247cc1c992ed03221e4445048099012203e0d88b4890132aa40d489ab0a5a2f7c7148791120d03d610a8257163e0a34143828f14c62aa450480f5101206ac1cd81e7221e26aa404cb010caa06ac4d5843988722d5a07ac21504ae2c7c1468a63050e2aa4117828f14122024580866916b648040df80f51355202610a8b1f070e2d242928257050e2aa41468a63036a14141b188190a821e4c3ce86f30d8a1b5c1d38b3f061220f456d4569a21606d210ac2570ad208540d8877f101e202440e81ab0652079c4248365051a253c3f78c5b062e28a2424ca43131631348d886f0903b06ac40e828d110a21144a7481d94862b944c591611899204e32a8ae4901f0a3c1458a42901326f414689ea8eff203c49242158ad206c42b482571012204c147877f070e095c10a893b108a20743fb89fa842b08541c385ff23fe1fdc422881d10c10856434874923e20852409c809045e1dfc4c588130de21f1c3e28e4b173e) (ReplayFast.packedGroup 6 0x11c4386420b89be3cc20eec351025a3b9204ec3e100c61abc10584670a72018c04e8ab503ba31fc1ba83ad03524bac49a91b519a640d49664935939227e43f88934841714e4031809d156a077463f83ad0352082c4e14b718aae396255ac09d259e2ad24e1c5250a0a15043c98e2d138641fc4e986c7127d270e4e186c7125d2ad629c8c7f00c61abc04e823b01422ad42338b71236e0eb45be8cd296e349ac4e489f921aa0e4489885250be23eda105cb7d04152ad611d853918fe02748db8063075a0aa4148867d25a50aa66a2810719c10a4667b81071aa507760d4912e824f096416c829103b902765b8806306ea0eac093809d009e06a40bc92391db23be40008725037a086464d84f3055113963308300813b049c03183ab06ea14e404e84710352070463f83e109ca059c60c44e5a4724bac238800110063c6c1ed872508270aa40ba911f09ca127a04ec12700c60dd404e81a925750276093806307562dc41ba81a91e361c940e0809d02ce32745d882251d7a44cc0f78d76813b018c29c837516e20eac09381a91e361c943578c7f0a3e14cc9758001082621a488f809d156935de3b19058993b182c2d48bb504a5104e0e0923918fe0aa420984f30b522ec475e42a98a6612ec1f692292291049e0008c9d0552049c03f8077120e061c1494c9d8552049c0318b711aee021c0bc8471075601fc0be8c9d09be01aa64ecf290cc232726bbc2a9024e356e238808700fe05e40be81c107b6126c24f8b0119bb166c7b844e589ca4042017c033005e126a657c68510050aa65b88127055206fc11d80bb10d230c60c183ed1cfd0aa609382a9184b07040b38471183314cc25d83eb0cbe376a154c3e116e2018c0df800104760aa45ff80c70c1216a404c90be976b0d4411982ff0cbe157a154cbff044a0aa42ad81fe85530eac1ba81bf037a3ba4063824900360aa2093c06307562dc41ba8bb50bca30640df80bb10d2049c03b817d120e41f40e082a70dbd049e0df80bb10d2060c09381bd248d306611d844d010e3d5a5dac0630d5e2dc429c8c3118322ed46124c199862018c357853918322ed601691dd000202640e0853318722ed423b8c449833018c61883ab16e2306400080630d5e0dd429c815b17fe14cc63f81bf1dd23b942798bb499370c043308c9a9863018c1d58b7106ea08ec0bc817d18620fac64ec2191937070417d82a51bb530c611d807f00ee1c940e083eb1862376c3038853037a3f049148bbc824f030c48380010492049a0b6c16d1cb930c612981bd03820d447728413025930960b38c19830600d4705801b037a052a606c60904492dde7728b76980f397c4d34bf7972e12725dac51f018e3ba47b547978226399a106d1b704a5082e5fb820f0f2d0826104820b19ce08346c64bb180ae013c1124b9b8352018a5c2c45d18192dc61d68062824f061c0934ab589e613ea557c391124f306475747978406335a103ccd7040e33da311c20319b915ee2bd82528bb31d8c2ec453d986a1582279c4f30c460d72209c4770c46435c2af42c38a0a132429e4069880e0fec67440638586018c29c80690a7206d40318797058714e40da82c3124e2414265850500c6104c85488f2924f14e40da85050586018c209892708ce0f849369274924f249c16183e124da37ca53dc37114f5249e493853921d529ee3ec8db30fb9249e0318539227a018c00f86b9058614e43588a7b0a0a249c48284cb156a42a432688f3037a059c1918b7d060129ee2f1841b2396393498b80c3017601e471849278a72018c00f82c3036a06040bc841307c239e493688fb260e35dc61289271b9927ce28d8c06924f2b8c57083b915bd24966478f6e9023051c83042c3902214e40318069058624941f0864d0a0a4a543354925902214e403181b502c21ae458085e51efa0fb40618c9a902314e40da88110f2e018a408c3e1102214e40da81610586141403192951be60e1c85481a3111a19347e1488d91ea118447b481187c214e435882c3252a06d42828063082620443268b9a9023178c0b08f0d160211dc6da83eb0c7a376a161c0630a720b0c034881080bb017479440698a3211c403481b4902314e440881b48a4311c41f585211bb5204603182c30f2f104c23883e1028e3c342cd8f711e7501a60c28535124a11c40a38f0d1cf601a47af42c38a720b0c0da44d989b23102161d10b06c6018c3cb841305861db44464413971a4b0c40842c38a721ac42828387124e17948a786170be227cc95a80a10206043c65781bd089a356c20982c293e71bc47128c2a924f0d8c446c2870a0a223423286d71cda4b9a446cd9514f5204614e839d02e241f40e3913e8f2f1d243798505256a02843cb85e5089a0f847ab47978a0a1d343a292e707c24a0a3b5c50510211b2e1e980c308991836583919f1571018e1f08539036a018c30686cb0f2e00040c2829308e214e435885051e1a193449388fb1be51b2e306806300020614149910b08e216248df850511f61daa306c0630f2e183403184710a0a3c34365864d124d1dae2678b708c1b0614000806308e214cc1f583ed193a018c1f683eb08e23c3429c86b10c1a14e435880630d960e1c3b585c7099e24545578c308ed70fac2388f0d0cca155c7b88505030a0004309845508ba3f84067833f0696094c7b2849f025e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x364e31783170c1d36360a6875e9b0b0e042904d7791ee02a45194d5b94b2424448e4d5597da28f26a3c5ff195522360f591128b9f0ddc28d907b0d3a176c2e78635111a3ada6a2c321209d345e19a86d6970b08d45c24cd386a20d0c1684ba58d0a38f402a84e7174933261178e2e993b2fb44614c9b97da2862625cbc3224a255a03ac0eb00ea047261bc6150c22178c3584be38ca61c6a435c365070e14945f18f21100e1d247128e2d10d6347a60fcc1f1b2930961c0838512f5303607685ff1f061c8413a44eb9c961f1c71484ea97631bcc2794b9b81f62932236c46d0e810cae1958ff2970f17f468b4b8587363b8a182c1e7060a2d6a149c00105252dd619f8e5496030e1c5f44aaf81da470a556c0ed149b17fc851456f8bfe15ba2dac3771fe60e5c117876f0bc616d457f82210c2d16d62f185b4820b0dc4280810493d70d0c84549c381da17fc847856e85c30b8474d492788c21194462490f88c2119448a49078722488a446cc451119225e320849e869b0bfc180835105460a940f781ed20b20d323f2c7e504ba096c69f421582e205b489f41cba0a2085412982331dca072c2af488d8b4e1852436d0ab1fa51f966c982591aa91f861c58b7485e7000417947cf859627aa3cfc6871c911e5e0008e508e4b0df444b44ef80ae13ba16ec40f05b91c862c58e5a863b0e6c18e463381fe1c92311c2231fd5183e1b18c4a8bbf0e145c340658aee01922c6c0d11f622fd22b8c37d0bc61a8215ec6350c760af22a7c54f0a7d158602b88c68a9f3d8c3c845218a0a0d8c3cd44f38fb21f8224dcee721590af662282bc87570bfc33090aa874b09646c6434da0a2094a07cc425074902761b487ce80c7115c0c8405780c60dd404e8057238e1d4c1cb822f07da2e140fe405780c6027407c8056852708bc27940f98bca3c7c06185ff222a3dbc2b0861101f2061c70a405780c602741cb822f06ea0a4c02b832702ce1d8c27282c3a0b21e5c88a405780c6027429c82930d5e17fc77980570f2d0a4e3cf8344841b39e4209409d80c60b0c1ba83ab0ea602741968147075e0d240e482d10a4218e47b88e530b1e185204ec20d00c60dd41d587531cf2474420981bd05860d3c1a6829306fe018c1ba83ab0ea639e404e81a90a4a1d742828dc30936183c2a080d10f261b64716857089374ca444684cf1e4624521d5c3ab0936293400f449b8756083604e806303521494161850508e20dd41f080010936200c1ca832702ce469c1f68c191b863ee42ef82fb06a2083412980a1259e244466986f105ce223a24dc09d00c606a429282c30eba141400088031b86126c173886d1149126e3c887c70a8216344468ded24d50eae1618c25037a018c73c83ab0827021c2d7854e8757018c0d482c30002200c0df81c107b6126c91c8f1b068a0eac0d4847106ea104a24dc06303820b0c0008803037e0f6c6ad83310a6611c4606845f1eb20fb42118e7f0935183e2928541124e1e4c716858c8b7f38b42df458d91c241fc4684571912a41fc45242c380c61f94161858d0ede1a7c0de8637188a0f842b8458d80c60dd43f282c3065a02740d487530b1a183c73c83e107da188c0e380888b1b06f4161c09d00c60dd43f287530b1a1d5c3b791c90c660d2c161920a8c670ebc0bd8b0085870dd43a985e301e61c84292850523a2474c1a59295265206fc129853f1dd62ffc3c981ff0de62abc48788db058623422c6c09d00c606a429283750fca1d4c28292970a7e1e443c98e251c5a18cc5e886550b19049e10181268fcb241c3f281bd149924d61b886a8920f007c3f2c063035202743578aad186e0e4c1f09295212606340d187e50e2518ce31988a4916b300c70046238c4636341028ce68c47083c311460f917622d444783710a4e1aa22dfd0330b7d16367b188d28b071a2474545658cbe480a04ec58d0b061594031809d06ea1d4c5c24565813a160c03183750aca16343a98e6e8b1b018c2c1809d06ea471a2c1c3e10b06163496745838b06018c1ba8b9b0bca4cec49a458d8b06018c1ba858d035248e497585e507da2dda2c6c58300c602741ba8331075e0d240df883907da05e40be907d120d160e2c6809d0b0615ba2b8c76f0c1e15c44e14583813a16340de8bb10b0618525d8c063035214e404e91d106960dd45d88f1b04a60f842f191f708ca119c9378f670fe2264263fcd09021a34e25d8c063013a47441a4858d126a05e40be807700fe41f47d6801c8adf1854309856f07c2270e1f585b08b1b11744e1858d013a15d41f085b1044620e24e1c06306ea02743a989c2956b15ec0e581dc9387270c49a8a4d87c24b3a4e1c09d00c60dd419883af037e0d241a589c302fa05e403b907d003a115404f82510c2d270e2fd854f03fe2ffc11d4935813a20e246ec3950ec520e68fc81110216332234dca4d1072351a079ce730d36146c853409d80c6027403680f31e3e179406188dd0bfe02722a7c331044913ce0f8854f008a0d72079c063013a0e5c11783750e4a03cc19381670ec6139449a90590f2d03ce031809d0e4a14e449a87970d5e181c02bc5df0ac2015c0368397045e0dd4079800106ba4844279851f07c239fc79d44f386ea01b4117839709e61b9a49ac063222a0272272c1f309c91c963cf87248a9f0a940f9854e8e1b1a1428d8fe0875b) (ReplayFast.packedGroup 6 0xc161828ac115ae069c1b0897304fe29cc2e18ad91dce0e6c041832903ce43147b485650b5a30d22e1c3850ca613047ce8b8b029a03447718ee6860b069c2e18777167a2c6454583051319385e2668b0a860b14b43da919f13da0c143784b3d862e2cf470b89a50a1638ea70bc3670a5a1f0c7238efb0e8e0e6c2f891f318b6099486a4b3d862e1f0c38787490de63a823bbce230eee2c6458986311c2e04e437a872f0eea41cc24689ed0d2e2c2a3bbc16318f22ce22e1c1a707221ddc13f8b19131a18c428581390b862cf458e4e5b991e2dca59ed19f0de214cc68c477784aa1ddc59e8b19162618c470b81390dea1dd41f0848d16152cf60b1899f167239748cf4777967a06ec58c8ed10eed2cf659c8ebd16793966573816315ed388e5458f0b153937462f0844e990309fc54e46638cc62632619c28904fe2742182c39306092c060f38b00860b38a47128b4b231203440a6908f21ee0c12580c38706c6316c4a88be9133d113e5b9844e90fb28ac3878a60903f276c14c89e28f6b18c409c919f1cca41ca3c5cbf91f49112e11f86ee87a70f4c225444f889a113c1e9841f003917a6090813710a1179e09985e88a0f0c5c75c443b8bce3392182c39b060910ae0d389730853258c0de85068757058c0dd835f01fe0eac4178a8106221ed21d5c38507561e2c0de902b1cb50eae41f92051cb50d7e1af83ab1546024453943ab86fa178c72e8e0b0142094c1d58cdb037a21f47358a028757397470580b1014e028441f84291cd62b644ed8653010630cc5c5435f832a03fc23f835f105e391c3da831b037a27421afc37d0bc60d7c0b38e5d18e2382c09781370142029c1298351069608cc214832307562fca214c34b06a2059c287883f1cb239ac18389db05f607040f78bb486bf11fc1c2837d0bc614b472e8c711c1604bc0508253201a0d44119835f08520c8c5f991590c6e42ac62286111f26164c7c3442988fe3a2c750435f885a10a42158dd083770aac0dd920502c610ec1559205034e0d7c4c0896304be1d1c76446ab855648140d3835f1302258c4d2825f0e5a320221dcee106be0df42f1819519063b24050874704a6089c2cc878b1cb62a020ddc163037610ec35547678ae218ec60c46ab834e1aaa37bc653201e4492355c9630a0f0a0c49e443b81060ca40d383170a1e0cdc0b38183025e1bf219bc70f135106ee28782d306be0df42f18195070a14b418b8c831d921bf42ef80a1014e02c43a3813104a638a41138b4b0dde01240dd86b50dd61c3c0aa416382c6141c21d8a3906c63c34188852d103e0cda21dc50702c61aac21d8b01034e3fda21dc0b30dda02cc7118bed0de238a48c48b4b00921bd43ba86f70ece38941c2850f06c22fa45e8903720560b54250866f010609044f98afb0876070c78a8aee9c471bb455b46ab855648143558a391e1a2da61af9235066e09b462d46ab855648145804663851224f20b1c50706c6069c1c38e2302c628ac4a883230fde324418d89be82c70e1c0b18be8846f2dac8a5905b0c9a07cc35585f104ee42bc11b81d121562fca0b1c3070736069c18d8b6912e624f41bd829d0106079c334831d218a2f1c0e183c10b52058c00e8663008a08d43b14e23834e095407f8e151046254418b87b49c2b0c5c5804c9199220e9a283ce151436141c540838706222fa2283ca1b06c20e1c7858a7301222a8c28380b316020c6c4e880830386388c0d389630a5a2fb437886f70dea38a471287670eea46245a5905500920b54337824108762a5478ac1c50b5e3c5a711ce2314353c2e1c38f091435385670a827f14563c2c41183630a1e39ac72e89bf0322020c0e180a1023a034407580e71716007432986b914c13c460d389729c2b09fc78688231c290b5671286ef17a2193c16a4f0d834e2542785c1a704fe2542784c31717d13bde569919f16713bce075801c8f6b14b41b1850f070e1f0c02d85df0dfa1d1c05881211c5221440ce478b86c606e40dd88470e4e1ed236ec3510db9064e1b481930c623e3a3bbcb1d03261ddc3c54ee980e20072773c28913b5320609c8c8083a304f40e84c818c623202771c32923893b7e042811c9dbb08c482e4edb8f1e157a76cc1c300391e3e210878e9c8f258c5518a73062e467c723930c9da302cc5224ecf86221f82764d0cd074e0e0c4b14ebd88de13042454eb98636276a757c1b903761bba750cb43233e2b62746c30d232d0dae317836b1d95136e0e3801c88770ee426684db08751e963d29036801f1c540074567870e159c81b4e8b8a0e393a743c7d90e6a47ba739c39b211511b6296846d17e939c6289849c9cdb483c41043378a5a0e1432a83111716415406887db0fbe09d439b86c503ae0cdc1714bcf86e22f3a735c31b1cb539767b186f09cb7143c1c38c830162029c72cc7c30dfa1d1c7148e251bfb44946fe4e538c6e42b2728d2d71d52185a5b4cbed0de20e1c5b48be89c9f11bc7b64e4984ba1aaa2dac6af0b6938de26f84e320bd38be90391f09c472fb48b590369c2b143c1c183170e1e47c464186fd0e8e02c40538e291c4a37f222dc36908b5382e28792b49bfb46245a58bd10242036c32a85e88873195421c477f8d0a1dfc7534deda0a204726e1c37d0d42461c57f4db788aa49126d9cdcf1bd60ff467b4d9d81ce00723e0c1210f81)) (q (ReplayFast.packedGroup 6 0x336c1388b1901d22b9c0fa8ae7034e10ac4c68bfb163907d60018cdb1632178c1be8253034e071c4c68bfb163a1ae40e4cb511dc903a61388117034e03a40e480030a5a336c58c842b163a194c260846f22fa24aa0e4c003022e178c0e3827119b62c64589837d04a6072480681f5163a130421841f586960c8c0b386b907822ed40fa8ee484e3045c13881a70852000a138c271075610e457b42718006045c15581a7037a03a41af84aa822f000c2f1811703771c9401b8c0c822f000c2f1811705720b041388417044e06ec5458ac115ce27b41b4865505320c4a0ddc649034e06ea15cc2b9034e03a215cc2710006178c08b851b0ae218ec31385fd05722b044f683190b86159462287db0c221b0433f42b984e2045c28383ab183a1fa45b74271834e06ec3248ac1163204e4318811713da0c641b482b90e621b0c1384649822e0eac255ca9d050627f20ddc98d0376267a138c4ab07563bda08bc003022e1dbc2f186170b5a0df407986251ffa157c30c91d30c261924160864b014209c2325c08317a919261948649017a192a324c253037e302c7c341bb837625ca312c5e30a3617f42b8863b066d09c69028270822f045c90282c10006178c0e083370bfa1894050827184e2320c02d850b1671189600185e30106070419b8117034e0df4342834504a604740df835101a203ac5bb847b0c4a1a543734625800617f4312864d171626343558972822f000c2f181c1066e045c2fec51b0c6a15c219bcddb188a348208bc00306fa178c041832903820cdc08b82490bfa02f40d380e9214e192430d86190cc617c435040e981d22632350c00320ea44843ec814d0de612ac1d58c1916dd198e19486110b5e192e605830102ce07ea2fec6a109c2139c7ac8c450c120a943b1862505ee089219bc00301060ca40e081a70bc60df4129811d037e0d441a580d101d62ddc0ac82ff05f619340f78b8b176a263419b897289572c648cf8ac088571ae41f69050882f146c6e14305810646ca138cae7163248141828ac082c7030428e8f7c81d30e8c001899f037610aa001c00302c603a41bd87b30bc2189c8c38a5d165629141c3850b0956105c5304003834e03a41bd81630f66189c2f091871656000c4c68b190a5a0e4c2858271163a105e35c8237a3960fb45b9400381d2058c2f09187070e000c20b89a50a1617f47fb82368bfb0c8c0b385fd04fe258a20bc41701d20dec0b185e104fe1ecc31b863d08722a041448c3513c617548778610882f03a40b185e1230e0c8c0b385fd082e09fc551441781d2058c19181670bfa0db42858417186517f61bd87b30c6e18f42f08c3509ca1754672441782ce0c8c35c83870106070c20b86f10bf3446c0c744179c521b747588b4b03da03445b98f250039000e1c3836d01d20dec0b187b30c4e17848c385f9082e12843338bd100061f643ef86f30d8a365457d850b0489105e0748323082d17e64d289a90a1612ae2948270882f03a40b185e1230e105c5a18653183a0c6c501827f0fde2a8a20bc50b0a5a0e1c1b680e906f6058c3d986270bc209fc1388aa70fde324418d8a0684e3130423790371c9e1f6420b8773104a4c5a11bc70700b5058e11b8a57035a058c5224237835a069c138823715ce263432a8b1318ba2fb211bc271131a2c4c074832306da0e4c296829d05a60dec5f686f11c5238940cd8b4b029a03442558a8b073608da255ce2916960e4c296819b0092389407482ab04520d84377445b88de13042554361824a0e4c296892b0d4e055432787170dd50ade3ec86ff17b109c60b1899f04e210e472c427181d2058c04883231672142c138831b13fa1fbc64042718a5a0e144388361074e016c37e8c1d0bbe1d1c05780a50c9a05347148e251bfa3f3c54e42418bfe1ea2074c1ad01d209045158a450d0a47c443e87490de6467c69a8a5c848329140b18a5681d306b40748f1101d22b0412092052411090607482b71582090413f8a730a5a17841b6851b0f16141c2ef8c5b029a07c439a827084832b040b18ad281d306b40d380e90bf2263457385fd0bc214b46098a8b08b6192c32a85e10cc6090400146638a5a0e2c32a86a70fba1c1491a8b4b067e03443d98b871ee117f607485f915ce0a644c685fd16262b9c90286550a5a0e2c5f686f11c52389439990fc8bfb17e4074898d240a2a2c5738299071614b432a89071d0d17e615b80e90bf217f4902872d0512198c5b489e28e5b178434285ff0836200c7568f831b3e1eea2fec27f01d22a0471789628bf339640b18e2f133d03a60d380e884e3146c6e840e98e5a0adc28d877715160e6c58085e123962eac39a844f01d207c413a82710bf217f41a18eb70f65192e5fc864a96031ddc4c68b01056d388e05f80cd1cfe43c259ec0e5215d2c065898bed0de238942b24777856e1ddc18b872d1c46058c580828913f91e2e0418669218a113c2d6801103a91cb615b839104fe263439687778bc2146c3c54735854604fc81d472d962614b45f686f11c5238945a58e490b87193432991a7163915964958bd10fd22c7215bc1ad056d0c4e393873506250c1614c8192856f0c1490282b715822adc32a8c1d1e210ade0d38367060a48142b28b19131a2b9c31881390532195415b87650e591596182856523e238bc3a491e715f515964c0887b1349) (q (ReplayFast.packedGroup 6 0x431c84f86f10cda1d922dcc4c501e912b60d6832d06e6140c256852511260dbc354895f213e431c1ff84cf0c4e2574630895a895b250427787bf0b7e1e4a1f4c0070a0621ac0a48007095a149c2dc84c5099e2f942ce8a83028e1ae44088a8507fe04145088e2909de02141f4832302ce21ba1f4ca770716067406883e91bd916e64158149000e12b429385030a7e1e4c3798e2d06e2064471990190c4e2a1c2dc8379169e29dc1c5909303da1c4a2dcca87173e171c0508a1107fe3f7c54244ad8a0621ac4ac4361900e1aa47148e1d033a07b437986fb0e921e4c3e98805104107b602487c1031d001e0a4800703da0d840d68743072623842938505213e170c2778a1c86c3149c1b081ad0eaa2cac26284cb09de236c54c8695142d0d860d6875516561414293853f0f261bcc3c88e2506c212b449584ee895b24ac2dc43cd8a4e0f3484f8a1918d6283a1b0c5050a4e14fc3c986f30f2238a42528057072642a40d18b4b23121934024814d063e29f441485e7141d07b64b281ed06c225842918505065a1efc3c887931c4a1de437985c318960dfc19a8091031e257c09784ad0da6053431b831f1d9a452a1b0c1ad1126015c3d38940800f052400381ed06c21d0e26284cf15520f8454b436186c2167426284cb1542024421c8a7e86c327cc1b08be48dbb149c71491851c3a067402d86fd029e0bea1b0c505099627cc2678a9106c2021421c8a7d0646059c0c1812f1c3e1bf42c4c6f10cea1d921b0c0570db907b64b284c5099625844f9895e800f052400381ed06c22a3455483850ec50d862828361070a149c3a185c30b111d0e1c285c30a4e14fc3c986f3212a0e1484980490f2228641b18521256a08fc16a45b999362a6a1b0ca8906c21e443df8d1b0a022a1c2fd8a8486c3389449541ed92b225944b083870b86140427f895d0bf6257a003c149094a07b42938361151a0e1428283630a4214fc84a90930f221e4c02486f31c3e4ad40908027011a063400382d486c316e428285270a7e1e7485487930de61e447129095070a424c024818d06c20d8c70f92b50e860484013808d000d1b7646d828d142d16e64f9837b0a4e12944158a8709fe31041c990a90e26424c3c8879314ee012437983230dba16e42f38a110bc6204e21582528bcf0db401480a5031e009c2f345b980ae235484f8a1083db1ae44ac896506f627cc4af838709fe14948548ddf034606344ab87930c9a17c414e832302ce1bcc18085211c3e0c6c097892d17e645640e181ed03de18dc00e90ad01f2157a2cec4c5151116260de89cf0636148229dc32302ce19842cf8300800f16e400342fb804e2142160c37b21e905260d3858905f605240d48a68829306a429288d502922a1423285010582015c13d84c50a761e443c98e250de6345c81b42c18a4a23540a48a8508ca426c508414983522354282859d151a0dc429286a9150e051c0a48a1106f213bc32984c50b862e745d782c08293061486386270a6e0f440a48f4a8b3b235428281850d0a17ec2928a870996427c8548a1114ee39341ce829d06462d545a9863d0c6e167475d4589834e1622404c55b2331162640480570b120bec0d48abf101f0e443b148098b120bec40481a911c920260d4858905f60a0451047fba13e28b23d4c7931a3516260d385888f33131498147078ca6204a2c4c2fb03521c1c1c885050b12170c13d4589872216240d190a90c9a2d54479458987c21622383c3910e0e1e2e3b184ee8b8713142e1470787221c1c13d87638ca614145b247078722061435c81610e120cbc383839d03f244fc961807f258d1c1e38384650f161d8c3cc877d07c223ea3cccb7914811e2e292847f0e5a1dcc3bbc3e124d91dce28290a88ec72b8c3be8ae08e5b28bc38bc4cb213d1c1e2928505213632b432a8a2e8d5712f484f46a18a4a1aa2174ce2d0de60dc43e283a90d22028409785c705d11a56232909a858b1494282853f0f2638b40c683710e761a3c1de82c4829314dc0c2814900020ec217dc1a705f519fe26785208ce70c44558464b898a2f8a108c0c10bca08422fdc37b0cfd0f462fd841b0f3e311486083d122d90b8618882e08957383c6de86731c090bee17d84ab11a20a343258a0c8b970d7c53a44ab85f612ac2e583a30a0a1a542b2827a8d2b1414292838713e6058446d84cb0cd61484854864d060e30f4469467f8c7e1eca2e5c4ab05f60d7c47044ab85f612ac2e546638ca6340a255c64b0a6e061414684ab101e28522e5c2fb0b96192e27784c516b22e522e5c505051a21ac50e42fb850e0bec282827f117e13bc2b2c4c516b90bee14382fb0c960e8c02b85cb0d0a159413d85230a0a0e0c1b182830f3606f4924464b8a0a0e8c13f8709065e172c33590a90c9a1e6446045cb8b961926262827a8b9727cc94b45c38ca6068a2b2c1bd101112ae28e837b21ea472c3d9801f0c3a10a60168f0485f70a1c17d43ab8f2631ba17dc2fb06bf141443542fb85f64a6a189ce2d102d0bee0de928e857303042f28e4284e314643fd42478b9602cc12384d683ef05648ed416f80d205ba00ac015002205ca034c1f700d236ca0fbc3f50802100c676416f82de33d20fac17f242a31f20b1d2131b9103a60fb82fa8007000c2f1816301d1045e1a5835106520bea074c1ad0006178c0dd8003022e) (ReplayFast.packedGroup 6 0x3d5a2f9c907214211b62658922885b149c469853e86bf133c525434783da066a14bc04f05f6052414b42c580f63ba214bc1ad00ae0b1444e894b0a4a427c92b875508e20a5c4d042c580ae0b142f4927b050220aa162c3470bd20b121a3cb2b0a0a015c4528953214217a43798683068d0b161c885250a0a1c6c33c90a90a7e194432785f30f261bcc71682c506de010435486270ee225f2160c6a1113d072613f894e809f072417d8149009e0d7c4148527085a11b41608f6302090b0614182c088db10b4280827f10d6298a216c501085a06f466d893b099621e47358a00885b14041c1827f087227c451b84cb0122296a1afc1c905f6013c0a4898b06be2c7c1c7852710aa140413d837107fe04143548a431c522c5c1b0819d03361e64068814d010a3e7c08e83e520a10d7e1c785270a020d7c3c887931c4a1bcc5f68a43037a2df474d8ae506463ac21afc27b188214fc58b87991dda1e12027c1c9009e0bec588827f14aa06f414189fa846f14cc28084f30de638b422b8bed0322291c5cf8105085a11b20e4c23706be0bec38a81c91026140449d84cb099e20940de884d10d6209a426c32302ce0a741bc8471028e456460c4827910239ac50248258a0221ac1f0843915e1205e21c8afc9027204c28084cf07c209fc4358a5083931ae41bd8817039213ba40bc9f310260f8426784cb04fe292a409c50112751c5611b835f05f60e3c293804f10260d8c38a881705ce0a0c0de880713fd205e38a836305f60e3c29382e704fe201c52c47158e2a0bea409c9f30e2b14141f0893b0bf7132c2678b228a9f2474354891686bf013c1af89f3254a08dc29382fb0a9e17ec17381048bf727cc1f088d10a4e14fc2e4c2e70f21154602b890b07fe230a2a7c9f3254a11fc1c78b15109e0d8426783e116090d861b8836086bf013c17d823724ee1ddc293854e8563007c158429f918621944824237809e052417d823706be0a7c957886a885709fc4a5435f853e4abc13f895306be10ac26783e1133110ae1c181a3215219348d3898286bf1a0c21e831b037a24fa14fc9f3104e1ae414f8871038e10ac76e8b5100390a7e413837b0d720a7c0e4c5e30856071c0e48252853f27cc4138877070609fc9458083065e10f40d1818d003e361c32685f10c2a059c10d8300846f0524027898705f608dc29c83e10d62261426784611be508de4c389f3110a0e444f989890a4a0dec28081a3188242a4326879312ee1bcc0b3832320064bfc1a585e3102613ba092c6f31c5a1f148bc8b9e809f013c11b82fb024a0a7c282835f10d614141c7836313e239745998191014222221afc38f06be149c4438b4509961d0c2908a6306360b060de8a08824b013c11b82fb10aa0e3c29384270a0a0a7c58f83710d522c5c40b81a3031a0494328864f0be60b12092c229071e149c29f90932152068c0c6873b0f22194432785f30b921bbc2a881250e290a7e16085e10bf6007c16e829e809f08dc17d88e1009e17a44128363071e149c2828955125a067470e80db09e639741de8e2d031e0644090884d04fe398c48349558a0a24ee1c789f0925b0d8c1c785271c5209fc40389078996297a470c2370bd2013c2998527263a234c3bb853e91a734643c8404f883614cc342837b0582178428e91cb262e1ecc00f8c8f007218dc86c804f012a0072468c4cf161921f61a5833f204e13ba11bc14905f608dc4c58829850609fc49d81bd129d08de2f48829104a08dc438c27f1055209627783e1042108de11b88290a4a209429f879d04fe1b1479089529057132c4a64829846e263c2f483710d422622413c057115108de41386b9046e015c94048278bc2461c4c4888509fe19e416085f10a66472c86a801f0836045436648258a0613fc4d3481783321e623b3c083029a430a1b0c52721261c4c29f83610f2517a63be835b1005172e28c8bce86c31bcc0f642fb8bd206b40038a690b96001c534814912aa0e142f480ff104e14141b18361098a1efc84a90930f260544379819105f6063a1b0c00714d20d842f4814912aa03fc4138a71100a29bc28d84710872299c0b38766900b149c1218c408f83133c76243618bd2001c1b081ad14d11d9602485e686c3001c506836d0a0a05244aa8527104e0e143b2836114e91d96003814912aa0e1428285c3000e28340a48955104e29c43a18a6f195e29b45f682e70de11d0e1c285050a4e132c62090950a42424c3c9804906221b4e37985e68bd3001c0a4895511a217a450684ef0a0a0f322f4c00702922554293850521421bc43798e250f261efc5388e9b17a23104533864d234e29ba256c1ad09dd0fa677a90c2848714141c285270f221e4c71486f31c3a067470f85e92569001e1f481ad0292001c1f484ad0a06090c2dfc4ef079b324c3df42438292001c1f484ad0a4e0cb41b985030d1616fc12188bd06e20f3426284cf01ea284c4088a1508ca426436b43cd86e222f40a385270a0614fc3c887931c521bcc7168bcd0dae1a3c14e8a150c4e39dc1e64243895a16fc19683730d160ffc12184c5099e03d4238829711b2204446b4297828e0dcc8638627169e127c7af8581007e300410683da84870dbc29385030a7e427c3c986f31c5a2f340c88691052e0a7412188d307161c9a2dfc5270b7e24d450b45bf8a4e0dbc35488db2142)))) (q (q (ReplayFast.packedGroup 6 0x14e409982e90a4e0a7c1b9832d200e45a43138355098a03d4863880307c2142484d42e98266019c0a3803b0042401c31384c5099e03d41f08eaa8267019c0a3803b02020ba414f8373065a04cc8b48353098a03d43be83e1099e14145248a51146245341c592ec85d300ec01084c5099e03d41f0894880cf00ec03382e90b720d7e5d890a085d3131407a83e1057f132c1af414f899628d2099c32d06e6193c080406780760084415828b057d00ee0338649020200841558505007611fc0a382e90a4e14fc3c986f302660dcc1969169053a0ecc40088cf11fe12b434a838b014a02bc8498713029e215c8b343b38556051c1b9832d22d20a7428285270a7e1e4c716847f0eaa141446087e307160d82099c5050a4e14fc3c98e2d0de6242c09987f085d3051c28288a5112222641ff8373065a22748b4835505821e4c5ca884c858338b4099d0db05d100ee03385050c920404010825500760dcc19682c10a4e14fc3c986f3095a0ecc40088cf12461a540578133025e45a414e88ff0716424c42887128767149c28286f3095a02847168371173e171c6008651076611342a74651a0322322160c02100ce22941b882c0807700ec293889880cf019c0a38649020200844128373065a45a414e87a70a4e194484f8772909b200c07a47738ee628ea3aac4d50081194629385030a7e1e4c0a38373065a45a414e8351072e19441c5871301a2445a328ce2d0de61f1471986510ea91e9e3d380210a0a040403381470c9220941b9832d22d220a614e9346904b141487d85271026427c293853f0f2638b4379914d1c6628fc328c62705d1019e0338527213e192403385270ca2204c080832d06e62f243288505053a0a5a409d09f148d194603385270a0a14fc3c98e2d0c9204043288813065a0dcc5e4850507161c4c06882d3072e0d4488b4813872e0cb429385050a7e1e4c7168791213e1cb414e8dc48e5b406451a4651a13e4064520464f853a2f22033c101004243ec1b9832d072e05f48b48351053a445c73780668c930e8c14f454381420c7a26ac627200d0406080832d053d12be1c5815316f6135484942e1910a49f441542bf899624e2080c101053f14e401081b4820314e40108bc1020108263588612834b0a741cc81d102bb06245c24101803e3fca07dc28d11e903860228f5280770a7c4854021834e405401d81a502f2438c07d8201095e06a40ca8255004100ee8738505019606a40d290e30c0205e413d8f850a46038401d88130c9e1cb42a040e18352438c31380e10c72190413d8523034a05747c484af0a721ac41cf818500020b3415f8f5307c639bc3dd820924d6193a070c27b10261924170872d0a85008613d85230a721ac432486511ac2342408080e100411946282853f0f261bcc32884ac8c9f14143278540895f1a141bd8825053a057c191839918ee3bf411a81f303a212ba413cbc315c120965cd832f06f64414741888d06a212ba409c27b0a461924282853f0f221e4c4128e250de611945e190a114651cb63c986f30f22389429188251786204c147872c904b1e4c37987911c4a2a7c3f8481395e6437c571464f8f3a1b143c986f30f22389432790a10f710b8613d84c505c11fc664e89028f7326d45ab89b28ee3132c52042e18a861e4c37987911c4a0b848508e9b11590b864da82e113651d560558d76833f0dc432a819f1e262e2c37881ec8e2b053453c45959d3625f45df894483d708d4072841f0172027a0f4c22503d201140e18225003a3ea495081eb0b2a3ed423d886c8aab2dcc226443b8aa6155421d46db8836367a369c53308362492224c519193e33ac224847321811b1e8c887928d43138482140e18db603820fecf7303f918f61bd85e10f66147431e8637186a175430885a91d2d1a561b68505031d19463c986f30f22389428290910f8a2f0c51d464f978622b2257c39f030a165485582d0895b1f1401488ce8283050400e432b86e60caa1e9c37b0bc21ecc31e8637186a175413a86110b2642aa18fc2351e49098628c841b01d6039c5b983d30039036e8b581ec809f013c25680db009e0bec0a48261035a2cac12b85050a4a0c7c1e48de70dfe460452a431f929e1a544ce4261835a03d206dc04f01b606b41304297920e42a451d426182920bec14b84af00ae0e3c29385011bce193c4678371020a38a4712819d03362f446158261029a19342cc831e8c9f14042998de7071e149c6218e291c4a066c5e8814d0c9a3ca41d9c3ff17da0ecc49145f392461ee447f44af80ae0a5c19686af0eaa109c065838f0a02379c257926521261c6c854814d0c9a0c7e18f88c0895f149c0598bed1a4a1bc437991850f2612bc62088f88ac342745f64297835a0a5c02b8525085a224448c8952885b0ffc34a88a4852f109c0d686af0eaa015c06582970f261bcc9848bed015620ac69c42978a024b9c232852524f614fa106ce2d09e5036e02781ad05f60a5c1c7804f00ae083406d8505085a11fc2b0891d0fe60d8426783e11219158629383c90dfe1bcc3f88d5a885b083406d85050a4e10b448e83710a9d036e1c785270eaa141421685610fe6245c2658c410e26424c854879301b61b4a216c6c70f960f84962420d8bd22cac2828057065a0dcc299842d09e61bcc71685f3179a1f145cf829d0142171c2268c01041a) (ReplayFast.packedGroup 6 0xb5417e87c687a71efc53143b38a0a0d8c3c887930f3a38a437986c51c3a0ecc986831b13810ece1c28527038a201a1b7c1990f7e2c421a9c19d03360124090813b0dc21acc421815310a90cb628183850a4e1b4417ec1c517a50b560a386fb0fa6135495642a18d72051c14e832307360e640b388cb09ca401c0c1865f0c82046c03d81191f6a157c00e82770b82027a11ac19b038b38a40ce8eaf03d9067e197829d0cd20e640e1801d01ca08d45ad41558f7e2c7a0a7ca2f012e290a080cb571475038651e9061147d0106282829f008203d407087be8083008429c81b50a0a0dcc00f847101c20404174832f0a4e051c2a0853f02aa0dbc0a787c700821a4431385c705a2127c7af81c505423a4c61a8c8a82ab0ba403386b9003e0cbc14f8147029e1bc40aa87050fba133c74d83e115e105568c48b4b029a03440c1807f010e01dc487801d0052150c6ad414f85ce007a080c29f0a0a038408087bf01e9040614f85050a4e038429f854105560ba4197801f028e019c080850508fe133c0a783e11461053e82286550fba3c4c382814d0306021c40d8371033d040646784650bd22962070c29f0f223894070892b01e903862e4801e81bf28ec04bc4c5095d00ee4c18bc31355007e080801f004200ec3bd8947070e141441590a90b862514070894e803f040404b80df057e00ec12a877b01c20cb43b8814f24ca0e141b1808506be30fc3a3830f0f7217fc00f40df898a206204bc1010076149c282853f0f3a1b143c986f30f2238a4155877b012e06e41c28363212a387470f92b5261a037c0248121004e02342e1815483730f3452140978a4e141429f879d0d8a1e4c37987911c520aac3bd84a501c2025c1c28363212a387470f92b5261a037c0248121004e02340aac1550dd61ad40dc82d482030084080850500760d4c0d2802106a60e1c17e925717da2fa43788e250cea347a17ec37b0bc210ec3d98637186a17548f041a580420bf41d980e10a4a14fc3c986f317da0e1c2e1899c81c30dec1918685034a2fcc31b829d22b20e641cd816709ca03821d9c36d17c21e4c3798bed183e25ea17ec02106f610ec3d98637186a1754855852507660a74191839b03e623b417e43b38ef60e1c290863d24cd0d4e3bd888506571dec292853f0f261bcc5f689870bc20cac854897686570dec342829d06460e6c1cc81a517e6456431b80451ea630d40f982fd0b1e184211fc987035a227200fc01f230504061d98101007611b41b6823f06f61dec3b585270d0a217c70e8b4b029a03441a983d3095a17ec1958af2895b0e145f6858917d10d4e12a82e90fde0d4a236c439020108fe1c2836d0a0a149c155853f212a1e6c84987910f26012471286f3005208fc54f82d48767040412a84cb04871dac1c2836d0a0a149c29f8793077a090a080c03b02021dec28283b324da0e4c22bc5c307c22c5a1d9c3930346424c854864d029a2dac57141018076132c1c985050ef6149c29f81a321261e44326814d1c4a2dac38384a51d3604021afc5050ed60e1436e81b90b310cae0428323034a060a080c5270a0a14fc3c986f306da1c4c8498049077a179a033c39b095900ee010850500ce00ec0808953112206b443589468203040401d80670a0a21ac1b8852706be06b4195435f8d5223221aac67b0d1d0cae3548a40863b0dc43798e2d221a063a170c38506e2149c29f909521261e4c37983bd048607b2080c03b00ce141446781ad148e115c48383850a4e14fc3cd879117660c1c8d88a3a80770404282803b05c22eb201dc36d007604040338505004222940d6898f175a19ac21e83870f221e4c32682890de624fc014831d047e260c16b86ee848b1bcc71682448077040428285270a7e1e4c71686f306da00ec122c2450d21003e293853f0f261e448498713077a1bbc024800e80771414080803b035a0d541958b1a86ab149c29f87930de600a41b687911c520aac1c290950a42387411f80491c4a40dc16a432b835a149c29f87930de61e447128e2910ba0e4c8549189169640dc3b2403b8a0a040403389230a4e14fc3ce86c50f221de401d832b121642142f9432b865e20043a18b57076623fa170c7931c5a0dbc34886f30489040608080210d06040403385050042132c44f81ad10d626220cfd18916962ec40f640db9e262e2c06d8bd082030db4033810108da06b443083850996133c40b8b2f0d2e0c8c648831b1409040603385050996040443587772579040615581ad072e04043fa819f210a2eda14bc1ed2311019e07f829705c203fc0338355057e0cb4043801f06550d5607f85b906be0b8607f802105d20a5c98886831056428437886fb1c4a1f4c1708397095a165214bc355052e149c84f44ad83ce0f0214bc50506aa149c29f87931c5a0ba43f790a90e5a0a5a1b0c5270a7e1e4c1b886a9077a0d821aac0210a4a141429f87930de638b41aa909f2032254a1d9c29d063a1c545e34355934e31344a6435391e623e43f58804865b1dac3b842e982020a7e1bd80210e7e3a92080c10100760cb407a829f099e0f8448a429f853e051c01d8101065a03d4803862700420ba41a9850500820b9c3e34353914a0ffc267889d1022226a196c4c500750ba6080803b098a133c07a83e111890a7e080803b252a04ce1f085b88203019c0a3803b0202)) (q (ReplayFast.packedGroup 6 0x1e4c1c88e2d20fe2a320f4c0bf003e025c0d3827b030a14d40b08f290b360fb40a8850507c219340f4866b10d6133c48a41e98aa2240a0a8c471180a1c3205fc097034e007c0c2877d1091025e0038097053e02fc0a88465144a1c3c0d481e8817f0a7c04b80bf2142119414686f103523894413901505022a1205fc1a90a0a025c05f8bed05431bcc3c987be817f069c00388e9120602fc47b901525650a7e0d4829f012e069c00382c705421c3c0f442c78a0a198c51042c19ea2150214fc1a90a46426c2828097034e001c14f85410f261e7437986c50fe208d634a823500510a7e84d850511d2239405990991c15025e0d3801f012e0b1c16a8467053e06a416b82c10bc215a43878a3c85af066451e90e7050e284a160c1850582294216ac1a90a0a148c04b85410f261bcc3c88e25058e001c16a89110142131438791cb086e204a16aca9f14410b1e04b85230f550b0629b879f106615a2150c70f118505460d381510352230a0a8c0070e1e22fa04bc1a703520a7c04b82d3053e069c282870f02a1025e04b870f11e50a7e8738148846b0d9c1c38e35058d07a60038a3f1eb628820a8c8f3098a194c80a85ea812f141404b40cda33e1bcc3c984cb09b2122a00fc0cd02a206a40f4801f0a4a08d4520909b08ce08fe1f08b06803f07a40d480cd034e236c00f88c883d3438c0a8c0cd02a207a40d48a410a4a4af484f41e982a203340d381a91209054606681a7074609ec0a881e9046b0a341438a1683d3054406681a711b609fc4644151819a001c0a8828d144e02fc80a8a3482a303340d3800711d602fc80a88f8819b069c066852502a2467c37987931a362eec42483e1035249b20a8c15121c605220a8c5250352001c13d88e50d562882066c0cd18f20522066c1a7202a0e8c0a880cc834b0e1c1b187910f261e7471286f30d8a347c0c887c305ae112a0a8c0071a361e443c98e250de6467c5e188e3051a287a066d0e304f502fe5e18e21116d005600a80bf1d02033206fc46708c22272052c0392099019e3c986f304fe4c02020d12715d1003e1c7909302a21c4c06c800f0e35007e13f8904801f196400740078a0a0aac00f804f0c96001a010c38f0b85007e00f80a503d208d40cf81a501be14140338041004208fc1ff829f0a4a0b043c987bf10e614fa14fc289126d08fe144893e83d3037c03383630082008460f850510d6260a0d2c0df00ce1414020802110d6254a06fc0210082019c00f809113e6037c1b18505034a13140e2cc1f12fd037e4a78d87128a13142918d84814b1924033c041003e008403381ad128e1414052898f07fe261c06f898b0f7e0396092879281bf14644c78505028e11c42929061179e1f044c240af899e14fa052c1ad0a0a27cc4c584c50655019e03382e9065e01040108505053e03d429180a5098a427c29f88a511321e4c1b98bcd053a141484f9344814b019c14f80f50a0a0ba419780410042254c4a384c50f7e0dcc3c988291799025e26290a880cf007c2f4809705d2019c00f89f300820084292842d047e25ec850916b1e65025e28282e900ce007c4f98471008200844a98891128a149479989190fb2172c4a54041812e0aac00f804108fe0d8c06f80a5033e0b5402080a5033e0a7419183990736007c04880df015e025c0a390070c8218e461a8b3d01ca0a2494e40e58a0a0e1484981c5029a01ec1e240a581be02bc04b836300820aac00f847f03d2039416a847f05560a84052874717ae3e7a072c01f0082025c05780df01ca07a60f482e10da238a43b38e1c85c3020c2828147038a05540a68e1d0dfe38a43798791256a2fb405082e123561efc59942e195f23b3c59f41c58a0a149c29f90950f26034437981018f424ad206fc0af012e007c02080df0122067c17e40df815e025c00f80df05fa007c072c1470c7e401a06fc0af012e0d8c2828385008203fc293801f08fe0954155808303d230fc06f82e1038a0d5206fc0df14c502be04b836300820aac00f847f0d7227cc11a810101ca0b54052c505070a149c15087470e9238a43798e1d033a387c95a8bed01a2012409080a1015e029409d811d0dc201ec03886b3003a07ac43a42a185122d5c4f240e58d7214140418155029a059470e86ff0de64ad4050811d01ca3b6211ac06705410406020801f012e149c1c289f3020238740a68aad02ab020c861410186c638a43a388070201025e00f8041035a08d428280970542149c1a9815507fe0dec29f836f0f310dee020829d06460e6c3c989eb179905560d680910a0a0c8c3ff815486a7007c11a8041035a141404b82a1037108d604b8aad008107163e387d11c521b0c11a40e18de6071204bc01f008206b41978083033e03842938505076607a41bd83ff06a614fc3cc819915c2025c588435386da06b423f82ab0f221e4c71486f30322063c05780a507260d4a1bdcb1f012e2ba20f4c19f01060cbc342837b0f0a461c5e586070c16176c3338349167a07a21d9c01f008206b41978083033e0384293814713e6060c0a683b30726066c71486d0876714142938ae90716066c84986ff11a21bcc830814f97da2c52070c5270556051c517814f071614144f98183148e05341b0819b0902133c37f821301c10b5616a832c85fb14141b183850a4e0aac0a3847f0766401c31383d30d1e) (q (ReplayFast.packedGroup 6 0x2842f8844d081a184211bc6851006034411a83930f321c4a11ac0e701d6098473f83c708ea39ea0a8c01f1d49053e6fa8dcf086a34ba010c01f0a7206d400480210a4e03441c2819d0a0a42541b1852710bd0086004801f01da053c010801f06c647c43a380cd183e1c3c712894d128a253c3f48d1e8043007c010800901da053c1c387d50e921bcc5f6823e829f001c1a989428043053c282801f000e0e1c010894302a2254c15791ca82a3007c003894323c625342f48355024a253c1d589488043053c00f838706c600241a980eb004217a4130876301720712010c41b003e2bd498881510a661a14010415184fe257c8f18964829f03b400440b982b21cd2010c51d1cb6472a009c527001f11941604009803e14e40da800f00121494010801300ce141405780b903720f8411b8a3d07d60fb40a88461099e313a05cc50517da1bc43798e291c4a1e4c2798b4b20ea14fc12e859c815f0e4c2e18b1107c20b9c5828791015d019e00f8525128e2564282898700ce150429f8461130a0f8492c40138042003c29280090172141412085ff1f62017c2cf8013147e08d40dc40138012008412085ff0b3e017c7ac8fb10a0a02e4007836d002613cc61c86f3179e30140a740139eb23ec43de8085023a028471181910026006c3788cab1c4a1c1c5e84235846e301461c40b98042007c00785250012251c282898717da0ffc37886f3131e38943c9851b0a8211842ff89851f6202141f0811d1316388c16383ee8043007c007852500120cac08085050bd206e411a819901722c7c0108a8c846b14143cc853f0f221e4c71286f3024a00a405091cb12562c7a080c9590a0a0e442e185e9131502e61e383e30a32178485b8c58801f08d400780b9010a0f8415f835f0a02040417d836f0e1e28621b7ce1505f5040672e810086bf0afc1f0850506be24ec13f84c514a90d7e17d870f15350afe1f0801f000e0afc13f89430e1e253a15fc2fb0e1e258205cc235001e02e415f835f04fe140472e92b50142002c1968461050626da1afc38705f60d7c50984611a190d7e78482fa865b49fc12e85d2857f141415f893b04fe1a3218ac4cf15890afe293838705f60d7c54740b9846a007c00780070a0a08fc05c827f128625242928461101902e617d894112b6149423080b8847f007c215895c846b003c0048539046a021408e85ff07c20f8c7d88f591c46004c00d8b3d19560d2455685af23063e0c35886670d26126a11ac00f001214e412085ff1f623d642cf87bd00be30e42118c051c461ac4005856e817315043c9879d0d8a02e20e4c94312da0ffc4ba40b98de608d2007c0090656072411f88890db60f8c05c90c108e6003a11fc5e906c614141c3851906de39744f892b50142472c7be800b0b8e08fc13f8a6305761a4211fce5d0a4e130c15f823f04fe0c544db423f86c611fc0038acd065a08fa1b7c5e90a4e0e1c17d876315260d7e18b867e8393007c1958387001217a43b181c912c10d5600f8085078e10542d79252865700240f5c1eb226e090464c84e9001e1ef2174c0410332130c8938ade85c30fb40a840978312025a15fc3630bbe129c60e423f945a0664511400fa0420f9473f40098012003c15f82e1162e08fc1f9926c85c3129495e42bf8996003a14fcab907c22afa007c009055a149c28280070a7e1e4c379800f157a290448882e10142002c834400f8012003c00382ad0a4e141429f87930de60a7a007c009055a149c282853f0f261bcc8cf8009055a149c282853f0f261bcc3c8801f001d0ab600f800706550a7e17082e8848738a471281a58fce4622004c1a50012090c1b18505070a149c18b879b187e021415f42438a0a0e140038a2704860bec26589f08487001c51384cb06c614141c28527000e148429f83070f222ecc8d88a1e80130e1412180cd055a002413f835501fe12b41c2829e86ab3c2454c4009855a14141c2852701fe109c13f870f0faa133c0048746853f0a7c12a8505070a149c7148e251c3a1a9c25387d5099e00263a68009253d0ab61b18505070a149c290853f0f221e4c379818f03220ab42254243800e090c1aa835306c60e1421c84cf15662b1c34b808513b20c6c61f435586c614141c285270a42424c29f8289060e05343c989d90de6020c2fc42438996090a004c3631c520d7c004424384fe090a004c3850a4e38740ce804908d21da47aa86e900110b562628ad4834b007c1b781a505aa007c1aa894d133609fc1c3895f17d20a241848939155e25f21aac0cd05ab007c0038354834b141416a81a486df007c003836f06aa03344a6837304fe257a1b9d1370a664c421b7c01f15ea06921aac96f097a13244b883e112d50d4e13f82fa865725a4066898885fb0b8452082e9a33e2882170cbed0d2a0b5e587813915750b560668525133614fc3ce86fb17da2532163c39b1679003e7128e290a0a03fc0038969157a288441a90751696462434a802906da17c4090813710a243541148abf0b32003a14fc7470fa90696003850512862eb41c3827f034a063414482fb12ce17c4847892e83d3052c0c38f76817f14e44878f671239025e28c84fb083e09c200fc1a9017e025c0d3801f030a09ec29a81611e52166c1f690e307c205440a481e9053e119c23288fb051a292214fc5050c9a14942a08d03195a) (ReplayFast.packedGroup 6 0x14fc2e18791009e3d8c28285250a7e1e4c379871b0c9a0e442e190a9001225b44b4896712e2382c21e828302ce0284183892f04a60d2c1a642118012178c0d281a7041b03fc26783690a0a149429f87910f261e747148e250de61b1448887b123e2028401381311d2608341c98b4b23120ef40468dfd10a10836218898683d717fc0768e7d07362ab42d78c36834b17946cd821080ab0c8c02a419d8bc6105a099c0b71de5025e04b8270820b1464227400f8a6e003a080c39d042903d61bb915281cb0bec539404f8556013a05bc0b71db9037e019840f1c62123c02983bf0afa36241ed409d830a2782032c37d2415004e1a58bb4801f06141d84009800e019400f809d0a0a00240ce800f0026037c29381051c52389407288bf1c961f4471687450a7e13cc12340e588ca42648a64013800e254c46780131459003e00f8065033a002404e8505000e296451281eb129500260328009001e02740ce80e50d5e173c49388c708ce2922072c065033a003c04e801f01be149c28280070a821e441738c9505fa28a206fc0071286252c7ad8890813b003c0ce809d058e03d4293809d01be14140078065000e039444480a1033228b448886f10de6090c76240e58a4e141452880e50a7e04943ec86ff034903d604e80df001e007c03289530332252206fc19d001e000406f809d1099037e00f8065000e31bc3c88e25013a24ac4a1843712a502fe8ca84ea813b2cac004406581be149c032819d01ea0274099909e813b03d4080819d01be019400f8007017e131404e8237086e2472080c19d01be0db4282800f00ca00240038b2b0ad21774106812f05d20402106cd41204211cc32241eb86d6083472f40f580ca002400786af0b9d02fe1f080f480cb037c293800f0012001c0ce8065055a428484d909f0de21bec23287d3055e02fc0f58e4b06290abe007819d00ca037c293800700120ab484d909f21421bc47148bdf08ca0ddc3578b2b0a361a7483d8a8f0c6a42b426291c705160fac4fd42ad91ce0ab405f83ff086e0b1c48642ad9656243404e8bed098a1bc41738256848f069407a40bf8a4e2454850909b213e1bc405f81eb8bd2090c07a406581be0194293850503d61414267839306c107ae26786bf1c95019606f852710fe14140ce800f03d6019412341eb81be149c43f8505033a003c0f58247899e027448e83930b860b1a0f5c0df0a4e21fc282819d0012003c00f800706ee1abc595851b0d3a189c267809d046e14fc45982c10f2901960048331001e001c1bb86af1656146c34e907b0c6a42b42d491bb00ca18520e4c0ed03d5037e06f8007039216bc0438bf9082907260ce80df055e07241b3800f003e1414156862f1cbe1f1c3e687d11c4a1cbc36190a1111e0c6483982b5025e0cec19c8247206e227483080f4855b067406f82af0392003c00f88a51eb6149415689a085d317a42dc41c9801e007c003897503320722157c00f01be00241bb86af0a361a7483d8635215a0abc2cf8412855f0024007851b06ee001c83140df833a0024007801f000e037c44d8c510a4a2cac156c5e90b72427a06fc007003e067415780df0a0a0ba445284670559037e004819d003e1abc59580cb2596037c69942e99cbe0ba43e842ad855a2292174c00f003e14143a285250a8214fc06f84c3058f17a407a42af92d60abc44a42c18d820b02157c467055b149484d400f855e0ab40ce88c9001e007c4a6891f14bd003e156801f055e25340ce88c90a4e001c51380091656294c280800e855f0ab416382af000e033417442af80122cac0ce82c709fe0ab406584cb019a002400388bf055e1f2c17d42fd84ae3d6c52a42e98a4e24d451642c7803e0ab400380cd12850b0618c85a2857f03445c842ad855a0674004801f000e0afc16082c70a4e428484f86f10de6090c27980f4858f2cac293909b213e4b1423284c507c22cda160c007003e00240ce82ad057e23ac28282c11656248c72f8437041b083407a42c1922e4a6404e42bf913e14144b790a10df61f4c6038b2b12de3d6c4cd42ad855a0afc066801f058218b486342c1800e25d429384cb0ff50afe1568007033a007c16091e3112a149c15f42c1819a23c215fc86511e10abe357837722a6060463f42ad857e0674157836709960ab215fc19d00122cac06586af057e02a42658d38857f06740048b2b01961abc00f92c924f634e2157c00916561abc00f8007055e149c38b84cb046d0abe0658007112a02a44b684651a650ab627f8139020108fe114833c846f225404e88e88373368c6dc84871ad106760d6800882a3133c56341018a4e1b1c29f40afa3e63efa04ec5270a021582033c523098a38fa014c5b70bea1ca43db402187a220c4366400982a2019c00480d10a0a00a401080ed013a2d2c37f86f307261b6429380af17da11840dc83e11aa902762938505000e0bf437886f31c521e4c0ce853f071e2f92033c00901da00a401080668053007c75285050042002406881010a4e00a42f48261046e02e41c9819d0e261bfc1748125163d00a606880070052027411f402981a200a2080c00901da008400f8101055908fe282800707262d2c38986ff1c521bcc7168063047e467c5208b1b1c723b04348423f957a0c7456140298bc214141c98b4b0e261bfc382926d0ee21bcc3ee802920ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4483a865b09521d0404980288553001c7a78d9281b70e142888363261a177c06d874685430a840d782a9000e0e1c3878d9316910aa6003838715b220fc56e86530a5240dc2b387d90fba1bcc3828f1106e214441c3834717150a8600381af00050a7e14f88b5180636fc33a8e12853f189c3c48c031c0619ec6e04271800e385c58c425f800e2b2c4cb8e2f15dd05be0038f2a80d305bc034825f1b660fe46ec425f880a4cfa123c007158218c458c4163800e191c0b14243800e29147bd8908846f001c2838ac1063227b20f5c0071e9a07aa10dc287062e039210ac2a90216044465b41eb800e07aa108c00711de0c5c484420d800e2c2c18b8aca83d72424466827f11bd06ee0dd8a050c5e27620ddc62d0c6227720d1c0070caa278a0cec00723c906360038ac116422c4c4c68ae70a1a464a0b4c53109f505261c39036826b0e1c68a40cda28a1a3a053c0071a1501b60038168809f001c0274057800e05a44518bfb11f9013e14388ee80930c3412f400f800e1282004c0071f362422003c00f0012001c88580090092001c007806d1d4900ee1da835b00a90026024800f001204d4282804f0b6a06a401d84c5019900ee01d83cd12e9013e0078009014e015c0a4910b06e2141409a8523001200ec007804f070e1dac147892f031a1f643ee86f30e8a22840c8418d978630ac90f8966809f246409a80090076003c12a8969009e06342338abd03322ae20a4c9190076003c55d876b221625b2053c0090076003c0538ac30376442c4ba40a78a0a04d4150800f00121c940508505026a064419a85c280af141409a803b0aca239201dc03b098a04d201dc0490292029c0078009026a015c1178b950f2238940ce8397019a47cc01d419d826a10dc09a8b950f2238945e1879d0d8a47c457440cd801e13bc1ba880b1729029e066800f073605240048135045e0dd40d48505172a1e4c3798e55122202841a2857b11ba029c4528f5b134205440f9853c8293003c0048505026a2e543c986f312220284392403b835200ea066c00f0a72438200fc41b1e79003e09a820d019a068c29b8185033a007c0078211034605247ad870f150906760d18049042207ac0a440cd826a085400481a304220524066819d086e2a92066c211034605243b680cc826b012409a42158422068c0a48049033a236a007c5e507a21b2c8b28001001d08461c880490f1600220cec19d233d08360d481a38092068c106821112ca0bec004843709dd084600481a3041a224c17d84ef0e1e25643ae8b2b019b3d6c066420d8012203c27741eb8e1e23520e5cb2b0369068e28285bf001106361c9852709fe12f423781a30e2606347dd865b01a600a20e2d2ab113105761bc832302ba0a741cc84da83771dac478419d8de61ea20a8c22f06ea399c1a285d8826b13bc00441318a3a14dc070d1750c39033675e8a98815f0d9c1594075868213e2033c7bd0481013e11785270a0a15040578b750f2501260d68009009e012429c81ea809f06b4033804907e60e4c03a80cd0ec6013c14f40cd80ce033403a83930ec6013c024850510d60f8456d4075819a019c1c98049010a01d428285c307c22c7c42a80be819b019c1c98049001202141f980cd056203840988763053d04c617d80670092141449d84cb07c20b52066c0670726012400480850a0a033403a845701c3178c28d85fd0ae218ec6ed8c451d6901d618b8c4880cf06b403a850500ce069c17d813101c221ac4ba406780ea01240d383e10a0a019c4ac864b1315019e1b48505070e364c03389aa80eb06b40048049010a141403a81a702620e1c15885c307c225c2098c2fb12d203861c885c3009d01d60248505034e01d44ac839107c2170c4c540758012069c06683690a0a0c5c1c3805b00ce028407083e100ea0712070c3e1134501d603a837d0bfa02e41f181ca81b703843a440af8a4a141499940a78a4a14140574049835a04d4053853902a21ac4004822f1ce614140d381310a4a01240ce84391d3619544258b0d14f60dc406d419d95e221ac56f40498a0a00240d381310726170c1558049057203048a7887d0016124c88741518012029c2f181ba814f06b409a81a7014e00240d28e610a0a170c027813100922ae44358acc809314142e18049161a212c05f40498a0a21ac0248b28826326144358998814f04d40d38009034a3984004837d0a0a170c02780a702622ae417d8837158a24ec73584cb02a218944eb413180120df40538e610a0a170c1b480cd0262307c18b804915d6307459187e9164904c60008b09160e146c31284710ae2067415e83570dcd029e73085050b86013c004898512d626444ca8363183e033418b89791326320c37e816708e2028409783ed156a3062024c4390a0a170c1b18525062e47c402d86fd0bbe49cc3a380a7016204c40248f451d5e175a09ac0090a7204d411785ff0482422c0d68c370736086c7374135835a04d429c82110d6200240d281a7099e0bec2828525072219e429f85c30be21e4c02786131c5a171c5cf8ac3042a25d209ac211001206940d384cf041a171c1b485050a4a1cec29f87910f261e747148e250de61b1448887b123e204d4546898f162a21740538dfc842b0bec282832d12761184261804f0629084610880090bc60df40d284cf05f6069c28285250722) (ReplayFast.packedGroup 6 0xc6c18a83530d720fb476c40bd80f60de40de8e6d0076140203dc1a7035a000c03d843704960ec4047c393085a0ab405f407b8006023c0d382fb017a069c001808f05f60e141d580b7054201ec0338c3107da05340b3815b20a212a408e88b701a238aa05ec003075611a40ce919e811f02dc0d682a100f612940d38067010a000c07f851106ca023c29b86471cc61f4c36280bd05a61ac40b18d0f046e083c0e0811f02ce03046c1411f831635d46f4803d07bd030661686cf0b6502f62818509074d023e0d682a106ca14440d38067016e30c40a6816710d2140c28480bd074e04743a3874901a238a471681971cc618bc21d4067835a019c04782af06460c1c0d3832f0182047c0998283098504ce0998283062904ce3f0828309b1047e17e8437095a115c0a9865703b21ce43828c6a80cf023c001822f0bfe09048458067035a1ac41cd91831cdd03ae288836a81830d5c1a683471d9e0cf2047c17b02fe06040d68533011e0fac1f683e1016a117408e905108f241f40b684bb054e199205ac61104424002047c251023a14cc1f583e108ba416423b84bb174e30da03dc2c500f621a423c807b00e205f408d907d03ba0d041828252810b069405a80c1010a0f840d6811d0542023a05ac44d016e030408f81a5046a06b407580ed016a0de41a281a700060f2c7d4801d026640bc05b80c1023e03ac0d283cb003a000c1bc80b5046a3ea40d3834501da06b4099813d02b20b441f0808f037a1864280800f0d62372a09ed32f256d04ce191817b256e13847be83a11779047e08e8179058a1ae495b8f9f09c20b7474740b5816e050c09e82c502660472047c1a7011e098400080b91a6a08cc256408f81d603b40d3843701ce034422684810006092c1b8851105fa0e3c07f823d084e10b47ab8e9d07c2047c22b82af0a5611bc64281bd0dfe1c0c19e86f30e561c740c78191011e04dc05a86d508321acc2db822b03b6098a0c5c5070316082c00181df099e31c40cec6f10de61d240ce8e5d09a90676001930d060e08248d8819c84134c34183800304120dbc0de833b061e46c4254420980060a2419d819f0a81077e0d681df0412082c1d48ff10de2150c2a783b71fe2189c62b454f84163fc41d486f10df61f4c2a1882d08da09fc1418359037a0ce22a1c627076e000c150853708e2126426f8bf48413171c104420b835a000c2158511041612040d680030a7f414c215420b835a000c2158ff10c4e06b4001842b07521bec3e983b718ae397c1d84209800617fc104418b876e141c0c583a903be1bc42e38e291c4a082c689418b876e11340d6800308560dbc0c5853f04fe0a2426a833b010643142a0cb57095114fe00181ad08560d8c3a486f30a7d062e1db844d000606b4215836306de150c3a387491c521bcc0c7818b09a6142c0508c7b08d2034476f85408a87000c13f828909aa0cec6118b570756067c25445418a320edc00181ad08560d8c7d285dd0c0a10e4254854109aa397429f45419ed20cec2d8831b0b26316a29fc18f031613f464b45078006069c17d83a90df61f4c28881ad086e0d8c1db868f0c4e18bc316843b18ae124a226c0c10bca1132003c0070a0d14f6003881e8a73001c6194003800e000a29bc0072425149e0038c08804b001c0124525800e2d32291c00716dd1486003918c8a13001c9024505800e371a281c0071e9d1406003902a89ff001c77044f9800e211a279c007104513be003888a89d7001c3fe44e9800e23f2272c00711bd136e0038a1a89b3001c4b144d5800e2aaa268c007105d133e0038b408997001c48444c9800e246a262c00709a111ae003846a8987001c54044bd800e2ada257c00715dd12b60038ae68953001c58144a7800e2cb2250c0071241126e0038b388927001c4d2448b800e2bea240c007163111b60038aa288d3001c5a34467800e2982232c0071661118600389a888af001c58e444f800e265a225c007133d10f600389808877001c4b94437800e263221ac007114510b600388588857001c590441f800e2c4a1f2c00716150f560038a2a87a7001c56943cd800e23ba1e2c00715ad0ece0038ad88763001c56043ab800e2b721bdc00711990dce0038a3886df001c5324361800e25421afc00714ad0d6e0038a4486b3001c52e4357800e281a1aac00713b50d4e00389d086a3001c4df434d800e24f21a3c00713c50cf600389ec8677001c5054339800e280a19ac00713f90cb600388b88657001c4fb431d800e24a218cc00715390c560038aa685fb001c54542fb800e26b2174c00716690b9e003886685ab001c59342c1800e244a15ec00715290ae60038a4e856b0e4c29683590fb21bfc5e8819b0c9a3632159c095022a477200bc01708460f52125c007035e2c82119c007131a449c58e42318d0e1a242af421988ba3f22009c1f901ee03c40df801d05460e740c2801319120e740c28bbd03df1ac430b4013860e06f41ce815f03520d44118811705fe411c0f782331cfe06fc0e0824b0432302c0098f370c2e1ac4726900d082a01a4106423382be045c0f7830706a2411c1ce82ff046606fc0e08ee51f82157a158ce931cae3d5a157c00705422c740d3800715822634003800315160e3c156c007235a2c82049c00715b225cc8938ab6805314a428886d107fe38a471291891696)) (q (ReplayFast.packedGroup 6 0x1352057c39700da48d41d5405780ae02bc215831d0952069c21c82fa815f015c0d6831c80af000c2748263015e1d7425082690d5e000c3ae84a10ede06a434f863700ae1b7c12b40af80062cac26484e906f602bc3bd84e503520e24114836d086a14b45f686f11c5238943778b4b23120b7c72440af80060dec59584c906ee1abc27483cd06ce0a5c19680af0942146c34e862703f2419214bc36700062cac26483770d5e471c27282290df22fb2131c00309d2132c004836304c509a643d83cc84c710e421a82618996149409a82418a52090212ec3b1051a0f52121c4ad051a0dca0b7c16f0485091e05581dd06bd09060128256846b01b463a83b0844310ac265822b0a32088420f4233804a06d2115c06d03b108861b8806d0dae46a41d8421d8aae2e2210dd1af07aa135c1e942118a2e000a0b4c515083605a2107c27b0c9a4682105c02504f50826146823d01fe090a0fcd3310e61077605480b30991071e11e80a90439065e2c8908c831f3aa4995416b881604e65bf803d185d04062898fe081ef0e1c1c882fc819f1ac429b8e0c813b1a2c29b8ff080f3039414383b0809f132c250818f02720f32012c1ab009e02740be81a9034e033c01283b1009e027407880090202058429a80f702ae12040b68139030201e41388d68819f05ac027c197004a069c87180cf009e0392067c197019e0dfc0fc81a721c606a40e381dd0986077e43d846c83bb0d8c00483a703ba1d248f3848a83bb0d8c0ee83a6838f065c0fc81a9034e002408081610a6a11c479483eb1ee2127c24c812f09fa1bf20cbc0cf069e07e40d4802521c614d40c282fd0762055c25684711b120fac20f82e10a1e3a34215409d8352009408081610a6a02740c1816b076203dc0ab84810652467c19e86fb0f6a1f4c1ad8e4b032e10aa0b5c09d004a04048718161035214d40b580e523e203dc3a491e708d905ae1c18363004a06a40d38009030a0e9c3a486f31c5a0a1c1e68e4b233e05aa07bcf29075a127c781845d0d62458a04ec0f701e206a40d38025001205fc73f8209038e02740ab41dd80921d1a0e3c1a9004a069c00480f101ee39fc10490e3038e065c0f541c7835200940d3800901e203dc73f8209013b06a40d3812f01e203dc73f818f00120404342812f070e1bf45f884fd0a16027424d8035083630820c7c00918ca1282012c1a70352063c03684cb004a2e34961818a804b438c27f818f034e058429281c7258600940c141c78352069c35c8009019e0d2c3e183630e8e04d471284d30d4a016c2f880a122ca41c426483ed17d200740e3837a831f06a40d38009031e07e4067818102fa0d2419f837f00da0b4426585250c4e183c3e1831d0e962f2c36084a10d0213341f082c0831f1ae40d390e30d7601fc0ee402580da0cbc2728283004905ae18e91e90941040601f810082af0ec4256887b090104060c781df0d760f841f5815702fe04020abc16b1e8e055a0efc1610a6a07e4067834f07c2077a0c7c3e102c2360429a818f03f2033c1a781df9eae3ca44018b7107b5055e0b5815716e20f720c7c1a9034e06ac00481611b0203c435d86b902d6077c61881c104121a140c742098d62058a0efc1611b021aec23c83eb02d606140be8f910f1a16045d141dd83520692098c76d0261076e8ee8c3a83b30ec424091e30855070635b871f07b1069628284cb033b1394141832c832f065c03683b1171a06143b691e9083e120463a81390dea1dd4123848d07c20f920cbc1a70995063e0c2841b0a3a12d20c5c32316d905660d7806682870c6c09a413d898245fa099c6530269047e28b8bc4822f1b6c61440ef8a2a207460a40db859e3aca06cc5151f4902de0d6843516563c7c17d80a1191a01b421d40b19656136421d839105f6478c8d682c70925001e0048003062e0c6c003833b033e0eaa003c0090636069c1cd8307000e067c14e834d1b8a00ec3688350800f069c1838007016e33240f38ec30da202c2060c6bd053502de18b843a81630c5c1ea4013a3360d6a004c00900261424188806d09d1004e00480b10422001c18381b50026086a058c06d00120c6c19681b504d2139413f81bd06f50026265800900da08da004c4cb001201b42844009860e00240da80138736079c0af921b238a045c15280ef20ce218c61a4009899601b41d882fd001202c40af839d07220ec418380b7002616a42d68dda816f0a9417f865f08ae0ab475e85fd090102c617e8369099610dc91986ff0e0a1bcc71687dd0dae467c725841f090210ac72685fd125618ec36f827a810b43042aa407b8ae615e430b406780f60de415581a7035a019c05b8003010a10b421b824b0a220dc429680b1095a3ccc32a80bd8fb21f745c586f31c5a1c1480c829681630e4c14e8bcd0fb21bfc5e890372312193422b814d11960c0435c8b7d00be3b62042c07b034e02140018363017a13bc17d84cf0a1e10e425480c10e8e1d247148e251d121bcc5a584d5032231c406c80b11bf9030600190cd063606f419d40bd80ce069c03d8363070e0de405e80c1087a0a745e68749074e0c6c0de834c81832d5c80f8748817b019c03d80bd0a220e1c0d680030d620de415580b70a5a030414e81bd0a02183c37e8c1d01b6121c007847f07c23d5c6d440c1979a1f6437f874920ea2d2c410825d1256) (q (ReplayFast.packedGroup 6 0xaac02483e51846097c14387471d120af20b8d2dd0fb21bfc0c2818d0a5a0b041e482bd208a311c05b81e702e106360c2800307fe0ba20c2d2dd0e921bfc3ec818523120534296839312561a9c32686550ebe02dc0d98b09184609fc1448ac91526067c4fa4185a5ba1bfc8c4814d0fb214b41c9892b0d4e41d432686550be21d7c05b827b04ae0f24549828b064a27d20b8c28b0655058601d80b682bb432c0ae415fa1be264486f81ab05a902961eb83dd014a2e0a0a8c4e119b104962978c6881f702ac0548a5281e709fc46b40cd838e073a05fd0df0df61f4c3788e25070a143c14382bd051a284c81c852d20aa2a5c5f8866f1cc502de05f80b715be06c425740b7816e033457880f312f21fdc25740b7895e2bac05b81ab12f103ce0d584ae819b12bc07d9039146102de2878363070a02dc57880bf11ea211486f8bf10df61f4c337868e817f06bc25740b7895e40e451881af01f502c61ed8e1907b102be28c82310abe430475385448127024c26c84d10159024e0d482fd01ee364a024c1ad0092024c11780af035206b41ca80bf009e0dd4058910f03e602dc31988dd058502de0f9839506ea054405d8292816302dc35780f2812706a40d68093009e02c414284d8816302bc04980bf035a013c1428124812706a405880bf06aa06b402780af069a033412a80d724662e2c37f86af02e2024a066c35506a60e5c11791af23e60cec37885ed18ea0cd2058c0b1019a02bc0d484d9017e049607284d10d5e057a058c161019a06a405f81ad009e02bc05880d724662e2c37f86af1c5a05c41d581250a6e38ca0b8ce2d0de6467c725865308d217a441e4161819a02bc0d6804f035202fc357809381e6024c07284d102bf02b426a40f388760bec22591a918e9024e91986ff0de638b404983ab18ea133a049c5111cbe024a066c22f019a2d6c33481bf1edd03360d68064817f06b405ec06d009d02be05380ff06ea1d4c03240a7835a013a049c43b10b60f4a024c049009e024c0d4806d097a12b41c38d93006d024e024804f00da019401b80930c5e0ec43f68529004a0eca049c065009e00dc34586b100da049c0048049012602bc053827b0a220332053c53502c2029a057c68b04561fb42698c54814f3ca42388b7103ea3c0c6e440938d1613f462a822080cb06a4024c04f00da019421d843d006e0e341b48e4b1b261f1c21b8655071a0c3414c8e250e66012437786a505c61364113908080cb013c036806509f212f4056803680cb44d4027803701ae0344036806522821f1a032c68b1c96039421c80931932086c0c6404f89d6013c21a80a700ca13a2053c0af009e10d427580a701e6129405e83cd017e0c74098c3770ea503ce05780a7009e10d412b8131079a03ac18e8377086a1d4c07941318e2203ce89384e8817b02bc38880a7814e02be02781b4814f013c21a80a7079a13ac357831d015b03ac05f40a7814e13a402784350d5e1fe418e40a7809e10d416984eb00cb00dc28883710a4a464c05e9044809f029c03281a909960d8c0048241026a1934329827b02e230f402780a78352132c00484e907022d5c3a486f3006e4a243e284a1014e0dec09281dc814f06a426584e916ae1d2437980370f8a02841c080090046171c6c983cd1fde06f40ce40658352132c1b1800904c20c8c027c15f04820f340d484cb06c60024027870f041e04d202bc6ad09ed00de0538057015e03cc03680ad06fa178c01b86af0eba16d463980650c4e0d2c1d7830702620a141aa853d242e0ce2098c4c303be039201bc05701fe029c05780f300da02b42f1837d0a420694392822f01422ffc8fa8037082e2bfc77581fd0ae20dfc27e805b02ad049e1b48363076102b607f816f015a18cc036812702620dcc1ea830b07aa0dcc14c86af03520d840c982e506b2119c28d858307d61372098c28b015b01b41aa83510a7a0cd41b380ad041204c40d480f5069a08fc1a9413186ee1abc1a3853d06aa0c1c0d48193069a0ce436b838b0a361bc483d869d1c521ccc0d185db0c6a0b8c9198b4b188a075c868835281e7015c05380af01e62cac2e640f3965603fc3b6816e815f029c02b80af01e606142f0851d01fe1db420d91cb1f4a04c401c8db5247503ce02b80ff014e072c057c0af00ae03fc0798331036907e61b0828109b103ce02b80a7015e1734079812701fe032c03680f50d5e3494131828106e60c341ea412781fe091a079c057014e02bc2e6806d06ee1abc1d7834b01ea03fc11e875d0eae178c3b7825309c2137c07991c917fe3be48fa8d6503fe104c806806d074607e4093826304e6350c12d823505b6389c21e4273820e035c12c8cd50896124c1dc844e84c7130c18680e4846b331c0888d58824f05e41118453001e08d40938d5f0cfa358a093c1271b3108d66be867d1afd07e610081f9046a088c229800f1ad6369c6c58dbb1b82161c2c24235820e339a0fccd4b001e114c10a40af80ae02bc0d48025070e01b407f800917e2148a057c05701fe06a4012827b095a107c11a91430de1029e02b80ff015e07e405383aa83f310ac25481f904c60bea134c0872399098e2158299070203fc004828d050e0dbc26a839f045e22dc2ff874704e61ccc0eb865505c507e671784a8815f12a40d482fb0716015c32a852d0d4e1f7438280af2466) (ReplayFast.packedGroup 6 0x1c84023821700da03c4806813f0dce017c0c2801b0c3e11f430d829e830b15ac027413f88862e4a04dc0f1201a000401f858b0e42026c22e81850886184204dc03f0b1603c473c81b305e23bd4806806d0002011c10b805f0e42007404d8e95027e06fc5fc4193896612dc208413f812a2ef47bf851501ce013a078c001007e162c0788193000200fc2c58047042e16042cf8ba30306011c10b8001007e162c078805f0e4206843738471091e11d40b982f9053d03c60368513009e03b401f806d0a26013c02f8e7901723672036c001007e162c02382170b02167c5d180ff034608ec07883df00da04fc0e38f5d0dcd04fe036805f007e03c42c083df0002011c2c5859f1746085c07f81a3047604fc73c80b91dca11cc248855f08ba060c7d7824f1d2904fe2c5826f1062071c0c1813f1edd071e0d086e70a2601240da406d81e2160401f83df0002162c2cf8ba3008e085c0d1823b01fe1c845fc90c300da3bc40e3826f25f2051c418849c838f068475180011cf23bd474a81bf859a0a7a0d9c26b05ea39e2078c001007e162c0d98bf900da05a4000803f0b1616042cf8ba3008e085c078812b825604a2078c0010b0200fc2c5859f1746068c11d805f003a03c40008581007e162c2cf8ba30562068c11d805f003a026c0d98bf900da3bc429883c7008e085c07f8721037e2bb416587cf04d639e491e829e837f13c400081830966187c7bc829e8367000401f858103461c842c5859f1746086411d41a381fe00fc2c5859f00be160400081a3012a00740d984451e861b9c23d845d0f5d06ce07f8eea8347011c10b803f0b1600042c0859f174608546cb87210346041c088867d1aa5068e0238217007e162c00085810b3e2e8c10a8d970e42068c33e82908347011c10b803f0b1600042c0859f174608546cb8721021619f465f419f821632ca0c9c4910dcd02fe05f930e8323332c0878ca0830b04ac37340fb8076133407d407d9996042c658407380fa01cc00e406980d2105401d4171800602f20b0c2110a2e02f20afc067009d024e04984d482bb194c12b41098bba43041189226819b348c0878db0817f04440868d1c816f0ee401d40a9898214441b8862d203611bc3e687d10eea1b0c2448191076e31b201dc03b01520f9405b80bf15721a645868513019a24040848b05229a05741ff86f1130a28f48858e2515064494584847125e5042601d80a907ca02dc05f8ab90d322c34066810901421f14378818d02bd042605b8fdf015200ec1f280b7017e2ae434c8b0d019a24042e38723190e28f42f28b04817f0424054803b017e18bc084803b0152058405fcb0d07ca1ab401d80a9016e03344c280bf160a305c1f24161815200ec0b083e502121fdc4c24161807602a406689010eb6451a05bc0a900760f9405b815f83562612084c03b015206ac1f240b7815200ec58380cd12020f9429680b7161214bc0848b0d0c5a000480c91e3218e1f1c55c8a3d1c5238945fa92331e6613d40c98a82821300ec0548c2707c902de05b80f38fb224aa05bc0a900762c1c5fd80b7019a240428586f32122183451e86531c222e2c58680d7174a2a0a066c03b015206bc1f240a9836206b416080cd01520db407986ff0de61f1436b82e916560b52079c1b1021203cc19581a9089e06b41609233057a0e5c8444109836206a422781ad0a4e0b9c35780ad05d103ce0d881ad05820a2c066c049057100ee066803b01e60a340c28948819b03cc0af803b02e205840cf87f7051a292406686ed021202da0cfc0f3050e00ec1468a12821300ec2ff80f3021239141478f69136d03ce0af803b02e2058446280f311360ffc3fb890c81e705c401d88c502be05841ff890d0c0603ca0afc10902e2245401d828d14a100ee084815f033e2b3401d828f037a27e20afc03b034602dc0b0843916ae1d243798c1102bd068e0d181b3000200ec147828700aa27220d9c1a3033e00ec14789d6834706f40cf803b02c20a1c53581ab240225aa0cfc3871b2604240cf81851331067e084803b050e2a5c71780b724020a3c4fc403b807605c40848915033b0e1c6c9403b82e2058401d81ab113500ee01d8439016d00ee0b888e7074606f401d89e68213309c0b040e1a072178408486ad0f06145c29880e0832738f405b40db81de3df406d8c1a830b06ac0b04171835e05860b082c1051a0584160806d0a4e0e8c15c817105d20df41c3820d0e1e47c45f884650e920b5437987b3233e129c4d7871882e30e1c0b08d930a4d05860b080b706220e0403382b900060ba41b28d9525121d2425386f31c5a135c16a860f00461f141d486270b8e028409786a11ebd058603382b900060e8c1748365034e113c1c28161057a001c94483a7094e1d2471684d703920b520b0c06704fe0ae20aec185036202fe0c28427017e02dc32a912717a209ec3ee8705231205343af8b710b363dc40b540bf830a05c40c687c70e8e02fc0ae91f1147a40e49108b0c82bb057446288e712020a0c0de88b082bb035c5c5864d0ca609ec0b3875e817f057454180bf11ad05760c28171031a1bc4000839b0326058486f8ab902ba28f20b0c2d3118a05844734193830a06343a3819323e224020c9c185031a1bc463a418d8a5a0e4c7148e2523121a9c495814d0c9a1d7c13d418582e2065415c85270582)))) (q (q (ReplayFast.packedGroup 6 0x1a42a9822c818f00b4720409981fe02640168fd48133012403280090262042c08380ff16be2d840708bff013201a46748a4d1266035c3dd8591018e004c05b8a85051e272a063cf1d16fd02665ff80392012031c03c809902010386083810b16be14c407f8515226e18747a58c1701c239bc4998cfb07a2182406b8013040e18b44e94131826204446a8803b027a353c0378d52826332f465d80c9025632e40378cbe81eb349c69781a31a5901960d8804981ee03fc03281a501ea03fc05e80f7024e024c84280f701fe02f40d2812701ea0124098828b06aa466c19d4131817a13cc09883d481eb03fc05e80f7009200241b084d908760a2c1a6833101ea466c17d41a581ee0124004825503f248cc37f828101ee012407f80bd07aa0da4004825503f213cc37986d706be2cac098c0ad06dd049e357813081cb039409381a5035218c44f441a9a0720a3463c89ba834b275414690391361049e072828f0516049c31890391441049e145828f2072290207bc0ff001206d2072c1bb051e2f6a03cc5311d663e52009c0ff03960a1c14789cc801306ac00980ff035202f4004812700f20bf4099820a80f3004c0d480ff017a01e409381a503d60a1c01280ff04f63af42408009017a03dc156851b0ae2189c37b81df027e1f6413486f30dae148a049c09301c9004e0d580ff017a06a41049225006e442c121825d00260e046c942098352442c08f41ff93be0a3c571411d8476047402741fd8a263e4c8598057059237ea0fac18d0e8d07ce183901f0fb107a60d8804e833b0324671415982b206744c4415983d2227c1468159129907b60f4889f127206741478988833b06c42494159892640e44d38159033a25ba0acc159113e06f4147893883d306bc24941e786c209fc26c41dfa06e115a0eec0ab130d075e708890483ab3074457406b8a2601aa0e7cde5019238020e5ca871ace2412099c529026507261f985a4838f0fcc26241bf87e611aa0d9c3f3078500ee1fe803a83470fec01d41a188c600ea0c2c4cd007505c61fc803a82df0fdc01d4155877600ea0a6c403007504fe263803a827b101c01d412d880a00ea095c401007504a61c3813c823f03fc0b7411784622e8a08ac115085103f6125890a81e3047c0b8403d807a0f6c1ee8491181d03b61b881ec81930fd401d409b867a0bf413e835a812f14e426d828306a101b6238805d1e52056c04b404787da171407c80fc8037061c0b44015807e1604000805f0b3e162c5d1801b002a39e4036811d01920f7c02380b920a1011e00a8e7917f20a742c0803f01920f7c04d801b0002162c2cf8ba300da0474023821700be1c8405c8155003a0bd477a823906ba09e414f40c9800200fc2c5801b0b02167c5d1806d023a011c10b805f0e422dcc2238611025611647a0409b800200fc2c582b1003616042cf8ba300da047400a8e79008e017c390855f013603245b9844508f613ec22c84470c21032610b803f0b020f7c0648bf907d24bba064c581007e0f7c239800104920bcc1268d291d2a0bb4437409b8b3e16042af8001007e162c00d8ba300da047400a8e7900be1c8427884410132007422a86110b0200fc1ef86c901923bd47cf406d802a39e400d806d000200fc2c582b10b3e017c3908581009e14c404d8c1b07be184422f84f10b7a157c1528423003a032477a82f7079e2ef40ea40c9854a160401f83df1a524bbc17681d51f220bd45de409b8b02032404d806d009e14c401f8ef10b16006c02382170e42115430e87c9053d032604d806d009e14c42c0803f1de200042c582b1008e085c2cf8ba30aba16ec85d812b022d026e036804f0a62160401f8ef10002162c2cf83df0bee157c2398f74802b006c0368001007e162c02385810b3e2e8c0f380ed01e20f7c04d85bb002a013c77885311b6d00562c0803f07be069c08e86c904a205540a385ef08a2005204dc581007e00042c582b100da006c07680f1008e167c5d1809b023a1b2412883e10b16167c5d1811d034e0f7c0f380152185026e0008581007e162c158806d003603b40788721009e14c404d82510191026e00d8ed300da013c2988581007e3bc4000858b0562006c07680f107be011c0f382170b3e017c00e847509f616f42af83e1054e095c094833f06fe4c4c77f8d3d03aa39fc096849d029a1dfc04d8c670dfe1c0472a873711fe010432e88f0825339f413b8bf9068634f2078c58b0b3e2e8c02f8447023a0c7c027801d0a62104423d8043183503b60008581007e1c842c58047042e18442cf8ba301da07540948ef10a6203c40c1813f08aa07a209fc58b0b3e2e8c0c1853108aa3c1a078c0010b0200fc390858b0562011c0f3861101da07540948ef10356017c078412980da057a076c0010b0200fc2c5859f1746011c10b82b100da1c8400d81e70c2209b4133805f037a1f3c0c18129034e04741f08015088a03b2094c58b00be013c77881ab01e30f84076c45908aa48640b9409b913222540ce88a48037006c2c0803f0002162c036826f01360994078900d083a167c2af8f6f01da11ec0b4804e8137006c078900d000200fc2c58047042e16042cf8ba308861b9c0958f6e8037000401f858b05620f8407880010b0200fc390858b008e085c806809b027e167c5d1805f0dce006c07381290039006e000803f0b16) (ReplayFast.packedGroup 6 0xc6c45987ef037a4aca063c0af113a0e141d1804f251220840fa8916818b07a448180c518f2245a062c0af113a07a44818091009d0036006825703d2230c05e8363018a232402780af112210e463c88c1117e031c45e86ad119e0aec80d40c7815e224429687ef1196229c3268142818b003412b81e91186013c06289f3117e47c43a3818d004a2242062c00d04ae031c02740bd809e003412b80c5119202f4063c8cf03560ad444840c583d2230c05e88cf24a2406c716804f070e3e3494491e311820c6c45f81ab114e22443f782b7117902f60f4800d04ae02f446488c3009e06ac4488c79087222fc4608e7501e214ec72940bd9186013c3c288bf03562244048c1f523e1003600681e91185003600680af112100360a487dd0e0a1f64379800d119e159c1c386530a521c3c3f18511033603b45c5400d8e1e22fc00688c10a52024409488c8815f06ac027400d829200343ef4093846e1ac404983a51a9901960248064813f027c1548156813f14241d883c50a064a2201dcda11b5600ec670409b9ba633ec01d8dee810b313c0968c6280fb01f4754807a80fb144c119407b80f637846f981711a1101ee03d8dd7029a33ca03dc0c9007633fa02fc07b035e01ec28981670a2a0c8c0e0807d00d2060c273805f00f6144c270816709be12ec28a8323038201f403481830362193429d81ab053a138c1e08efd069640040de80cb11522e2c068809f07da074202fc05f174101f603d81610a26059c27084df09760c8c14e817d24960cfc02883c080f702f435c84e307da01ec61c80e7058a07440c5407b87da05840d686b11c6e059c35c832309be117403d8f290602147c5be8b73001501ee1f683eb0d72058432f8c4500f6021428f8147112d01ce04b809a805301f405780bf018200a41b084db1cba0aec1d487c51c6604bc0508627017a025c1908d4519a60cfc039800b057e07da014c27f062a00a426c40c1817a02fc0578387018e0d8c36880c10e920e9c1838289018a2abc8d8834c818f02f405f80af00fa031c37887470f8e0ea43e287c31c6604bc05083070c4e05b4669904f067e01ce82e908b012e01cc0e189b90039031e1b085331c5238945a5907517a203442f8864d21aa3ec422f842308a64c1408e40c58a660ffc368827f09b2346418c40c18a22091205fc0af00fa0dbc17d80bf0fde0a2419d40bf84fe1352057c1a7017901f6033807c80c3045403040ad800610ac5cf901909ae171c240841f01720412013c3710de638b439383a90f8a38cc80c8027024604ec31480c081473fec98640958006013a03ec0f7009d01960d3804e809b06b4025c049009d010e75392c0803714bc714858d1695002600d828d051e002407f90fb070a1c2400988450a2219345f78815015a40dc4d888cb04f5006e08f801b051a0a3c61389c08037047c00d828b184e291a00dc11f184e27ba009c013018e006a009c04b0026006c025800901fe05e40bd83e104f6194c03e804d0085004e0bc80128097006c1f080650096004c0c08d73012a042c6ae409583023522032c0ff00360f8413d865300ca01f40c080cd012a043c6b9867d1a7502566b9867d1bf101f676b8cfd021a34c2032c0ff00360f8413d80650216194c6f8406581fe006c1f0827b0ca6357c6f8804b021e34da025c04b009b0254024801b01fe013406285150bca3e940378218809b012460b80ff0186038c30580ee8097012400d80ff07c209ec1598eeb007200d4026865300ca04446ea8d7b1be2012c6b8406599a2341c6668cf10097120c004801b01fe012a026c1131cde0f1c1f1806903c611242d5853108361e7c057404b83fe05640a983e104f5010e8fa8bff012a076c1f0817280570fac08440138026012400d804d0216365c02185a701ba085419982ab02fe01f40bd8065001239bc20680a319d206dc12c804b017e1b8437186e5090600ac7e8874f0f021d640e381b301a615340f286570ada07b467e81fd19f5037633d867519f63dc467e40bf9b2e01340bd817f0666019479f807c8087365c085823b009a0a4433e8677042a12fc67d40139b2e004c0268cbf008619f410a40438086004e009804d001239bc051883901fe1824661827504b627144e384391265010e1838013009a08ec07f8cbf1cde028c2c380090092006c0bd817f00d2019419980430d5a02fc660856303921e8c3a78eef198e031e1f08666817f171c3038cc304ea096c4e3893313a60e4c01140438c2a185c0a8807b1c36010c31c8e70802702fc10a80131cde0372009c04d02fe365c11d85a1097e33143368013107102fe02682031cde32d2051ccb50216335a032c19f199d01365268065020e00240264061888e0382026c0611b2e044407f8933107201346a986770ce2355c66e8d58809b38243048d3f0fca081489a89c4802701246cb862700ca32fc6638cb1090a01343338c2f0025013630490a280373f7400d8e6f018e08ec22e804d01460444653812b1951028e6968ca5027a34ba026c10f021a33d466b820719f233dc0db867d017e05ec0bf8ccf03220134090802705d61c2c05186b4818f03fc96740998216040c07a401b813203fc08980ff0132031c0248515003600e47d28c1701c3182c034401b81fe0264024800900b2145406380951df2007400086d3003611ec23a8f2707e2)) (q (ReplayFast.packedGroup 6 0x3ca200bc01700ea05f40344017802e015c2be806b007e05e402983bf019d01ae032817b1e52166c7b883231e0100fe00b857d092e11c40278065030605940ad84b900023a7401f806d031201ac27d83e7084a157c31c801503a5005e2f4808d011e01941f683e11cfe000400b80a68057033431180cd02fa034c03a83e1005501d623880be8057007c1f585c7000a03340bc8057005200dc032802b00ea027c74f86150bfe0e845b886650bde18845de402b819a05e402b806500563ce42bb89bd0c8500ae2e38005004e0fac0668179003e014c000817d00560a7c25a866508462fac0bb40a38146073c095816f1bb9034e06681790b8e15e40028ec7019f46942cd8116819b00ac03280cd07c2033c04280d308e200042088e9281a74b5c8258d810002064a067c0650c16024c03a8e50802b0054112403b8076033c0b8819c819f337c0a68da2819b01a430583e100f5026e3238bdb009500ae1f0817b02fe060400f809b010a01a402b80650056013c8d28471011a1e345fb859b0c723c3c753402b80d2021403292d71d3210fc015409b830201943058605012601d40c7807a8097026c0258d0502e23772063c59b25260a7a001c40900050246048800281830364001406b80d6000a05fcfa1000501e603c8002817b309c00140b981ca000a054c0a9000502c606d8002814b029400140ad8162000a02bc0570005029e0b58002813f0494001409d82d2000a04bc4a3000502563fb8002812713b4001408f96fe000a046cc2f000501f660d800280eb2e0c0014073982e000a033cc1500050196297800280bf14c4001404f8a26000a026c1af000501263568002806f06c400140298356000a013c5490005008e2a38002801f1454001400b830a2c3a003ce910007000c026800a80070124053800f000e0d6c024809500ca10dc07e804f0006023c1d88323053a0e648d887c70159000e007800706b60bf41148065086e0e4c024809501fa0b4c001845703be0ab401387d8801f01240af4007801e0e8c005803706ca019401184610e1e04cc0a4843b060e001c3ec901f03cd008e00783a300920254005804f0046001c01482a0804714b41d1803706ca012404a86b1070e3bec2f886130b8e008a007c3a30006002e024804f00ce017c02480950d62003c01b800b07c201240278067012a01cc0f78e9f194501ce024804f010601ec01f878680170004024804f00ca0fb4401809f0d722dcc00580e71db1003e02480950d62013c033800f0cce37fc02f820101063444039814d1c1d017e024805f009d00463dd80111f3101ce0df8fb30f59017e5568072806f00dc024804f012a017c1258049009e0a84001c3e10005017e01b8049012a013c05f824a8037120403a890500be2a1c2ff801b0de245345dc8b0e80371204712801b12562c5a03ac1af0901017e48292330e0a1f744959045162e017c5714071801a2fb402d405f87c2007e03a803100be000c0d880710a66007c60b854b1eae01f200fc05f000614cc2a48001012602340428069003e13ec96b84550c210236001853302ce024c25d865f07d61524304860b0f1e0232049c071004a13c423b80b90c12182c61c804707d602362ba855e80eb0fb404b832302ce0274001809308f200740a88477018a02e40be8075011902e602f8f5700d1027604b853b00be01c40448f57200201a203ac4b100e9025e001809302a21ab40498479003a000c0a88477012e03148da409780be024c27084f108f200740018097108202ec91d409780be024c1ec805f096201a40c08647053d024e1f68097219e024a04bc0030a66059c25d865f00be06c40388025182e152c1ec807d02fa025c04e40a39bee374c0d18dee813b05b460b83eb0a66351c30a861708ba416406588a90d362fd405e8c4300b5025e00180710362305c299854b00be0f6403e817d02da059c1f6808909c612ec32f864d07d6009487785ad1a8e17dc6ed8c3901a22e2c454407d80fa01a2049c0030a66059c25d865f07d60fb402f85490002007c25a83d90842108c2af801d02da05f42ba806880bf000c05c83ed0002017c00e81890846040202fc0030002017c8d386610a26059c2388533028a04e40178fa1172e060c3bf83291fea0212038c1af0005012e051809a8007059c02581810006013411980710106024c0be811b023205b4162860120e20d2c0744093830208cc0418533053a0a8c162842301ce417c5be80928007049c001823280970094025809706460c9c19481b500ce073204bc04b02ce0fb429980c7030639fc0c4842300023c1c03d404b818e059c04b8183025e012c00181ad013a030429f8480813b02740b181d9062e0eaa04bc323064e0ca402580670006033c13889c3012d031e02581ad00061ac2062c6090c1603e487740af83aa223a051c14d019233ba042c0850146314c09e8b5e814705340958b66810b02145b1408d86460a74000805f02ce062c0d780510602015c925405f80be14bc0a38471093a062c06f8fa080b7016c0f4890280b702bc44e80c511d2013c063891d087223dc02d831b11661fbc46c90392561016e057889d018a23a421c88f70a5a0d8c1c283a30fe6013c09a8133219a028c32682570e8e38a4712818d122e142c37e805b026e02344658dfd11b1031e057889d018a23a421c80c711ee) (q (ReplayFast.packedGroup 6 0x4405e8b148023001432980030156143c00880d101ae001401b80bd151a17fc5e880410fb20e6c3798e7d00c5004685e8004801f14441b8852b0ca60e4c0758e1112562e2c3ec87dd0de60ef438280ed03350036003800f000200dc0028003005202f4006805f0ca62e2c06880d7226e2a32007c001006e001401480bd001a0664054801a801b263c05481991311001e05e80068013000404385af0652005403440078002001400380870b5e01a400a830717cd001e0028003051e00a401b8009000e24fc29483870ca646b40a48365026a07cc4974007806e0014001828f00260024143800713a61c3c1cd910f13ba07c402283b4800f194c4224005801600dc026827a800701340028003006e001c014800f0a52194c49587db1c4a39a422d86d101d600340de88ea801f22642b3889e800f001400080030b5e021c0348037078e00a402d800711320e1c3d291ad112206f444a4007806e14a40028003000e0dc400085af010e01a40058015060e057409a4005800600042d7808700d202f401b80fd0a520e1c81b81290fb2248c37983c7005222940488071037a23c2001c0bd0006005c0ca8011000a016c286803701e61bcc038800f0ca602bc39e8307203e22aa007c00f0021005e0088365005200e44474011800a00dc02d800700522262003c3710a1a06541c98e1101d624ac76587a5120a23943ee86271186051c382837917e60712002c001006e00a40028007113206640eb4007800a0d940008029017a00dc2948511000e052432987d906260122007c3650071001e04a8005817a000e01b80fd11760d8c01c4001800206040058017000601a4019800517ba3002002c5e500cd000e2c880030c16182405a400380e6004403d4001806e000c74980190006017c00587bd002e003c7be8ba9083601cc2e385d10c16001400082250f92037c14f40038032002c00b805f000e000c00e80690606156c2a98597032e00c419b401d809a09ec6b98f2700f6001c026802f0476016c09f84308033013400c8fdd259e01a200cc04d002e002c037801f010a3a4c8e5804d003e0064037827b000204fc14f84ab0ec2008c0c181fb0ab6106c02140199ec2087401e8182802f002c00b8019001e01341678eb3016201cc030807c802f002c00b8019809a2ffc1f887bb0aa6493403482b3005a01e200bc029009a002c00785e50176030c02f80970002005c0c3801d00a6016404286091e95005e060841b00be00640108d888017002c1f080171ead002e00583e100f6009c01580c100ae009400b83e1009a025c01b800b00d2000401f860907d60fb4323809b008a012c1c38ed5017216b40278047096605ec373803b0cf6365a023c06510a612ec0238294809f0fb4022800100164ae411d8d97014201b433d8c82809322646808ad080730c6c099401980ce027401c83dd0aae154c00c847c807b017c01e40318c2a00be015802f0c1600ca017c0490d26008c01385c70002014c3eb83f11d6615649498809000a00bc7d88031023206f4720402f89f600bc05f84230281012602680490c1600cc02987d7259e087c005817d07e2127c06340339d2601a200fc03300a6103c044400b87c201349678087002e3d5c01580c102fa021c03f80ad00ea007c0c08029006e0144027805d001600fc6d78cdd1ab9002e03a800b1b5635b403582d6801701d40058c2500ae01b202ec17d010e01fc056807500a2013c00f8029006e013402b805d001603240958c2500ee01b60c2806c80ef01d401f81bd019603ec695405d810e014402b817d00fe02b403a804f0056007c03b8181005200dc026806500ba1ae401f81bd003a032c0c48083084615fc30b8643004e3afa041ccd30c221174838405d8c8e01745ed8c2500d606e4036cb3b1b262b3a035c3170ce5017611180a280a300ac0be808700fe02b403a8181006e013402d805100ae017421880cb037a191c76a8ddd085e381a02ec05700b601d400f80c900ba191c76a806b1b490176015803f037a032c02e405182fa01d4043801f030200dc02680511b423734035c18511f20c44482405d819204ac6f184331a550146041804f010e02dc2138b9900a2032c46480b317fa03d2028c083010e007c47c821f044606f44758051061207a448240519b5a068c6d5404f8446021c0d08427173200ac02e845d00a201ac21881a3009d01ae043805d084e2e64028802508ba007c03580870342373410f867d1b4101ae04184270196477404591f5010e068403f820102aa02dc0d181591aa2035406b806b1b1e06dc2c381e10e161ad40de814b1ada048424a406b8bfe3f12028c02b010e109c5cc81a100ba1174041814f1b9e354c8fa91dd019602dc045802502b201ac0288d9080d703546f584a5036e373c03f821f037a36b40a58d6f02f235e47e882d9107501760158610809f02646a7403f8aea005c015803f014a3aa4895802700723df201fc5910aea16c40de85910aea16c435c862303860cbc31583ed008a0074211804f03062e0402e803f0969017604f88830189013e1f6804500ca12cc27d803f804e01ea00bc02b0126015c00b8609007e01ac046805d0c7215cc238804f00ca164476d405d80d6005c02b803f009e11c40328bf700ba01143cb406b802e015c01f81450bd21e1a01fc06500ea023c0ba81471bf6) (ReplayFast.packedGroup 3 0x5200dc0028007001a003c4c385290ca602f44c7800104261f6481b91250d460dfc4ac85f1006e00a44c380050006077407f87c50ea20ffc37d85c7128e1f4c1178e7d1c9624c44b44001806e00a4003800f017a263c0028653000600340ee80ff0026032c0008c5f0f8a1bc437d8e250fa6449400883ee80030034009800f0016199c002800301fe00dc8fa80cb005200244998009000217fc6a391fd010200d41778e850305004e01b8029000e003c05e898f000a194c0068987000607740058b8f1a62199c3e283ff0de21bec4a38e250fa64494008ce4b12b201544b4400f801a001c01b8005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35579 : (runProg 6 (evenMask 217) (s35579,get4 s35579 0) p35579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h76 h78 h80 h82 h99 h103 h104 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4041,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z5397,Z989,Z989⟩,⟨Z1835,(R Z6418 u104 104),Z1835,Z1835⟩,⟨(R u103 Z2829 103),(R Z7820 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z182 76),Z4665,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u24 Z1204 24),Z5527,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2150,Z6668,Z2150,Z2150⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z354,Z4849,Z354,Z354⟩,⟨Z1410,Z5696,Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z6863 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3463⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5253,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1554 29),Z6038,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7390,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4347,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1030 82),Z5432,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6510,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z247,Z4778,Z247,Z247⟩,⟨(R u93 Z1287 93),Z5566,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,Z6714,Z2187,Z2187⟩,Z3209⟩,⟨⟨(R u1 Z408 1),Z4884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1441,Z5745,Z1441,Z1441⟩,⟨Z2382,Z6986,Z2382,Z2382⟩,Z3546⟩,⟨⟨(R u80 Z755 80),Z5283,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1604 u127 127),Z6096,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2628,(R Z7689 u104 104),Z2628,Z2628⟩,Z3771⟩⟩,⟨⟨⟨Z88,Z4451,Z88,Z88⟩,⟨(R u24 Z1099 24),Z5457,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1957,Z6554,Z1957,Z1957⟩,Z2992⟩,⟨⟨Z289,Z4801,Z289,Z289⟩,⟨Z1343,Z5603,Z1343,Z1343⟩,⟨(R u60 Z2245 60),Z6743,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3333⟩,⟨⟨Z495,Z5208,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5809,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7101,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3595⟩,⟨⟨(R u82 Z922 82),Z5325,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨(R u113 Z2719 113),Z7721,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4555,Z141,Z141⟩,⟨Z1164,Z5494,Z1164,Z1164⟩,⟨Z2041,(R (R Z6626 u64 64) u104 104),Z2041,Z2041⟩,Z3045⟩,⟨⟨(R Z324 u39 39),Z4824,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1380,Z5654,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6831 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3412⟩,⟨⟨(R u76 Z545 76),Z5229,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1502 29),(R Z6000 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,(R (R Z7157 u64 64) u108 108),Z2522,Z2522⟩,Z3661⟩,⟨⟨Z959,Z5357,Z959,Z959⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6256,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u120 Z2774 120),(R (R Z7753 u64 64) u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z997,Z5406,Z997,Z997⟩,⟨(R Z1839 u35 35),Z6428,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u120 Z2871 120),(R Z7825 u108 108),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z190,Z4687,Z190,Z190⟩,⟨(R u24 Z1212 24),Z5536,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2157,Z6680,Z2157,Z2157⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z360,Z4854,Z360,Z360⟩,⟨Z1414,Z5711,Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R (R Z6868 u64 64) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5261,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z6060,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),Z7582,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4373,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z5437,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1928,Z6520,Z1928,Z1928⟩,(R u60 Z2947 60)⟩,⟨⟨(R u14 Z261 14),Z4785,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1304 u81 81),Z5575,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2205,Z6725,Z2205,Z2205⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4896,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u76 Z1447 76),Z5759,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6994 u108 108),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3559⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5298,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u80 Z1638 80),Z6118,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u120 Z2661 120),(R Z7696 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4495,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z1127 82),Z5464,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨(R Z1971 u104 104),Z6562,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2996 u124 124)⟩,⟨⟨Z296,Z4806,Z296,Z296⟩,⟨Z1349,Z5611,Z1349,Z1349⟩,⟨Z2253,(R Z6747 u64 64),Z2253,Z2253⟩,Z3351⟩,⟨⟨Z505,Z5212,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5855,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2477 80),Z7122,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3615⟩,⟨⟨(R u82 Z927 82),Z5330,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1750,Z6182,Z1750,Z1750⟩,⟨Z2752,(R Z7731 u64 64),Z2752,Z2752⟩,Z3874⟩⟩,⟨⟨⟨Z164,Z4571,Z164,Z164⟩,⟨Z1190,Z5510,Z1190,Z1190⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6636 u108 108),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z332,Z4829,Z332,Z332⟩,⟨Z1385,Z5661,Z1385,Z1385⟩,⟨(R u109 Z2318 109),(R Z6840 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3422⟩,⟨⟨Z550,Z5236,Z550,Z550⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6008,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2527 49),(R Z7241 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩,⟨⟨Z968,Z5366,Z968,Z968⟩,⟨(R u99 Z1800 99),Z6270,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2778,(R Z7767 u64 64),Z2778,Z2778⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4235,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z5420,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1854 99),Z6440,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7835,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5544,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2171,Z6692,Z2171,Z2171⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u24 Z372 24),Z4862,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u60 Z1420 60),Z5719,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6883 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3505⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5268,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6074 u108 108),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7606 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4403,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u93 Z1076 93),Z5444,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z6538 u104 104),Z1937,Z1937⟩,(R u60 Z2962 60)⟩,⟨⟨(R u14 Z265 14),Z4789,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1323,Z5589,Z1323,Z1323⟩,⟨(R u99 Z2229 99),Z6731,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u14 Z465 14),Z5196,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u76 Z1456 76),Z5774,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7014 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3569⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5314,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6138 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2678 u124 124),(R Z7710 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1140 82),Z5471,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1975,(R (R Z6604 u104 104) u108 108),Z1975,Z1975⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z300,Z4813,Z300,Z300⟩,⟨Z1356,Z5619,Z1356,Z1356⟩,⟨(R Z2264 u12 12),Z6777,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3357⟩,⟨⟨Z525,Z5217,Z525,Z525⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z7145 u104 104) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5335,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1755,Z6214,Z1755,Z1755⟩,⟨(R u120 Z2763 120),(R Z7743 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4601,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1195 u88 88),Z5515,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R Z6648 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u103 Z341 103),Z4836,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1400,Z5670,Z1400,Z1400⟩,⟨(R u109 Z2322 109),Z6846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3451⟩,⟨⟨Z557,Z5241,Z557,Z557⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6018,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2550 113),(R Z7270 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3707⟩,⟨⟨Z979,Z5373,Z979,Z979⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6280,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2787,(R (R Z7801 u104 104) u108 108),Z2787,Z2787⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1018 82),Z5425,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1894 u39 39),Z6496,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2921 113),(R Z7848 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5552,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),Z6704,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3205⟩,⟨⟨(R u80 Z384 80),Z4870,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u60 Z1428 60),Z5733,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2360 109),(R Z6900 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3528⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5275,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1582 93),Z6082,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R Z7616 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4431,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z5449,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1947,Z6546,Z1947,Z1947⟩,Z2982⟩,⟨⟨Z277,Z4794,Z277,Z277⟩,⟨(R Z1333 u18 18),Z5598,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u99 Z2235 99),Z6738,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3321⟩,⟨⟨(R u14 Z478 14),Z5201,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1473 29),Z5797,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,(R (R Z7021 u64 64) u108 108),Z2435,Z2435⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u49 Z2694 49),(R Z7715 u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3825⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4533,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1154 24),Z5479,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),(R Z6614 u104 104),(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R u63 Z3011 63)⟩,⟨⟨Z314,Z4817,Z314,Z314⟩,⟨Z1368,Z5638,Z1368,Z1368⟩,⟨(R u45 Z2302 45),(R Z6811 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3375⟩,⟨⟨(R u76 Z541 76),Z5224,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),Z5988,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z7150 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩,⟨⟨Z941,Z5345,Z941,Z941⟩,⟨(R Z1760 u97 97),(R Z6230 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2770,(R Z7748 u108 108),Z2770,Z2770⟩,Z3882⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4649,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1199 u88 88),Z5522,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z345 103),Z4842,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1406,Z5678,Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R Z6859 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5248,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1531 93),(R Z6026 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),(R Z7371 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R Z984 u81 81),Z5380,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1831,Z6406,Z1831,Z1831⟩,⟨(R u120 Z2817 120),(R Z7806 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4043,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z994 24),Z5398,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1836,(R Z6422 u108 108),Z1836,Z1836⟩,⟨(R u103 Z2832 103),(R Z7821 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z184 76),Z4667,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u24 Z1206 24),Z5532,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2151,(R Z6672 u64 64),Z2151,Z2151⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u24 Z356 24),Z4850,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1411,Z5700,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R Z6864 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5256,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,(R Z7396 u64 64),Z2575,Z2575⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4349,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1031 82),Z5433,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6512,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u14 Z249 14),Z4779,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1292 93),Z5567,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),Z6720,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4887,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1442 76),Z5754,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2383 45),Z6990,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨(R u80 Z758 80),Z5292,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,(R Z6098 u64 64),Z1606,Z1606⟩,⟨(R u60 Z2648 60),(R Z7690 u108 108),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4469,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,Z5458,Z1105,Z1105⟩,⟨Z1967,Z6556,Z1967,Z1967⟩,(R Z2993 u124 124)⟩,⟨⟨Z292,Z4802,Z292,Z292⟩,⟨(R u82 Z1344 82),Z5606,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2247,Z6744,Z2247,Z2247⟩,Z3337⟩,⟨⟨(R u76 Z499 76),Z5209,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5838,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7106 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u82 Z923 82),Z5327,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1736,Z6158,Z1736,Z1736⟩,⟨(R u113 Z2720 113),(R Z7722 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3866⟩⟩,⟨⟨⟨Z160,Z4563,Z160,Z160⟩,⟨Z1174,Z5497,Z1174,Z1174⟩,⟨Z2043,(R Z6630 u108 108),Z2043,Z2043⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R Z325 u39 39),Z4826,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1382,Z5656,Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R Z6832 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3413⟩,⟨⟨(R u76 Z546 76),Z5230,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6002 u108 108),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2523 49),Z7161,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3668⟩,⟨⟨Z960,Z5358,Z960,Z960⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z6262 u104 104),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u120 Z2775 120),Z7754,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4219,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z998,Z5410,Z998,Z998⟩,⟨(R Z1840 u35 35),Z6430,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u120 Z2877 120),(R Z7830 u108 108),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z194,Z4701,Z194,Z194⟩,⟨(R u24 Z1213 24),Z5537,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2159,Z6682,Z2159,Z2159⟩,Z3158⟩,⟨⟨(R u24 Z363 24),Z4857,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1415,Z5712,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6873 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3500⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5262,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),Z6062,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z7586,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4377,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z5438,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1931,Z6528,Z1931,Z1931⟩,(R u60 Z2957 60)⟩,⟨⟨(R u14 Z262 14),Z4786,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,Z5579,Z1307,Z1307⟩,⟨(R Z2210 u35 35),Z6728,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u65 Z447 65),Z5193,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1450,Z5768,Z1450,Z1450⟩,⟨(R u45 Z2395 45),Z6995,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3560⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5301,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u80 Z1642 80),Z6128,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u120 Z2666 120),(R (R Z7705 u104 104) u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4513,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z1128 82),Z5466,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨(R Z1972 u104 104),Z6564,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z297 u78 78),Z4807,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u82 Z1350 82),Z5612,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u60 Z2254 60),(R Z6756 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3352⟩,⟨⟨(R Z510 u78 78),Z5213,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1490 93),Z5954,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7126,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3616⟩,⟨⟨(R u82 Z928 82),Z5331,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1751,Z6194,Z1751,Z1751⟩,⟨Z2754,(R Z7732 u64 64),Z2754,Z2754⟩,Z3875⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4583,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1191,Z5511,Z1191,Z1191⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6638 u108 108),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z333 103),Z4831,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1391,Z5663,Z1391,Z1391⟩,⟨(R u109 Z2319 109),(R Z6841 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3424⟩,⟨⟨Z551,Z5237,Z551,Z551⟩,⟨(R u29 Z1507 29),Z6010,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),Z7246,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3691⟩,⟨⟨Z969,Z5367,Z969,Z969⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6272,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2779,(R (R Z7797 u104 104) u108 108),Z2779,Z2779⟩,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4247,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z5421,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,Z6444,Z1860,Z1860⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7840,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4770,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5545,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2179,Z6694,Z2179,Z2179⟩,Z3195⟩,⟨⟨(R Z375 u16 16),Z4863,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u60 Z1422 60),Z5720,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2356 109),(R Z6893 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5270,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z6076 u108 108),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2605 113),(R Z7608 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4415,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5445,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z6540 u104 104),Z1940,Z1940⟩,Z2965⟩,⟨⟨(R u14 Z267 14),Z4790,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1328 u18 18),Z5591,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u99 Z2230 99),Z6732,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3317⟩,⟨⟨(R u14 Z466 14),Z5197,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1461 u124 124),Z5777,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7015 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3572⟩,⟨⟨(R u80 Z823 80),Z5315,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6140 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7712 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4527,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1145 u88 88),Z5474,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6606 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z302,Z4814,Z302,Z302⟩,⟨Z1360,Z5620,Z1360,Z1360⟩,⟨(R u45 Z2297 45),Z6807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3359⟩,⟨⟨Z531,Z5220,Z531,Z531⟩,⟨(R u93 Z1494 93),Z5978,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z7146 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5338,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1756,Z6216,Z1756,Z1756⟩,⟨(R u120 Z2764 120),(R Z7745 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3879⟩⟩,⟨⟨⟨Z173,Z4603,Z173,Z173⟩,⟨(R Z1196 u88 88),Z5516,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z342 103),Z4838,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,Z5673,Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R Z6847 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3452⟩,⟨⟨Z564,Z5242,Z564,Z564⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),Z7285,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩,⟨⟨Z980,Z5375,Z980,Z980⟩,⟨Z1818,Z6284,Z1818,Z1818⟩,⟨(R u63 Z2802 63),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4329,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1019 82),Z5426,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6502 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z232 65),Z4774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1278,Z5553,Z1278,Z1278⟩,⟨(R Z2184 u108 108),(R Z6706 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3206⟩,⟨⟨(R u80 Z390 80),Z4871,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u60 Z1431 60),Z5736,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2361 109),(R Z6963 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3531⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5278,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),Z6086,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7621,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4435,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1091 u81 81),Z5452,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1949,Z6548,Z1949,Z1949⟩,Z2989⟩,⟨⟨Z283,Z4797,Z283,Z283⟩,⟨(R u82 Z1335 82),Z5599,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R Z2238 u108 108),(R Z6740 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3323⟩,⟨⟨(R Z483 u12 12),Z5202,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),Z5800,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),Z7025,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3585⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5320,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,Z6150,Z1725,Z1725⟩,⟨(R u113 Z2708 113),(R Z7716 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4535,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z5488,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),(R Z6616 u104 104),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u63 Z3016 63)⟩,⟨⟨Z317,Z4819,Z317,Z317⟩,⟨Z1369,Z5641,Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z6812,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3382⟩,⟨⟨(R u76 Z542 76),Z5225,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),Z5990,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩,⟨⟨Z942,Z5347,Z942,Z942⟩,⟨(R Z1761 u97 97),Z6242,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u120 Z2771 120),(R Z7749 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4651,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1200,Z5523,Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z6658,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R u103 Z346 103),Z4843,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1407,Z5688,Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z6860 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5249,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1533 93),Z6030,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7375 u104 104),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3718⟩,⟨⟨(R Z985 u81 81),Z5384,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1832,Z6408,Z1832,Z1832⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z7810 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4203,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z995 24),Z5401,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1837,(R Z6424 u108 108),Z1837,Z1837⟩,⟨(R u120 Z2867 120),(R (R Z7822 u64 64) u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z185 76),Z4675,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u24 Z1207 24),Z5533,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2152,Z6674,Z2152,Z2152⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z357,Z4852,Z357,Z357⟩,⟨Z1412,Z5708,Z1412,Z1412⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6866 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5258,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6052,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),(R Z7580 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z5434,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),Z6514,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2942⟩,⟨⟨(R u14 Z255 14),Z4782,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1293 93),Z5570,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R Z6723 u104 104),Z2189,Z2189⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4889,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1444,Z5755,Z1444,Z1444⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6991 u64 64),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3550⟩,⟨⟨Z776,Z5293,Z776,Z776⟩,⟨(R u24 Z1611 24),Z6106,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2651 u56 56),Z7694,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),Z5459,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1968,Z6558,Z1968,Z1968⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z294 u78 78),Z4803,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u82 Z1347 82),Z5608,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u60 Z2248 60),Z6745,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3339⟩,⟨⟨(R u76 Z500 76),Z5210,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1487 93),Z5841,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7120 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u82 Z924 82),Z5328,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1737,Z6160,Z1737,Z1737⟩,⟨Z2731,Z7725,Z2731,Z2731⟩,Z3868⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4567,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1186,Z5501,Z1186,Z1186⟩,⟨Z2045,(R Z6632 u108 108),Z2045,Z2045⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z329,Z4827,Z329,Z329⟩,⟨Z1383,Z5657,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6833,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3417⟩,⟨⟨(R u76 Z547 76),Z5233,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1504 29),(R Z6004 u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),Z7165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3672⟩,⟨⟨Z962,Z5361,Z962,Z962⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z6264 u104 104),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u120 Z2776 120),Z7756,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4227,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,Z5418,Z999,Z999⟩,⟨(R u99 Z1847 99),Z6432,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7831 u64 64) u108 108),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4703,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1215 24),Z5540,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2162,Z6684,Z2162,Z2162⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u24 Z365 24),Z4859,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1417 60),Z5715,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2337 45),Z6876,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3501⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5263,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6070 u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2602 113),(R Z7587 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4395,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,Z5441,Z1065,Z1065⟩,⟨Z1934,(R Z6530 u64 64),Z1934,Z1934⟩,(R u60 Z2958 60)⟩,⟨⟨Z263,Z4787,Z263,Z263⟩,⟨Z1310,Z5587,Z1310,Z1310⟩,⟨Z2212,Z6729,Z2212,Z2212⟩,(R u120 Z3304 120)⟩,⟨⟨Z455,Z5194,Z455,Z455⟩,⟨(R u76 Z1451 76),Z5769,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7009 u104 104) u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3563⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5305,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1651 80),Z6130,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2667 120),(R Z7706 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4515,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u82 Z1138 82),Z5467,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1973 u104 104),(R Z6566 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2999⟩,⟨⟨(R Z298 u78 78),Z4808,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u82 Z1351 82),Z5615,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u60 Z2256 60),Z6762,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3353⟩,⟨⟨Z512,Z5215,Z512,Z512⟩,⟨(R u93 Z1491 93),Z5958,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z7127 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5333,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1752,Z6210,Z1752,Z1752⟩,⟨(R Z2757 u56 56),(R (R Z7741 u104 104) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4595,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1192,Z5512,Z1192,Z1192⟩,⟨Z2083,(R Z6640 u108 108),Z2083,Z2083⟩,(R u60 Z3055 60)⟩,⟨⟨(R u103 Z336 103),Z4832,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1394,Z5666,Z1394,Z1394⟩,⟨(R u109 Z2320 109),Z6842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3425⟩,⟨⟨Z554,Z5238,Z554,Z554⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6014,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2530 49),(R (R Z7265 u104 104) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3692⟩,⟨⟨Z970,Z5368,Z970,Z970⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6274,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2780,(R (R Z7798 u104 104) u108 108),Z2780,Z2780⟩,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4253,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z5422,Z1009,Z1009⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6446 u64 64),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z7844,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z5546,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨Z2180,Z6696,Z2180,Z2180⟩,Z3196⟩,⟨⟨Z380,Z4866,Z380,Z380⟩,⟨Z1424,Z5723,Z1424,Z1424⟩,⟨(R u109 Z2357 109),(R Z6894 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3521⟩,⟨⟨Z724,Z5271,Z724,Z724⟩,⟨(R u93 Z1580 93),Z6078,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R Z7612 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4425,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5447,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R Z6542 u108 108),Z1943,Z1943⟩,Z2978⟩,⟨⟨Z270,Z4792,Z270,Z270⟩,⟨(R Z1329 u18 18),Z5592,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u99 Z2232 99),Z6735,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3319⟩,⟨⟨(R u14 Z476 14),Z5198,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1468 29),Z5781,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),(R Z7017 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3574⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5316,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6144 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2688 49),(R Z7713 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4529,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5475,Z1148,Z1148⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z6608 u104 104),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z305,Z4815,Z305,Z305⟩,⟨Z1363,Z5632,Z1363,Z1363⟩,⟨(R u45 Z2298 45),Z6808,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3372⟩,⟨⟨(R Z536 u12 12),Z5222,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),Z5980,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z7148 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5341,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1758,Z6218,Z1758,Z1758⟩,⟨Z2768,(R Z7746 u104 104),Z2768,Z2768⟩,Z3880⟩⟩,⟨⟨⟨Z174,Z4613,Z174,Z174⟩,⟨(R Z1197 u88 88),Z5519,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3062 60)⟩,⟨⟨Z343,Z4839,Z343,Z343⟩,⟨Z1403,Z5674,Z1403,Z1403⟩,⟨(R u109 Z2324 109),(R (R Z6856 u104 104) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5245,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7291 u64 64),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3710⟩,⟨⟨Z982,Z5376,Z982,Z982⟩,⟨Z1829,Z6286,Z1829,Z1829⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7803 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4331,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1024,Z5429,Z1024,Z1024⟩,⟨(R u109 Z1905 109),(R Z6504 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),Z4775,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z5554,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),(R Z6710 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3207⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4874,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1434 u12 12),Z5738,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2363 109),(R Z6984 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3540⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5279,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z6088,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2616 113),(R Z7622 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4447,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5454,Z1095,Z1095⟩,⟨Z1950,Z6550,Z1950,Z1950⟩,Z2990⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨(R u82 Z1341 82),Z5601,(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2243,(R Z6741 u108 108),Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u76 Z488 76),Z5203,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5802,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2457 u16 16),Z7029,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩,⟨⟨(R u82 Z920 82),Z5321,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1733,Z6152,Z1733,Z1733⟩,⟨(R u113 Z2713 113),(R (R Z7717 u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4545,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1158 24),Z5489,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6620 u104 104),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z321,Z4820,Z321,Z321⟩,⟨Z1370,Z5645,Z1370,Z1370⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6817 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3385⟩,⟨⟨(R u76 Z543 76),Z5226,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),Z5992,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R Z7152 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3641⟩,⟨⟨Z957,Z5350,Z957,Z957⟩,⟨(R Z1762 u97 97),Z6244,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u120 Z2772 120),(R Z7751 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3885⟩⟩,⟨⟨⟨Z179,Z4653,Z179,Z179⟩,⟨(R u24 Z1202 24),Z5525,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2133 u97 97),Z6660,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z3072 60)⟩,⟨⟨Z347,Z4844,Z347,Z347⟩,⟨Z1408,Z5691,Z1408,Z1408⟩,⟨Z2329,(R Z6861 u104 104),Z2329,Z2329⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5251,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1535 93),Z6034,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2556 113),(R Z7381 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨(R Z986 u81 81),Z5385,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1833,Z6410,Z1833,Z1833⟩,⟨(R u120 Z2820 120),(R (R Z7816 u64 64) u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4211,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z996 24),Z5403,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,Z6426,Z1838,Z1838⟩,⟨(R u120 Z2868 120),(R Z7824 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z187 76),Z4685,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u24 Z1209 24),Z5535,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,Z6676,Z2156,Z2156⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z359 24),Z4853,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1413,Z5710,Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R Z6867 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5259,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6058,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),(R Z7581 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4369,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z5436,Z1042,Z1042⟩,⟨Z1924,Z6516,Z1924,Z1924⟩,Z2946⟩,⟨⟨(R u14 Z256 14),Z4784,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1299 93),Z5572,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z6724 u108 108),Z2199,Z2199⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4892,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1445 76),Z5756,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2386 45),(R Z6993 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3555⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5296,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6108,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u120 Z2660 120),Z7695,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1120 u18 18),Z5462,(R Z1120 u18 18),(R Z1120 u18 18)⟩,⟨Z1969,Z6560,Z1969,Z1969⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z295 u78 78),Z4804,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u82 Z1348 82),Z5610,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u60 Z2250 60),Z6746,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3341⟩,⟨⟨(R u76 Z501 76),Z5211,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1488 93),Z5845,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2471 80),(R Z7121 u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3614⟩,⟨⟨(R u82 Z926 82),Z5329,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1749,Z6162,Z1749,Z1749⟩,⟨Z2734,Z7730,Z2734,Z2734⟩,Z3873⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4569,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1187,Z5509,Z1187,Z1187⟩,⟨Z2048,(R Z6634 u108 108),Z2048,Z2048⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u103 Z330 103),Z4828,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1384,Z5658,Z1384,Z1384⟩,⟨(R u109 Z2317 109),(R Z6838 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3418⟩,⟨⟨(R u76 Z548 76),Z5235,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1505 29),Z6006,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z7172 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨Z967,Z5363,Z967,Z967⟩,⟨(R u99 Z1799 99),(R Z6268 u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2777,Z7761,Z2777,Z2777⟩,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),Z5419,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1848 99),Z6434,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7832 u64 64) u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4768,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1218 24),Z5542,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2170,Z6690,Z2170,Z2170⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u24 Z369 24),Z4861,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1418,Z5718,Z1418,Z1418⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6882 u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3503⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5266,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R Z6072 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R (R Z7605 u104 104) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4401,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5443,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,(R Z6532 u64 64),Z1936,Z1936⟩,(R u60 Z2959 60)⟩,⟨⟨(R u14 Z264 14),Z4788,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1317,Z5588,Z1317,Z1317⟩,⟨(R Z2215 u35 35),(R Z6730 u64 64),(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u120 Z3305 120)⟩,⟨⟨Z459,Z5195,Z459,Z459⟩,⟨(R u76 Z1453 76),Z5772,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2409 109),(R Z7010 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z5313,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1654 u88 88),Z6132,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2673 120),(R Z7709 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4517,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1139 82),Z5468,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1974 u104 104),(R (R Z6602 u104 104) u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R Z299 u78 78),Z4811,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u82 Z1353 82),Z5618,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u60 Z2259 60),(R Z6771 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3355⟩,⟨⟨Z524,Z5216,Z524,Z524⟩,⟨(R u93 Z1492 93),Z5962,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2497 49),(R Z7129 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3619⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5334,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1753,Z6212,Z1753,Z1753⟩,⟨(R u120 Z2762 120),(R Z7742 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3877⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4599,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1193,Z5514,Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z6644 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u60 Z3056 60)⟩,⟨⟨Z340,Z4833,Z340,Z340⟩,⟨Z1395,Z5667,Z1395,Z1395⟩,⟨(R u109 Z2321 109),Z6845,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3427⟩,⟨⟨Z555,Z5240,Z555,Z555⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),(R Z7266 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3696⟩,⟨⟨Z971,Z5371,Z971,Z971⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6276,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2785,(R (R Z7800 u104 104) u108 108),Z2785,Z2785⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4295,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1017 82),Z5424,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1871,Z6494,Z1871,Z1871⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7846,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4772,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5549,Z1254,Z1254⟩,⟨Z2182,(R Z6698 u64 64),Z2182,Z2182⟩,Z3198⟩,⟨⟨(R u80 Z381 80),Z4869,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u60 Z1426 60),Z5732,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2358 109),Z6899,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3525⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5272,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z6080,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7614 u108 108),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4429,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1083 93),Z5448,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R Z6544 u108 108),Z1946,Z1946⟩,Z2979⟩,⟨⟨Z276,Z4793,Z276,Z276⟩,⟨Z1330,Z5593,Z1330,Z1330⟩,⟨(R u99 Z2233 99),Z6737,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3320⟩,⟨⟨(R u14 Z477 14),Z5199,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1469 29),Z5796,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7020 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5317,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u49 Z2693 49),(R Z7714 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4531,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1152 24),Z5476,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z6610 u104 104),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z308,Z4816,Z308,Z308⟩,⟨Z1364,Z5633,Z1364,Z1364⟩,⟨(R u45 Z2299 45),(R Z6810 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3373⟩,⟨⟨(R u76 Z539 76),Z5223,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),Z5986,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z7149 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩,⟨⟨Z936,Z5342,Z936,Z936⟩,⟨(R Z1759 u97 97),Z6220,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2769,(R (R Z7747 u64 64) u104 104),Z2769,Z2769⟩,Z3881⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4615,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1198 u88 88),Z5521,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u103 Z344 103),Z4840,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1404,Z5675,Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R Z6857 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3455⟩,⟨⟨(R u76 Z594 76),Z5247,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1530 93),Z6024,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R (R Z7370 u104 104) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3715⟩,⟨⟨(R Z983 u81 81),Z5377,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1830,Z6288,Z1830,Z1830⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z7805 u104 104),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4343,Z35,Z35⟩,⟨(R u82 Z1029 82),Z5431,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u109 Z1906 109),(R Z6508 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z244,Z4777,Z244,Z244⟩,⟨(R u93 Z1286 93),Z5557,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z6713,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3208⟩,⟨⟨Z406,Z4883,Z406,Z406⟩,⟨Z1440,Z5741,Z1440,Z1440⟩,⟨(R Z2381 u78 78),(R Z6985 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3545⟩,⟨⟨(R Z750 u13 13),Z5280,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1593 93),Z6094,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z7625,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4449,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u24 Z1098 24),Z5455,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1956,Z6552,Z1956,Z1956⟩,Z2991⟩,⟨⟨Z286,Z4800,Z286,Z286⟩,⟨(R u82 Z1342 82),Z5602,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2244,Z6742,Z2244,Z2244⟩,Z3331⟩,⟨⟨(R u76 Z489 76),Z5206,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),Z5805,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7099 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R u82 Z921 82),Z5322,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1734,Z6154,Z1734,Z1734⟩,⟨(R u113 Z2714 113),Z7720,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4547,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1161,Z5492,Z1161,Z1161⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6624 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3041⟩,⟨⟨(R Z323 u39 39),Z4821,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1376,Z5653,Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3395⟩,⟨⟨(R u76 Z544 76),Z5228,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1501 29),(R Z5998 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7156 u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3652⟩,⟨⟨Z958,Z5356,Z958,Z958⟩,⟨(R Z1763 u97 97),Z6252,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u120 Z2773 120),(R Z7752 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4655,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1203 24),Z5526,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z353,Z4847,Z353,Z353⟩,⟨Z1409,Z5693,Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5252,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1553,Z6036,Z1553,Z1553⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7386,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3722⟩,⟨⟨(R Z988 u81 81),Z5388,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z6412,Z1834,Z1834⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7817 u64 64) u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35579 ok35579)
