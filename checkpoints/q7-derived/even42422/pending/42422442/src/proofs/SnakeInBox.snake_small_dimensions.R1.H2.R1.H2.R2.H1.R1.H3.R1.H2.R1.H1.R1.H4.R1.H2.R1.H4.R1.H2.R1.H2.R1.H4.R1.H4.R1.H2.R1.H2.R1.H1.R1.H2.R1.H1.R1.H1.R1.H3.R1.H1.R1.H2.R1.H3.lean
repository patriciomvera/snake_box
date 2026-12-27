import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 130857453863016) (lf 57349)) (node (lf 31338833174565) (lf 918821190502776862) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388921925) (lf 1269883) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 1153051256375050252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731907719) (lf 138549404860456) (lf 1071975465952673872) (lf 9731907719)) (node (lf 64324987412517) (lf 864785690750451752) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117540287063797563540) (lf 747687708499165220) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 7969741118750436147220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 9298077842039919706156) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 118755510911056) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 7305739397988488773654) (lf 3162371) (lf 3162371))) (node (node (lf 1286299) (lf 7895918118056491204636) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 963870381587415094) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 91268592222216) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 9003074047650059616292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 107212853018652) (lf 891813886658396216) (lf 1335443)) (node (lf 15772016811) (lf 783713201815928862) (lf 15772016811) (lf 15772016811)) (node (lf 990904631520952460) (lf 1130533257969762312) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 9002749776382260445198) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95117487743115) (lf 11544059948) (lf 9076897081329353392216) (lf 95117487743115)) (node (lf 101716973625493) (lf 963870381587218472) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1130537658029604902) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 9002839851673342902292) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 117110136348821) (lf 1080950781652107294) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 7896026214343152943150) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 1130538760896692312) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 1071939182068891670) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 7527046286976412385308) (lf 105014031999119) (lf 105014031999119)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 7305739390291907379208) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 8707691956389057855526) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 1080953531236483100) (lf 9076770962947600744504) (lf 13221568645)) (node (lf 846771849111306380) (lf 864777995108745246) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771788) (lf 1130534357749841932) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 131957436268718) (lf 7969822180245194080270) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 7526974222789667537028) (lf 918839888039215168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407757334) (lf 117653516173352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 16846225512) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338057388088) (lf 9003056024455457079316) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615985488007) (lf 11678122030) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 8855446057362144362542) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 140753864188020) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 9076897045045469675542) (lf 3162407) (lf 3162407))) (node (node (lf 303139) (lf 7527136358968959959068) (lf 303139) (lf 303139)) (node (lf 125908377182341) (lf 116561923440716) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 8781623031379431981064) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 130854232637496) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764917767) (lf 1008913529518686238) (lf 8707908145663846449220) (lf 4764917767)) (node (lf 131404458745999) (lf 1134993975838097438) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 738675560972320788) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 82473304375316) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 96217938911371) (lf 123156241842254) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076626847213796245654) (lf 16912449576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1130534360702631992) (lf 778323) (lf 778323)) (node (lf 141304224653501) (lf 9002749780780306956310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825393673) (lf 1179726) (lf 3825393673) (lf 3825393673)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 82472499068936) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408183) (lf 17181212708) (lf 3408183) (lf 3408183))) (node (node (lf 1026915284114751620) (lf 8265096193911231774748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143173) (lf 8855401042256591503444) (lf 15638143173) (lf 15638143173)) (node (lf 7584161833) (lf 130851279847436) (lf 7584161833) (lf 7584161833)) (node (lf 3252619) (lf 135253218738246) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 10939924520) (lf 130857722298476) (lf 1106053)) (node (lf 57728185999399) (lf 1080950779504033822) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 698140414741495816) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 82472901722126) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739467) (lf 810742501865848876) (lf 1071986461069115472) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 1135001672419213352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834291348) (lf 972867689868099620) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 9932767252) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 85771571281948) (lf 14161436819) (lf 14161436819)) (node (lf 532537) (lf 8265096202707324796972) (lf 532537) (lf 532537)) (node (lf 1810525) (lf 138004547862608) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 8781478923887937257494) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 116560447045686) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 8781397851398063046664) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 107763280150566) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 9076689898154307928120) (lf 872488965)) (node (lf 33538124849165) (lf 810734799580200990) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 140754333794312) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 747675608838094862) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835723) (lf 1008901984982138926) (lf 9076897090125446414440) (lf 112711552835723)) (node (lf 134702322458773) (lf 954868679756480552) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 140754334040102) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913385) (lf 1153029266679037972) (lf 7986913385) (lf 7986913385))) (node (node (lf 954862087519248530) (lf 100065222246440) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 1130534363923857512) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 8707836062781040951318) (lf 3490077) (lf 3490077))) (node (node (lf 999903581552459918) (lf 9297933718055750565916) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8707691939896383438856) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 1071947978161913894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 9076843020541638803512) (lf 11074183301)) (node (lf 1062952877763625100) (lf 8855301933377975222302) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513271053890756684) (lf 738675560569667598) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946281) (lf 7969885230639977381902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046286980976582788) (lf 1008911880586788928) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015777091751) (lf 1008922871206674472) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 16846274670) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 9076870022348193775636) (lf 2072827) (lf 2072827))) (node (node (lf 819742003734659206) (lf 12080775220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 138550143057966) (lf 4362575901) (lf 4362575901)) (node (lf 123160269340830) (lf 6789032397843495747592) (lf 123160269340830) (lf 123160269340830)) (node (lf 3440941) (lf 8560036937906308562980) (lf 3440941) (lf 3440941))) (node (node (lf 1400995) (lf 8265006121918684200988) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 123158993305676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040927463) (lf 8781713103371979554824) (lf 16040927463) (lf 16040927463)) (node (lf 3309923) (lf 108864805060676) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 972886377069412422) (lf 11208302727)) (node (lf 1071961176664260750) (lf 8855392005370522796062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400518164) (lf 1130531059751780372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663525096) (lf 8707538824106122330132) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 783705509597364358) (lf 1597518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953558581) (lf 8855247897879028072492) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 1130531062973005892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513899808129212) (lf 7969741119849947774998) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 466965) (lf 15033565280) (lf 466965) (lf 466965)) (node (lf 16980091053) (lf 8855446060660679245876) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 7969669054559328321544) (lf 1892581) (lf 1892581)) (node (lf 3473723) (lf 8707691955289546227748) (lf 3473723) (lf 3473723))) (node (node (lf 30239724216359) (lf 8855401011470265925660) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845958852) (lf 123159530176596) (lf 127557845958852) (lf 127557845958852)) (node (lf 131957033582820) (lf 1153022669072302092) (lf 131957033582820) (lf 131957033582820)) (node (lf 3449251) (lf 15838576720) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 112163273441356) (lf 134156391448686) (lf 1597573)) (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 16845438984) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 9076473702282449567758) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 107213927071788) (lf 1108019656671526992) (lf 11476787339)) (node (lf 101716973740197) (lf 819754091852234792) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254295) (lf 11140382747) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 130851816718356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704491029) (lf 86871082598430) (lf 5704491029) (lf 5704491029)) (node (lf 105565532897460) (lf 8855446056262632734764) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 138005084799056) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 891795194960723990) (lf 3178761) (lf 3178761))) (node (node (lf 846763051944411276) (lf 864776894657396764) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 131953610063926) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 9127460872) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 127554489745446) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 1071957873766563896) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 9297969747952281223198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 738675560435449868) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 118756785979406) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 963869287243235380) (lf 1153055660998295662) (lf 95118293082253)) (node (lf 9002839869819446395028) (lf 12885426216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815033) (lf 1098959680724140052) (lf 7986815033) (lf 7986815033))) (node (node (lf 3691241495) (lf 131951059927080) (lf 3691241495) (lf 3691241495)) (node (lf 1564843) (lf 963865983540903982) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1130537662727225452) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 1153040261929697302) (lf 3440927) (lf 3440927))) (node (node (lf 6509813789) (lf 7084360458003596869660) (lf 6509813789) (lf 6509813789)) (node (lf 97926681115943859833552900) (lf 9298167925027583557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1153022668803866632) (lf 15369543845) (lf 15369543845)) (node (lf 3391835) (lf 8707908129171172032550) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 774708756708950046) (lf 1153055657374416952) (lf 1105927)) (node (lf 11142328850567594852390) (lf 8265060166213724373022) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171752) (lf 8707836058382994440206) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9961593097067773902854) (lf 13087801408) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135802102669479) (lf 1008923970718318632) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 16846340214) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347548) (lf 1153056754470141972) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 963870386419851398) (lf 1008911879311720512) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 7896071253637961613364) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 81372987424776) (lf 6510288977) (lf 6510288977)) (node (lf 3408175) (lf 108862657576996) (lf 3408175) (lf 3408175))) (node (node (lf 29140078338053) (lf 7822338307344378200092) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503777927) (lf 14227767374) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 1153052355618258952) (lf 16577847527) (lf 16577847527)) (node (lf 3309929) (lf 130855037943876) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 100059182333987) (lf 8781623065464292442182) (lf 13355835527)) (node (lf 12282405043) (lf 9298122870339612098590) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 738675561106538518) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 1153003977911222292) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 14228414548) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543159) (lf 100067101294636) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 140754334285892) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 10066984982) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 466953) (lf 711654505716105244) (lf 466953) (lf 466953)) (node (lf 4362592287) (lf 131953475846196) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 9076473698983914684424) (lf 1876131) (lf 1876131)) (node (lf 3506497) (lf 8560181053094384680996) (lf 3506497) (lf 3506497))) (node (node (lf 100617059360903) (lf 9298167905236374257692) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557845958792) (lf 8855446079352376918102) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906726059) (lf 1153029266142167052) (lf 15906726059) (lf 15906726059)) (node (lf 3219847) (lf 2097232) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 1335440) (lf 17181884534) (lf 1597575)) (node (lf 11745468587) (lf 8264916051025648255006) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 137997836746760) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091565) (lf 7305649321597894688782) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 1008900885470511148) (lf 9076843038133824847960) (lf 1155085)) (node (lf 134702322573461) (lf 1135006070465789992) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1044926383417786406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 828743700665794580) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525670547) (lf 918821195066474526) (lf 117108525670547) (lf 117108525670547)) (node (lf 499763) (lf 138550008840236) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1044953871208480856) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 8781541974282720559126) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 1008892084880736284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441906360) (lf 1008911876090347584) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564549) (lf 130851011411976) (lf 7852564549) (lf 7852564549)) (node (lf 3178833) (lf 135251071254566) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 954870333855924252) (lf 8560262128882793775160) (lf 4630814725)) (node (lf 103915460010125) (lf 819741998834958366) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1130504670935449612) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 134149948997646) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 12080930868) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 1008918473160097832) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 2056272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852466233) (lf 8781623037976501747732) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832447049751) (lf 1080958478233501740) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 116559910174766) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1130538762373087342) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 9003074039953478221846) (lf 3195173) (lf 3195173))) (node (node (lf 532509) (lf 98966515908636) (lf 532509) (lf 532509)) (node (lf 15369674949) (lf 138551351017536) (lf 15369674949) (lf 15369674949)) (node (lf 7986815079) (lf 972852292208951304) (lf 7986815079) (lf 7986815079)) (node (lf 3375457) (lf 12348686392) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 107212987547678) (lf 1107993268392165444) (lf 4764803079)) (node (lf 131403384971407) (lf 954849988058923038) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 137998239399950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 8781695092272004923406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96216999387275) (lf 1080976073842098252) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 1135030259721961512) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 101165472284728) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852565098911132447113276) (lf 7969732112650693017622) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5972877333) (lf 1080976070419546188) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 8855355988668131672116) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 8707529810309797806088) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 129753378816036) (lf 3391797) (lf 3391797))) (node (node (lf 99517413499013) (lf 963856087936253980) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277897) (lf 15033172046) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 9395896332) (lf 16577781927) (lf 16577781927)) (node (lf 3441009) (lf 118760544075846) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7305658333200028598407) (lf 116561319460904) (lf 1153055658313941062) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 123155906297886) (lf 16308953267) (lf 16308953267)) (node (lf 119311307415701) (lf 1130531059885998102) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566549) (lf 9002749779680795328532) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731948684) (lf 1135030264486920288) (lf 9731948684) (lf 9731948684)) (node (lf 466999) (lf 105564659515436) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 1130534361642156102) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 130851950936086) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 10330573028832359645192) (lf 6715326497336932417564) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 12953575607) (lf 105565330604086) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 8560027915313891016712) (lf 1892515) (lf 1892515)) (node (lf 3195205) (lf 1153040262869221412) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981531652258) (lf 138548935098396) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772262603) (lf 9298240000213807661152) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 8707836057283482812428) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441021) (lf 134154915053656) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90117) (lf 107212853870620) (lf 134155988795496) (lf 90117)) (node (lf 22542605918217) (lf 86866653413406) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 138005084799003) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 1153055654421626892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731907717) (lf 138551552344104) (lf 1108004263508508752) (lf 9731907717)) (node (lf 31339638464533) (lf 918828887084204072) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 11007123492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 101165002326036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161191059) (lf 711654512695427100) (lf 14161191059) (lf 14161191059)) (node (lf 466997) (lf 112161729380396) (lf 466997) (lf 466997)) (node (lf 2056395) (lf 138003205521488) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 828744800177422358) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 8264852999531353325596) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 1008906378532208694) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 9003083054849314373668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 774708756574732316) (lf 7969885253729721565240) (lf 1597587)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062962225558880396) (lf 1130534357481406472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 9076536752677232869390) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112709673787531) (lf 13087637548) (lf 1153055659521900632) (lf 112709673787531)) (node (lf 134702591025317) (lf 1008906378532012072) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1107976778201088038) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 9076626827968315326484) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283269) (lf 1134993977180651550) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 8264961095818015064110) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 140751985139800) (lf 16980386013) (lf 16980386013)) (node (lf 3408153) (lf 1107967979624726550) (lf 3408153) (lf 3408153))) (node (node (lf 855771350710796430) (lf 7895981168451274506268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 8855392024062220468288) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 828737103596027912) (lf 15638241477) (lf 15638241477)) (node (lf 3539285) (lf 1153022670817132582) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 1080971123422527516) (lf 1153040264211398712) (lf 10000375941)) (node (lf 1062952877763674276) (lf 7822284265248361283614) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791076940) (lf 1130537656284774412) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 131957436235950) (lf 8781478919489890746382) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7527046280383705464964) (lf 107215269249088) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 123151745400872) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 15838961772) (lf 6510288983) (lf 6510288983)) (node (lf 1693417238545760312) (lf 1153049057888632852) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118208171532423) (lf 864790094165835828) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 9298167915131978907694) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 140754334679156) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 1153056754604359702) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 864776895597117468) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 117661435084876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 9076770936559321677832) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 134152767569976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 1153049061109858372) (lf 4765048839)) (node (lf 855780147877691534) (lf 10603839518) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726248130400632900) (lf 10403086356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 6789077440436839301140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 96217938911367) (lf 131948912164899) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651826838) (lf 95669054717996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 140754334187576) (lf 778315) (lf 778315)) (node (lf 139104127525053) (lf 1153011674626949142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972877321) (lf 1135023663994601556) (lf 5972877321) (lf 5972877321)) (node (lf 12685058205) (lf 9298113875234985246772) (lf 12685058205) (lf 12685058205)) (node (lf 140752589652184) (lf 6789077433839769534472) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506487) (lf 7305739405685070168100) (lf 3506487) (lf 3506487))) (node (node (lf 1026919682161262724) (lf 8855392004271011168284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564237449) (lf 117661971955796) (lf 14564237449) (lf 14564237449)) (node (lf 13282160193960349040680) (lf 134149814779916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375481) (lf 17181491270) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 107213927612460) (lf 134156257230956) (lf 1138821)) (node (lf 57727112241161) (lf 1134993975837786142) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 738675560167014408) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 7305586271203111387150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 864785697394393132) (lf 140753326932048) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 11543085096) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 118757188632596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 954848892573876252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 116559775957036) (lf 466985) (lf 466985)) (node (lf 6510321749) (lf 130852286480464) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 9076626829067826954262) (lf 3482023) (lf 3482023))) (node (node (lf 1946329101) (lf 783712100156768284) (lf 1946329101) (lf 1946329101)) (node (lf 141300197744825) (lf 8265105215404137693238) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 101164197019656) (lf 7315726437) (lf 7315726437)) (node (lf 3391821) (lf 108862791794726) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 878300893853155356) (lf 1153030368606601272) (lf 1409359877)) (node (lf 59926403915789) (lf 7822230222052832739358) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806795) (lf 698136016963354636) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368015970476) (lf 8781397854696597929998) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86321394720901) (lf 1135014320159031342) (lf 1153055660595642472) (lf 86321394720901)) (node (lf 6936804533563976614036) (lf 963875879145439272) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 12349300792) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913369) (lf 9002902902068126203924) (lf 7986913369) (lf 7986913369))) (node (node (lf 954862087049461892) (lf 9664315432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 918829986730311726) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 1130537662458789992) (lf 14832803997) (lf 14832803997)) (node (lf 3522845) (lf 8781623039076013375510) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140077751713934) (lf 94568469331996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565911115702338) (lf 8855401031261475225664) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676901) (lf 8781478916191355863048) (lf 15906676901) (lf 15906676901)) (node (lf 3490135) (lf 9002983976757023670310) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 1153049060304551992) (lf 13221666949)) (node (lf 1433647) (lf 9298023791147809767454) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1130493675953225742) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 9076689875064563744782) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 1080980466318344232) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 16375832692) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 1153052356423565332) (lf 2056435) (lf 2056435))) (node (node (lf 963857191810515078) (lf 864791193677463606) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 7084369478396991160372) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 78074452492296) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8707610890496253411364) (lf 3457325) (lf 3457325))) (node (node (lf 1466531) (lf 8855301932278463594524) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 131955086458956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 9003074032256896827400) (lf 16577798375) (lf 16577798375)) (node (lf 3178857) (lf 13153992772) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355786375) (lf 94568939094056) (lf 1107994367903793222) (lf 13355786375)) (node (lf 1071961176664227982) (lf 9298113863140357341214) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530437) (lf 1130533258775068692) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 8781325800401094754324) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206245908618) (lf 1008922877850550356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655861) (lf 9297969755648862617644) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 1130537660042870852) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 8781397859094644441110) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 729109) (lf 1135039057157390448) (lf 729109) (lf 729109)) (node (lf 16980091037) (lf 9298167918430513791028) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 8707538817509052563464) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 9002839860469435924516) (lf 3350935) (lf 3350935))) (node (node (lf 88859811084653856798556166) (lf 9298122869240100470812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760544960648) (lf 9298239993616737894484) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449976939) (lf 7969876222341210996748) (lf 7449976939) (lf 7449976939)) (node (lf 3506553) (lf 15972810832) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138823) (lf 13087408206) (lf 135255903092846) (lf 1138823)) (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713566560397) (lf 1130504670667014152) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 90169483231246) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13624270987) (lf 954857689941966892) (lf 140753863868496) (lf 13624270987)) (node (lf 101716973740181) (lf 864790088797028392) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003799) (lf 11141341222) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 134150351650836) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704687637) (lf 774706006990356510) (lf 5704687637) (lf 5704687637)) (node (lf 12416630964) (lf 9298167914032467279916) (lf 12416630964) (lf 12416630964)) (node (lf 6241820749) (lf 135250333057104) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 7969885235038023893014) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 918820090991149084) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 138550679928886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 118756383326216) (lf 7852630117) (lf 7852630117)) (node (lf 3457359) (lf 129753513033766) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 918841536836894748) (lf 1098979471933440056) (lf 4630618117)) (node (lf 95119232770189) (lf 98966650126366) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197523471) (lf 1130494775330652172) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 127552879132686) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112710479126669) (lf 1008905283517022260) (lf 1153056760509939822) (lf 112710479126669)) (node (lf 9002857884217955877012) (lf 112155421147176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 13288824902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986683961) (lf 140747421122580) (lf 7986683961) (lf 7986683961))) (node (node (lf 5838725143) (lf 138548129792040) (lf 5838725143) (lf 5838725143)) (node (lf 1564827) (lf 1008901980485697582) (lf 1564827) (lf 1564827)) (node (lf 9298167940976408625308) (lf 1099009161364930670) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3473695) (lf 8781695096670051434518) (lf 3473695) (lf 3473695))) (node (node (lf 532511) (lf 7822230220953321111580) (lf 532511) (lf 532511)) (node (lf 14295867589) (lf 123158187999296) (lf 14295867589) (lf 14295867589)) (node (lf 9003074085041038983332) (lf 8781532959386884407304) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440987) (lf 1153056755678101542) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1006706695) (lf 864780749256523806) (lf 1153056756886061112) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 8855355976573503766558) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792662171728) (lf 8781623034677966864398) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9961593105863866925062) (lf 112163272900684) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802102669463) (lf 1080981565829988392) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384981) (lf 2097307) (lf 14564384981) (lf 14564384981)) (node (lf 14020088513050675347516) (lf 90170020102166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026205551422750854) (lf 12886081600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 8265006135112823734324) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 6789068426640514777096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457327) (lf 11006509092) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 8855355975473992138780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1080981565829988430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1153002877862707212) (lf 16040911047) (lf 16040911047)) (node (lf 3342697) (lf 135253084520516) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208417415) (lf 112161125400616) (lf 9076770970644182138950) (lf 11208417415)) (node (lf 12148170899) (lf 117658348077086) (lf 12148170899) (lf 12148170899)) (node (lf 134705007239381) (lf 10403102742) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 90169885884436) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 14228676692) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 138001997496390) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 118757322850326) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 729097) (lf 6346391615862070296604) (lf 729097) (lf 729097)) (node (lf 4228309039) (lf 138550545711156) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351)) (node (lf 3522881) (lf 8781541981979301953572) (lf 3522881) (lf 3522881))) (node (node (lf 127005875364007) (lf 123155772080156) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557845942408) (lf 123159664394326) (lf 127557845942408) (lf 127557845942408)) (node (lf 16040943819) (lf 972854491232206860) (lf 16040943819) (lf 16040943819)) (node (lf 3375485) (lf 127557845188696) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204363) (lf 1597584) (lf 7969876246530466807864) (lf 1204363)) (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 1130522262853320712) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 7969732108252646506510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217805837) (lf 1008913530458210348) (lf 8781713147352444665944) (lf 42334217805837)) (node (lf 103916265447589) (lf 12080021544) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 1130533259983028262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805189939383) (lf 7969822183543728963604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283283) (lf 86871082909726) (lf 117110136283283) (lf 117110136283283)) (node (lf 499739) (lf 8264952088618760306734) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 1130531064315183192) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 9076689879462610255894) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 1080949679992406044) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1080969471202017344) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 134149546344456) (lf 7852564517) (lf 7852564517)) (node (lf 3211601) (lf 17181229094) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 963877533110681628) (lf 8707836081472738623544) (lf 9463472261)) (node (lf 130304812884133) (lf 8855256897381701435422) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434573) (lf 85221547048972) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268774) (lf 17181032462) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112711552835717) (lf 13087703092) (lf 112711552835717) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 1080976068271767592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753)) (node (lf 7047159865) (lf 9002983966861419020308) (lf 7047159865) (lf 7047159865))) (node (node (lf 100615985488019) (lf 1135001673762045996) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 8855401021365870575662) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 140753461534830) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 1153051257046138902) (lf 3227941) (lf 3227941))) (node (node (lf 794653) (lf 7084369465202851627036) (lf 794653) (lf 794653)) (node (lf 14295801989) (lf 1080976068271784012) (lf 14295801989) (lf 14295801989)) (node (lf 7047274567) (lf 1062924286098538504) (lf 7047274567) (lf 7047274567)) (node (lf 3408225) (lf 118759604551736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543626759) (lf 954870333990141982) (lf 140750642348100) (lf 1543626759)) (node (lf 105015105872015) (lf 963857187447881758) (lf 105015105872015) (lf 105015105872015)) (node (lf 1744981) (lf 1071941932995690510) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 9003074035555431710734) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365063) (lf 1135019269370642508) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010591510958326464662) (lf 15033172008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 138001057972280) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 8560027923010472411158) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188425) (lf 1135019265948090444) (lf 188425) (lf 188425)) (node (lf 12953559213) (lf 9298077846437966217268) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 8781316786604770230280) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424565) (lf 130852890460196) (lf 3424565) (lf 3424565))) (node (node (lf 125906229502117) (lf 1080949679992717340) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638143175) (lf 1135039055815114830) (lf 15638143175) (lf 15638143175)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959)) (node (lf 3457393) (lf 127556637229126) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 117658683621416) (lf 1153056757825585222) (lf 1122313)) (node (lf 16308920467) (lf 9298239963929923944478) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771093) (lf 1130537656955863062) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566517) (lf 1153011674492731412) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731948680) (lf 15033983072) (lf 9731948680) (lf 9731948680)) (node (lf 4362543157) (lf 7822338316140471222316) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 134150485868566) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269787) (lf 7084261378811794538524) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 7896125297933001785398) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3227973) (lf 8707908128071660404772) (lf 3227973) (lf 3227973))) (node (node (lf 1035923583015338118) (lf 774706000279437342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 135254426697816) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 90119) (lf 89620802043934) (lf 135255500439656) (lf 90119)) (node (lf 57727112241189) (lf 963857187447570462) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 1130480481410842632) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 6051198666989325418510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174032212100) (lf 1335336) (lf 1062977062656868432) (lf 79174032212100)) (node (lf 64325255864357) (lf 1008900880973791272) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 16845668388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 107762072190996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 810733704497758236) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 1080958476085739564) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 138004279394384) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 7969822184643240591382) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 8855148809891132719132) (lf 1269907) (lf 1269907)) (node (lf 864796144030826654) (lf 12214452278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1597603) (lf 8560036922513145774088) (lf 1597603) (lf 1597603)) (node (lf 3227975) (lf 1153055656032239652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 878296495806578716) (lf 8707755016679445807160) (lf 7158066364012550996100)) (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 1130537656016338952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 1153011674090078222) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049483) (lf 864786796906020910) (lf 9003083092232709718120) (lf 95118293049483)) (node (lf 134702591025301) (lf 12214255656) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1130538757541249062) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 1153022669609173012) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810733704834072708) (lf 10604380190) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 100067235512366) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 140754334449752) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 140747555340310) (lf 3424537) (lf 3424537))) (node (node (lf 999886538786652302) (lf 8264916049926136627228) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445)) (node (lf 3359063) (lf 1153029267886997542) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 1134996726765027356) (lf 8781695115361749106744) (lf 11074117765)) (node (lf 1062944631225090188) (lf 7896071241543333707806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513271052884099148) (lf 1130538755796418572) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 131407344877742) (lf 9076626824669780443150) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980976582794) (lf 954868685058244672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957911) (lf 131948912164904) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 16846258284) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 1153051256911921172) (lf 2056315) (lf 2056315))) (node (node (lf 118209782210711) (lf 954862086713409588) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 140753998405750) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 91270471270436) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 7822284264148849655836) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 8855446073854818779212) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1153040260990173192) (lf 7986798631) (lf 7986798631)) (node (lf 3539297) (lf 135252279214136) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9597689991) (lf 1134996726899245086) (lf 8781713136357328388164) (lf 9597689991)) (node (lf 1071961176664260774) (lf 7896161313535881281566) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 16845537300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541484) (lf 675621313334919188) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6420178585566483398790) (lf 131954482479182) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653868811560468630) (lf 7527082324569524437036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1130512371275055172) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 91269531746326) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5973155863) (lf 14228258900) (lf 5973155863) (lf 5973155863)) (node (lf 16980091061) (lf 116560312827956) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 7305586267904576503816) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 7969822192339821985828) (lf 3522871) (lf 3522871))) (node (node (lf 8412526040113556504708) (lf 9298113862040845713436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15637979273) (lf 8855446078252865290324) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 135249326424076) (lf 16175145191) (lf 16175145191)) (node (lf 3408249) (lf 14496235600) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 98966986424372) (lf 135255768875116) (lf 1204357)) (node (lf 31338833158153) (lf 10603528222) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 747682759421771784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 7969669057857863204878) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 918828892922937388) (lf 1108016358136594512) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 95662746484776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1098968479434702884) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 127553281785876) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1220629) (lf 1008892088102420508) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 8855401020266358947884) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 138004682096720) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1153022669743390742) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663780156267462668) (lf 810733698323644444) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 117659958689846) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852597349) (lf 107761266884616) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 11140726822) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 972878680488017976) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 8264952079822667284510) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028331806791) (lf 1130484879725854732) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 101164599672846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743109) (lf 11678277678) (lf 1153052362329145452) (lf 95117487743109)) (node (lf 9002857885867424759972) (lf 1008911876090232872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913337) (lf 1153030366190682132) (lf 7986913337) (lf 7986913337))) (node (node (lf 954862087519248516) (lf 116557896908840) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056381) (lf 8265060175009817395246) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 140754334580840) (lf 16980353229) (lf 16980353229)) (node (lf 3359007) (lf 9002983967960930648086) (lf 3359007) (lf 3359007))) (node (node (lf 253981) (lf 8264925057125391384604) (lf 253981) (lf 253981)) (node (lf 11953940561512599404548) (lf 117660629778496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 9002839845076273135624) (lf 16443547845) (lf 16443547845)) (node (lf 3539287) (lf 9076770953051996094502) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221798021) (lf 89620801191966) (lf 9076870042139403075640) (lf 13221798021)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 747682759824424974) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913489) (lf 972855590743834638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 43433863667727) (lf 1135012670153392192) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505339063) (lf 1135023662652096552) (lf 135802505339063) (lf 135802505339063)) (node (lf 729173) (lf 16846323828) (lf 729173) (lf 729173)) (node (lf 2056427) (lf 9076897043945958047764) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419851410) (lf 12214992950) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 8264961099116549947444) (lf 4094074925) (lf 4094074925)) (node (lf 6510321753) (lf 9076437670186895654920) (lf 6510321753) (lf 6510321753)) (node (lf 3506477) (lf 101166076067876) (lf 3506477) (lf 3506477))) (node (node (lf 1351717) (lf 9298023790048298139676) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 138552156323916) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 1153051256106614792) (lf 15638257863) (lf 15638257863)) (node (lf 3211625) (lf 127556503011396) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10134610055) (lf 107213926793256) (lf 8560262136579375169606) (lf 10134610055)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 1130537656821645332) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 9002686729286012026900) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 1135023665269669972) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 98967589650476) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1130538759554515012) (lf 1810643) (lf 1810643)) (node (lf 141304224686305) (lf 101165136543766) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 3825377289) (lf 16107307120) (lf 3825377289) (lf 3825377289)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 8781325793804024987656) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 9076626836764408348708) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120682653817520134) (lf 117658213859356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127556637982856) (lf 131955623329876) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040960235) (lf 8560172032700990390284) (lf 16040960235) (lf 16040960235)) (node (lf 3539321) (lf 16375513168) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 138549405024380) (lf 17181818990) (lf 1204359)) (node (lf 1400875) (lf 774706002561171486) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1130512367248523272) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 6789140487533087719438) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 954870334929666092) (lf 8707908156658962727000) (lf 13624500363)) (node (lf 134702591025331) (lf 954862082686615592) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426780905495) (lf 16845684774) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 135249863294996) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 819742003264143390) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417590) (lf 123156845821996) (lf 12886417590) (lf 12886417590)) (node (lf 8389369941) (lf 138005219033168) (lf 8389369941) (lf 8389369941)) (node (lf 3227913) (lf 8560181045397803286550) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873428) (lf 954848888546983964) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922748) (lf 9298077853035035983936) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 127552476479496) (lf 7315693637) (lf 7315693637)) (node (lf 3490127) (lf 130853024677926) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 107212853329948) (lf 1107986671322398776) (lf 2483200005)) (node (lf 130303739125925) (lf 7084369466302363254814) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 10403020812) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 129751902421006) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 112711552868493) (lf 1080962877555081268) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424645268) (lf 954875276826345512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597337) (lf 8560262109091584475156) (lf 7852597337) (lf 7852597337))) (node (node (lf 5838921751) (lf 1179688) (lf 5838921751) (lf 5838921751)) (node (lf 2056383) (lf 11677581358) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130537662861443182) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 9076843001849941131286) (lf 3490079) (lf 3490079))) (node (node (lf 794655) (lf 8264952078723155656732) (lf 794655) (lf 794655)) (node (lf 15369609413) (lf 9298239982621621616704) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 107764488110136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543577607) (lf 878307491057238046) (lf 972885277557784644) (lf 1543577607)) (node (lf 96218744414351) (lf 9298077834343338311710) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 1130512367651176462) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662138960) (lf 9002983963562884136974) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9961593105864873598982) (lf 954875284275494988) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 100617327796375) (lf 14362001448) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 2097403) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675216444) (lf 6789140491931134230550) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 188437) (lf 112159850348620) (lf 188437) (lf 188437)) (node (lf 8389107757) (lf 9298023803242437673012) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 666607517010395144) (lf 141302345490649) (lf 141302345490649)) (node (lf 3506479) (lf 118758262374436) (lf 3506479) (lf 3506479))) (node (node (lf 88255274414891845003001860) (lf 9298077833243826683932) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564253893) (lf 14362001486) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 90169349013516) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 17181474884) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355901063) (lf 112163272884264) (lf 9076843028238220197958) (lf 13355901063)) (node (lf 16308936883) (lf 8855446048566051340318) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 85222218137622) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724123619464) (lf 14362894422) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655849) (lf 7896071249239915102252) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 1130533262130511942) (lf 1827027) (lf 1827027)) (node (lf 141304157569248) (lf 127553416003606) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 729145) (lf 6420178592157042720796) (lf 729145) (lf 729145)) (node (lf 4228309023) (lf 7896071254737473241142) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 90169080578056) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 9002902910864219226148) (lf 3547567) (lf 3547567))) (node (node (lf 127005338427527) (lf 9298239962830412316700) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 131955757547606) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1044912086343876620) (lf 16040943787) (lf 16040943787)) (node (lf 3391869) (lf 129756868477016) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335435) (lf 878288799225069596) (lf 9002893914660080746552) (lf 1335435)) (node (lf 15772000427) (lf 9297933719155262193694) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 1044920334828765192) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 8560027918612425900046) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 1080971124496269356) (lf 9003074076237361938520) (lf 9887797121270128132100)) (node (lf 103916265447573) (lf 864791188308672552) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 1071947981182058534) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 8560117993903508357140) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516339626117) (lf 954849992085504030) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 98967723868206) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1130533263338471512) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 972859988790345750) (lf 3244301) (lf 3244301))) (node (node (lf 2080563215) (lf 1134992876326158364) (lf 2080563215) (lf 2080563215)) (node (lf 565315) (lf 12885540928) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 135249057988616) (lf 6778560549) (lf 6778560549)) (node (lf 3244369) (lf 7969822193439333613606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 1008895937198424092) (lf 8781623057767711047736) (lf 10000343173)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1130531059214909452) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 7305739393590442262542) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 1135019264605519912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693418338862825528) (lf 1153040261795479572) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 118208171532435) (lf 11543904300) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 9298122879135705120814) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 140754334629998) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 9076870023447705403414) (lf 3309861) (lf 3309861))) (node (node (lf 6510092317) (lf 8264961085922410414108) (lf 6510092317) (lf 6510092317)) (node (lf 15369543813) (lf 13690847308) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 1071931485487497224) (lf 7047274535) (lf 7047274535)) (node (lf 3440993) (lf 127555697705016) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764852231) (lf 963877533244899358) (lf 8707836088069808390212) (lf 4764852231)) (node (lf 131404458746023) (lf 1008893184392675358) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 1130534357884059662) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 1153052356020912142) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387271) (lf 13691543628) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925158) (lf 1135039055815114792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1130533261190987832) (lf 761931) (lf 761931)) (node (lf 141304224719069) (lf 8707601875600417259542) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 466967) (lf 13691387980) (lf 466967) (lf 466967)) (node (lf 12953559197) (lf 112162266251316) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 9002677715489687502856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522869) (lf 134151425392676) (lf 3522869) (lf 3522869))) (node (node (lf 810742502000967812) (lf 10469621788) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564253833) (lf 16107044942) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 129755660517446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2751537159) (lf 123156241842216) (lf 1044953867785797712) (lf 2751537159)) (node (lf 8929043885775664726162) (lf 131951999451166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1107967979960582166) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 91269397528596) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731932296) (lf 1135039058432458864) (lf 9731932296) (lf 9731932296)) (node (lf 4362543157) (lf 7896125292435443646508) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 135249997512726) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 237595) (lf 7526983236581629083676) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 8265060179407863906358) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 8781388844198808289288) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 9076843009546522525732) (lf 3293509) (lf 3293509))) (node (node (lf 1035927981061849222) (lf 783713199668396062) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053954476615417994) (lf 138553498501216) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 1153049057351761932) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506557) (lf 17181638744) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212988088350) (lf 17181769832) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1008893184392364062) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 698139315229851656) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 6051207674188580175886) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1138699) (lf 1597480) (lf 1071984262045827152) (lf 1138699)) (node (lf 64324987297813) (lf 1080958476085461032) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 882795697320525860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 108861583835156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 864776900026302492) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 11543363628) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 129749620490267) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 8707691947592964833302) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 9297870667660967264284) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 8265096208204882935862) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 101166210285606) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 8781541992974418231352) (lf 1089541)) (node (lf 24741897609229) (lf 7084360459103108497438) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 91268994875406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093899) (lf 918841538044854318) (lf 9076870068527682142312) (lf 112710479093899)) (node (lf 134702859460757) (lf 918839882200645672) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 140748629696550) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 9002893894868871446548) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954848892909928580) (lf 95667175669800) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 8560262110191096102934) (lf 3522841) (lf 3522841))) (node (node (lf 999903581552459926) (lf 8855211860285916020764) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1728707) (lf 116561118134336) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413)) (node (lf 3408215) (lf 8560181054193896308774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221601413) (lf 1135014318951071772) (lf 9003056044246666379320) (lf 13221601413)) (node (lf 1062952877763674252) (lf 8265006123018195828766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890756686) (lf 140754333827084) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 1153022669206519822) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 954870336271843392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669491) (lf 639016) (lf 135802102669491) (lf 135802102669491)) (node (lf 729175) (lf 15973179502) (lf 729175) (lf 729175)) (node (lf 1024123) (lf 9003083046053221351444) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145159) (lf 1135006071808557108) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 131953073193006) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 140754334695542) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 6789149506826970382372) (lf 3391789) (lf 3391789))) (node (node (lf 1368227) (lf 7896071240443822080028) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 9298167931624653324364) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663)) (node (lf 3195235) (lf 17181376568) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 1153051260133146692) (lf 10134560903)) (node (lf 1071952929991475342) (lf 8265096195010743402526) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974708232082422267924) (lf 137998642053140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663541480) (lf 7969669061156398088212) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 711647915559436422) (lf 138551552344142) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 107762542051396) (lf 1007699) (lf 1007699)) (node (lf 9445872513900345000124) (lf 6789149499130388987926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 172041) (lf 14362476630) (lf 172041) (lf 172041)) (node (lf 12684992669) (lf 117659824472116) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 675614716265152520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 8560118002699601379364) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 116558702215196) (lf 1368103) (lf 1368103)) (node (lf 15638143113) (lf 9298167936022699835476) (lf 15638143113) (lf 15638143113)) (node (lf 16175145189) (lf 17181016076) (lf 16175145189) (lf 16175145189)) (node (lf 3424633) (lf 15570108496) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 105564056191040) (lf 17181802604) (lf 1335429)) (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939107644646129676) (lf 10402988040) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 8707538820807587446798) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 140753461166160) (lf 13624254603)) (node (lf 93091568025198314593222676) (lf 11677319208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106488855) (lf 140754334023716) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 129752305074196) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3557007381) (lf 10470162460) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 117659287601196) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389402717) (lf 134150821412944) (lf 8389402717) (lf 8389402717)) (node (lf 3547567) (lf 9076680872263355498518) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 819740897712603164) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 123157516910646) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181)) (node (lf 3490125) (lf 118758396592166) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 1044936275599687736) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 8855247890182446678046) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523106831) (lf 698140415009931276) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007367613317292) (lf 9530114062) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112709673787525) (lf 954862087988478004) (lf 1153055660864077932) (lf 112709673787525)) (node (lf 9002857885867424759956) (lf 1080969471201902632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815065) (lf 1044916484390387732) (lf 7986815065) (lf 7986815065))) (node (node (lf 1237015) (lf 117657408553000) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 112161863598126) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1130534364192292972) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 9076770944255903072278) (lf 3408159) (lf 3408159))) (node (node (lf 4362330141) (lf 95667980976156) (lf 4362330141) (lf 4362330141)) (node (lf 11953940565910645915652) (lf 8855446067257749012544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 9076626821371245559816) (lf 16443547813) (lf 16443547813)) (node (lf 3359067) (lf 1153040263003439142) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7231862348606289805445) (lf 107212987236382) (lf 9076897063737167347768) (lf 7231862348606289805445)) (node (lf 11142112669538808283150) (lf 7896125284738862252062) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 1107963581578215438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961448981879698046982) (lf 12886237248) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101717107859607) (lf 14227767336) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 16510050422) (lf 794713) (lf 794713)) (node (lf 2072701) (lf 1153055654958497812) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 954868683783176256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 7822284277342989189172) (lf 4094074909) (lf 4094074909)) (node (lf 6510321745) (lf 5534689829625983565832) (lf 6510321745) (lf 6510321745)) (node (lf 3359023) (lf 107763145932836) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 105563585773596) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 1080980466318344270) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 9076870015751124008968) (lf 15638257831) (lf 15638257831)) (node (lf 3228009) (lf 129755526299716) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11208351879) (lf 98966985670696) (lf 8707836089169320017990) (lf 11208351879)) (node (lf 3691421747) (lf 8855401012569777553438) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 140747891441684) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 9076473705580984451092) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206178758790) (lf 1135023667417153620) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 140750642962500) (lf 1810635) (lf 1810635)) (node (lf 141304224686273) (lf 108861718052886) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5972860937) (lf 16912613500) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 9298239976024551850036) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 9002686722688942260232) (lf 1876163) (lf 1876163)) (node (lf 3473729) (lf 7969885242734605287460) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 8855446047466539712540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874094915720) (lf 138552693194836) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906726091) (lf 9076680866765797359628) (lf 15906726091) (lf 15906726091)) (node (lf 3187075) (lf 16509747280) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 138551552508028) (lf 17181868148) (lf 1335431)) (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 85221278613512) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091597) (lf 7231862345302922264590) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7453250302387237781643) (lf 963864889196724268) (lf 9003056061838852423768) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 1008905279020367912) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 972868789379727398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 17181081620) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 864777999537930270) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 131952938975276) (lf 12886417588) (lf 12886417588)) (node (lf 6241820701) (lf 17181925456) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 8707754997987748134934) (lf 3293449) (lf 3293449))) (node (node (lf 990895282651873420) (lf 963856087935942684) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922744) (lf 112163071557696) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 129751499767816) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 134151559610406) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 954852741669879836) (lf 140749837041720) (lf 4630683653)) (node (lf 130303739125901) (lf 7527091324072197799966) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 16845471756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 130851414065166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 1135006073083625524) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499191) (lf 963882476215304232) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1269840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852597305) (lf 8707836061681529323540) (lf 7852597305) (lf 7852597305))) (node (node (lf 47830836371475) (lf 918828891647868972) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 8265096203806836424750) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1108016360619688046) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 8781713111068560949270) (lf 3178789) (lf 3178789))) (node (node (lf 6510092319) (lf 9297969746852769595420) (lf 6510092319) (lf 6510092319)) (node (lf 13758931077) (lf 131954281152576) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 9076689871766028861448) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 108863999754296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 918841536971112478) (lf 1044942872669454404) (lf 2617319431)) (node (lf 131403384971431) (lf 112160789856286) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 85221681266702) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792527921232) (lf 9076770939857856561166) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 87420906365067) (lf 1008918479804039244) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642742935) (lf 1080987063388209192) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 1130511270958104632) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050138345532) (lf 7305649325995941199894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675913) (lf 954875280852942924) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 105565196386356) (lf 8389107741) (lf 8389107741)) (node (lf 141302345474265) (lf 7969660047360073564168) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522863) (lf 127554355527716) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 112160655638556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 1080987063388209230) (lf 15637995717) (lf 15637995717)) (node (lf 16577781959) (lf 101164465455116) (lf 16577781959) (lf 16577781959)) (node (lf 3408241) (lf 13288210502) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13356032135) (lf 13086867496) (lf 1153051260267364422) (lf 13356032135)) (node (lf 12282388627) (lf 9298167906335885885470) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771141) (lf 972862741730230294) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 7969732111551181389844) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 1135030262339436640) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655849) (lf 8855301941074556616748) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1071965573368102982) (lf 1827019) (lf 1827019)) (node (lf 141304157569216) (lf 129752439291926) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 5973155849) (lf 6641539521041959993372) (lf 5973155849) (lf 5973155849)) (node (lf 4228243487) (lf 8265006136212335362102) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 6789140484234552836104) (lf 1892547) (lf 1892547)) (node (lf 3178821) (lf 9002983975657512042532) (lf 3178821) (lf 3178821))) (node (node (lf 819750800901554310) (lf 131951865233436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302231115) (lf 138552827412566) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 1062926485121794060) (lf 15772246187) (lf 15772246187)) (node (lf 3416479) (lf 130856380121176) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597579) (lf 89620666974236) (lf 1153029269094957112) (lf 1597579)) (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097464516) (lf 1130531058946473992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 8781388847497343172622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720907) (lf 1135001675037114412) (lf 9076870059731589120088) (lf 86321394720907)) (node (lf 134702859493557) (lf 918834384642424872) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 1130534359494672422) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928259766) (lf 8707691946493453205524) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117108525670533) (lf 1008893187614048286) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 1130537661385048152) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1044917583902015510) (lf 3162383) (lf 3162383))) (node (node (lf 86441664369572064459407374) (lf 10469310492) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 7896161332227578953792) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 17180983304) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 8560118003799113007142) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074084997) (lf 1008913529384468508) (lf 9002983986652628320312) (lf 11074084997)) (node (lf 130304812884109) (lf 7527136360068471586846) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192781) (lf 1130533258238197772) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 828740402130911246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6346382602072256233604) (lf 13087719478) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93696104703966975552176150) (lf 13690830888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 15570526312) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862694456) (lf 8781695095570539806740) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118209782145171) (lf 95667175931950) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 117659421818926) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130538762775740532) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 1153052356557783062) (lf 3326245) (lf 3326245))) (node (node (lf 794689) (lf 100066027552796) (lf 794689) (lf 794689)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 140746615816200) (lf 7449927751) (lf 7449927751)) (node (lf 3473761) (lf 129754720993336) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2617434119) (lf 1008895937332641822) (lf 9076770969544670511172) (lf 2617434119)) (node (lf 131403384938639) (lf 1080950779504345118) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 698140415546802196) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 1153056754067488782) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938927759) (lf 13691805772) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925142) (lf 16107044904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1071957876786708536) (lf 761883) (lf 761883)) (node (lf 141304224653533) (lf 8781388851895389683734) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 729111) (lf 131951059927118) (lf 729111) (lf 729111)) (node (lf 16980123837) (lf 12080234548) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 9076464691784659927048) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359031) (lf 135250937036836) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049378) (lf 7896161312436369653788) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637995657) (lf 16912449614) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (node (lf 3506545) (lf 130855172161606) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188972292462395396) (lf 123158389325864) (lf 1062968266563715152) (lf 1188972292462395396)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 140754333909014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 6789149498030877360148) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 3825639465) (lf 8265060173910305767468) (lf 3825639465) (lf 3825639465)) (node (lf 2056403) (lf 118753162035227) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 17181098006) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 253979) (lf 711654508266242076) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 112162400469046) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 9002749773083725561864) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 8781713118765142343716) (lf 3342661) (lf 3342661))) (node (node (lf 8486322024707295297670) (lf 864777994169024542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 138554572243056) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 8781713105571002810380) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539325) (lf 129757942218856) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p36754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113425951fb8cda16b42c351f988be0eba02fc2b900bd47de2e1849507950b8e3db871685c30b8419782e2a3eb00ec07891bc806b070401a405f8386017a390c7e10e4147ce006800902910ad6004814a80bf16f402f81ec85630ad419382b0a3e3147c88bc5430ab5054603b9116829b054400a814ca3df071402281dca3db03fc0924de19bba37643268de08d27147c26b855a8d1b1a4c2b6868c8c5f006c05390ca8c5718bc2b5862aa3d7148c376855ea3d3148421451e7845e47963fd874b8fba1d2a5d2c67b0cfa2e928f1c19301fe432a8f0c6f70ac1477e2d881e4a3bb17b431e51db811602fa8ecc66d0b5a1a2a8ebc6450cc506a619583250a8a06a28eac5230ded474e16682c7068507fe1c0838303fd47461bf82daa39f160c01251cd81fe052a8e5c5690ad618f28e4c5a9083618ba8e3d08120fa192483f51c582ea05ac74c47d38ed61f4a8e1c5a921f9074e0e080310456074a8e0c0ff025546fe04580e8a37b022c06151bb8d921be2352c66d0d1d1a8635085750d4946e67f48feb0c923f9a86cc18321b2141a8d7c119235d46de2ec81fea36b0dec89751b39fda3f9c35a8fe48ac70e8428f8521078515862b184eb0ac146c61d085ad078614ac23e8194a35f14ac0ca51ad8ad218f28d5c2d30961065e0c08196a35315142ad51a7830e0604060444f889e19d28d2c08b01cd45861498124a2bf457c8b051a38392086c012518580b246128d0c37b071d467e125863ea33b005c2c3519b8b8e0f228ccc5d50c7d0f261cf83c8a143428435b86b52081428682786bb2141465e1cf80630795465613883428d5b1ab43559038a327012c0935191838e17542c34fa780ae01647d3518f87161bda8c6c6410e21462e083849d08b146262ea806903f5251e8c489470cf225128c4c67b0cfa258a8c1c7f10e251d063a0918300fd461e8b68798a30b0e7c1e4878180fe1e048c1c7ef0e21460600a801b01cd45fe66686a919a145f63548d14a2f7086413151798ff21e863f487a0a1831b1c86046738b0e1b2c33985068e830e7c0e187410f0207b434b83caa2ef17242f4517589ae1bfa8b9c36f07111f9e3fc86bf0e131c243f3517186961b4a8b7c50f0da10eb61ce83ac878f0e7c1e3516d8fde1e028b5c4f30a0a1082731c1c103a51b4e36386d29813059c0ad81711cc51b4636386d0980f45ac6048155180d45ae0b3815b18bd45a636383510da519be337865b0b4e1b6c37a90f322d10a0e3658282a2d3135c344466f8cb6169c36d86270c4a1bdc37a835b0a4219bc2ad823709f213ec07690f3218e43ac34582950685459e1ce858f075919be37b835b01da43cc86390eb04321a2c1518240850719bc28340358506164401a81d4a2cb1a1c37340c981fe049a062c0c5001603228b1c52707661082889c3550c061b5a0d3c183034d1c1628c85fd21811ba68898730825b14b43744129825200340964399838a00fc2d782a303c50e5e1cc8325072d1c0e00387050e050f4e03a83d28e4b1fa439243d3874612b42eb83d2a2c33fcc7de86b32009457e8af8fbb0d623fea8afc6bb0d5e3f128aec1c7059e07f28adc59103a5456623d84d8a2af16842f451558bae19b416986a2a2a709e41a1515184e20b728a7c04b0255453600d814aa2970d941b481e4a29303fc0a75147874207140268024a28b16a420b83c2a28708641204c5b98ba316c283477d8f6e1df239cc7f10e71445633686a28e7f04041a147078e0e1cfa04bc187012d1cb688a872ca28316dc2dc9012a27f174c2ed8264a27b17b431d513b8bb207f289cc1c703fd44de0828148a26b03fc0a447298a4a1ca2899c11f02320092898c57b0d1544be10c8268a25b149c240512b8bae44a61d183d2a24f0e8c2ed83d2a22306048885125838e176c0ff512386ba0e5238ec7e10e3944861af8394a21f0604887479190021e4288fc66d0d111d7629084208e1f1c3c3ae511d8a460d9488dc6c90dd144663f88778a22f176c0fe47a58f721e4e40087a48e171c2c3c947478fee1d1a88ac8010fe51eae3e187aaa2271c243d447638f561f0c3b1510583024412888c52f221f0d740cb510d8efa1edc39e510b86b6439285bc52f216d44162989104a2131de43f887cca20f060c0c380e6a20b0dac0cb51038cf60d4436a51018bc2073c7ab50ffa1e243f62f68626a1f71d6c3f487f8a1f3174431d50f78432099287ac5690d3d43ce2ba857b0c7543c62b4856b0c7543be38687fca1db174434f47db8e161f6a869c35321a543ae1ad838ea1bf0d3c86f50e98172065a873c1c903960d0a872c219048d438e1fd8506a1c31b241b486230dd519562f086548e6f1b1c39b50df8d8e147433d86d4a1930db486450dda19a0e2286dc0e30351436608381a68eb31fdc3ac50d7874a0e9c28350d5897e112c23250d38a3a17fc36b50d184e2433e10c8361068543363fa876ca197065c0c983630255432613782bc8e6f147436a46438e6e19063f7874081db19042b9864281d703ac00980ec8ee71c3c3b947578e1e1d5a3a9c7dd0ea5431e1bd86f68e9f20043a750c581fe0092861c1830351430632986d70fae1fd63fb87f4a17f019407350bd90021cb239ac7c30e69137626e8434a1770d641c750b986c2090a85bc181017a1ca61b381968e1b1c3439441958302065285ac3f9083d) (ReplayFast.packedGroup 6 0x4bce0ce80d4a5e314bc9624f718a9613627b1cf631ee14bbe2029166a5db4ad42224ed789760f6476b52eba336461c22152e98b3e17a25c0ca5b02622e027b7c79d08913b5e7b78ed6a5cf0ca40cb52e58b520f0a971c06723994b86162814ea5bf0a9423f52dd82be3b6a96dc5d322514b6628f8480a4d73d4421787dd0f0e49ac7af52d79ec23d643378f5c9edb0f4c7b652d58a42107a969c19b01a14b468c38444a59f046c08551fb806647ea966c599075d4b2e19282e4a59313dc2af4f6f82be3dba963c1a307020e0c0fb52c586ba0652961c37d03454b06139810a963f2cc409c8b1ea57f172c90f52bd84ee042a874d0e91e994aee2978192a57300cc2dd91fb241a0f2a95bc4f70ab54ad63ce877a9efb15140d24f638d763d8a7b6cf7d1eda1abc7b352b387f6025a958c40707594abe1d6856507914ab68849216a53b485c2c780370f9a44641d752798b760f2290bc58f0bc548560ca80c6a413461c2234787a3361e1c90d51fb880e459a7bec6b31ef93dce8818e1908623dca7bec6bb1ef947de04f8024a3c743cc94351758de60e5a8b2c38122c31514861515b8a4a0d8c0cb51138a4a064a881c42f085a387a874cf5704123d1286dc5d503f5434e15b814ca197018c90b47418b8a1d02864d0d724f120062d391748fef01cc94e47f18302478a382c6c70e091fbe0c090ca8fd316fc90a466f8bda19ba3f0c3a123f51f7603192088f930e7c8fb47c382024582356c6a90d591f060e0915a8f6b1b1c88946d98d9245921d8c52f21d10eae36386d883af07040eb41d5838207520c6c17d03190e761ce83aa85d30e741d841ef85d243220cfc17f033d070e0e181ee87970e7c1e541eb838607aa3d9c38321b51ec636390d28eeb1b1c88146d58d8e1b5236bc6c70dad1d963ba87648e571dd439547278eea1c9a3b4c7c30ed11e563e187c08f1f1f0c3ca476b8f861e3a38cc76b0e311e363ee878c8eb71fa43ad47678fee1d9a380c7f70e011e2e3fb878a8f5f20043d7475f90021d7a3cec7e10f391c6e3f8871a800f1fbc00345678f92159a274c7b309d11ebe3d784e88ed31ed427447678f6213a2191c76906451c063b38322800f1c0400352018db6169c90052ab8af6189a954c5c700c610bc1e4525183024942953c525235147c626891f0a437018c90d41ff838e07fa8efc1c523bd46260e39188889f1b2c22741d38b2e074a8c5c3a72315466e031919a825b1b240964035841e00d2952c37b21d5452e0e2914aa28b0e848a2472983021ca2085c185021519d636586748447072411141fb838e07ea0fcc1c703f10ff61d283fc832306040c841938302064a0ccc181033107960e281e483c707140f141df838a077a0f0c1c503c107de0e381f687870e841e145f98d9a17e2373c6c90dcd1b9636486e484fb072c13e4459874e11620eec1c503b906960c181a48357060c0d541a38306068a375c6c90dd51cde1ab8736a27701cc89d521980e64862892c0772249438629690e0a5470cdc19882dca5430c4c1ac8314a53f00942bb81faa53b071c0a680df03ed4a6e06b8024a533066c06a52978a5604aa94ac4ad22a9092614c8342848b09141948248a52701ac8945291847e0d0a8fcc03723f14a3e2f68624a1a30dfc86841fd80d2071c8c485d504ae09740fe5245871a4912946c06924551d163b58744a5170fec21241fd83fa4a261618342a50f174434e5285810a002c074513b838e0b6489d5203a406178a941c2d106294a060e382d10bb207e2317c52f0c5d48ae0e3922aa4ff1eec3cfc7f70f3d47e61ce858f23f149ce1cf9272a4fb17641689114a4f701d489352798506141c0838458a4ef01dc89352758206141a932c5a724c90ebe1ce83ae83db070c0f6525b86ca0d0a90ac1c324b6093490a51b780e6071c16c91b6a443169c9104151838e0542939c48f07951ea627487a90fd21eca0a8c2cf02a149c60478506a4df01c4894526d805601fa917c66d0b5a48ba935c2b70d4148ae2ec922aa4d30ecc26c47b78fa21c5e3db871700fd499e2f692658db618923e9c7190fa6178a237c46f0a0d498e29384828e3f1fbc38f526186c20aca92fc2d10d4149762cf85ed0cb218a292dc5bf08660f2292cc66d0d3d495e0e38150891300f40424485890a13b4244525586b60902929c5a10cba45da069c3c901a61c843c252518a56064a927c5cb0bd1493619b8262a4970ca4131524986f20b6c193838ea48f0b4c0a75245853a0c5a921c2a508f61a3a920c2a5062d48fe14e8293068548f62d183eaa47715dc2bc8024a4730b141a15209873e0ae48fb921b0f0f48243c344198832104c283523780b2484a91ac671068548ce36d86f68f8f1fc43e38566a2eb1b6c8ba8688a463071c0fe522f88fa0a94347522d8036031a915c2d103f948a61ce802f075d489e32c85c90c7d489632c913ca44747fc31252218cda1b6c344518384420d0a3bcd1830ef1487e336869ca43b191c2f4521b8386171c0f652198b9e457290bc39f0386171c0f683cb056e122c35152158f0e48240f55213873e170c24683caa423122c350520f88f2049a906d1190f05482e23d82a5025548263db8742a40f13dc20f52058af618f224fc57b0c89127624f849d0a0d480e8b687caa403189c8ffc57b0d1112de3708342896b12d427a84b6a3fb)) (q (ReplayFast.packedGroup 6 0x2b40508024a78302d4311938ca77f13dc21253bda17a067a3b4c7690ff907be34b81eea1bb437436a53bb84de19fc9cb53538a2a1afc9a986d4a7730e2486686d6a76f02d407e53b58bc21b029d9c26f272f0d449cb53a38a464e8a9d8c5d503f14ebe2928194a75b01bc134539f86ce4e7a9d5c45102154ea61018f90a74f07c406e82628f471e8c387828ea74b1cac3d153a38dda4e1a9d0c6ed0ac14e7e2929346a73b1504066819ea73709049ccc5ab03c54e5e146875b0ff21b529cac35b26c94e4e0589104a72302c40c8538f87ee10d29c6d2b708494e2e2f086bca71301bc01253438ada4d0a9c3c61922354e163fe87950aa54e0e30d9381816a091a9bfc5150ee94df633c86d0a6f701d489a4c7b984a056c63d5379a3ca08b29bbc35f26c94d661c19358a6eb43ec146537385664dc619b8242a6df145433c86d4a6db19e439b536b875204342405369824206529b3c60313e94d961bd8394a6c70dec134446d88da141a9b0c52525894d7e09a82bca6bb13d423f53578a864d5a9adc11503194d6606f9160a6af13442ae535581be09a23cbc5cf03f11d5e3ab8796a6a71c243fc535186062dc29a7c76b0ff94d363fc87090d854d2e1fe8506a6931fec3c6840ca68f02c40cb53458482087431253438af618929a0c379061a42ea99fc47b0d194cf602481dca677180c70053398b4a077a99bc525221d4cd62928196a66700fc0f04e1781fe010c70b50c580da431292dc68f0d1209c492d4e0780de381a998c591005a1c4c38887390c821f040ea8e15069a085c19147538a8e069a191c5bd00ae38540f6826f06e6094c3a98322a65f0bb415e52cd88c24b32625c06f18954cb61ae838ea65709fc09452058aea4812939c02b24e54ca6906919a8e871d8c24c47178e2e1d0a987c049261d4c9e2a390c2a64b16948bb53238ce209f276ac5b1009a3b528aec07322b94c8602485af0552078a98fc4ab22514c762d8804d07854c6e2dd802d0b221f4a98cc22306854c5e2fa8222a62b15ec2b5868ea62700a4029807ea62303fc150812a8fa71f4c03f52038b6e19342169202a61f1694986c2a103c54c261429308a61716741d653098b360752958c59d25614c1e2df8029085a4612982c3f90bf14c0e13882de8b83170402b824d231b01fc8c681ea9edb01cc7b653018bb607ea11cc29b0471480e90183c889d31e8427452ff8b5e078a97ec27106fe0b7a97dc4eb09654be61b090e4a5ef02d421152c78b4a0782956c4f50ab54a6e0a8921907d149ce22f83ae847308e40ee51038b3a398c88683ae9edb173c2d28ed5a46207ec0f190d103c138962d881e29c470d6c1c78e1f8662091a70ec5b103c1386e03380849c3300fc0ee4e1788f604aa70ac5bd041607aa214c7610579108e21184ef0851381e12f85d52271381607f929b2399312e12f90da88eb4ab48fd446f88ea11ba02dc06124e5000e02d8e051c0e000c0af8e1a80073d4c001805b1daa38647028e071896312403483e71c3a16ec70b8e15251a388c24a92c70d5238847128f7103fa440c97b81b514b5385e02d8e0502ba381a702c05b1daa386400180691ea644ec71192f91c360f9c70e8e050baa48c416786b11c29381602d8f5300063b5470c92f91c360f9c70e83e31c2e163c89d8e2300d2387c881864d0d62385416791491c0a00dc7b652f9a276388c97c8e1d24321acc70a52f9a276388c24685510b8601a497b85d524620b3c0ba8e14a5ef387c881864d24120f1a979c2370be23b6a957c37907211e660198407088a1e6c3cc911922da4aba96ec64d1eb54b4e13882aaa53317640fd478784f2113a390c2210b0d016e001805b251a1e1c0348f531ebe017421785c307921e143909299258e4aa47695299859e07dc0a6824b25314aa60ce849514b5016e02d83e724d73d540ba8f4c80b73d5c00180690f0e3d4c935842f00ba16ec1e487850e42176489d81fb0496016c769526b9e9a1ac47af5265a30e0f228aac47d0785449e2b986249ee30a7c1c683169edb01a416781f7029e053418a92a106f6006c00690c3236a0214275854501f2065426c80c708b60ffc97683ae9ec717d476dc08d0445016e02d92f28f0f000c03487869dab000c03491268f0f449c7a840d186fa0e52001ce131e8a3d4c76a800307ce0f9495487890e8a1e143ce8721085e3d547a7855125d6111c20286471eb2034406ac15f1da503462e3805d01aa092c1268f5b0b924772001ced51ea64aa43c2879d0e421e0c88c805d085e0f147ab8f631eaa0f8c7a780031da6019c3c340039eaa0f8c7a7858f033a0344001926b075e178422d8f71088d1e1e2c792a90f121d143c2879d0e421e0c88c85c700ba10bc06a824d1eb61e1c2228447080a152c7ac84d91ec217b432d8f6d08b639cc1d791cd00064b4a3c3c58f0c8e193c2f08f591ec21e1c2f68f6d056e452473940d59db603527b6c037075a0ebc1ff846124ca3d727b1cf571daa3d4c95487850f3a10bc1e284bb0aa20fa4975844707fe191c327864d1eb23d6c7b085a90bda189436d86b51eb93b5676a83df1ea13b5e87891769dab3b547aa83dd1ea13b5625d8ed51dae0fa403592dd0d5e44ac7af4ed59daa3d447ab86af0d6a3d7c8aa8f5c9db7066c86981c29dab3d8c7b68edb02be3b5276dc6bb02ba3b6a97ac5c92449) (q (ReplayFast.packedGroup 6 0x4ac2191cccb190632bc19584f30672140401e8c63090e0acc2308287152908a66418ccb041e08441028cab181e324c946916a806300c465d422784260844655930d190505ee0c281870b02473a018c73b197e300461a81d3067a06140bd832b030e32dc42b8025038a071c2b8857f0482320c64980310b2216f410288dd1012178c3e687cb0fa21ce432082e31cc60754114822707c60f546078cb3260e4c4c191523b88f211dc6318287199545ae3548cce9013074c39d8cbf030e061442b80250ae215fc195833d038a09040e38c930b7a320c10288dd196e32fc32681c51906071c6498205186a00c4600817b07c6303c02b880900fe03dc065933091bb32dc61a850509e632bc21084750c8e18a242bccb70e7632fc61a8505030213cc0c183a1195e1084203883310ae23742f0887491bb47ec3bd879d080e06c4224473b986a074c282818509e6061c39d88dd004a0e846578cb70842101c8b58cbb07ce03f4408516b874232bc2be859f09e6140425d8cd30cbe189436d8ccb08fe117446a48dda2d632ec61a850509e632dc1f08caf0842101c46e516ba2d6303c91d83df196548ee8b58c0f186a0714641803124761ddc1f28caf25634ac465b523b838e324c03185c7038a320c0c281830c8245b402d9213079631cc667848b02a60b4c15b8cab0402486a8b5cc35038a320c01881c719260cac19e8241030201ec101805710d6207c04d8873101203dc8b583d728e632ca595c185030e48ea4abc24d19251cee0e9873b05d3167c17485e88e772cac4ab873b243b17341f54b2b92ae303c39d8caf186a074c19e8333196e45ac20383db1966016490e85c90b9e51846638c9304ca313c216824d165548762cf921d28db4bd4663521d885a48743cc5461867a0ccc0c381830b92173c13280ee92af1cec4ab83e719752c062b9862c92af32bc01e8c63186a13cc28084bb08be120465b916b080e020c4ab4afb82de318a446cc7327f6324a39dc3e115f51c760c2818302950ba632f8cd283a722341748caf009a01046418c0f15f6074c10883e1197d074e4468cc3186a0ba4657804d190608ac0208c0f004e074c39d873d0e3a0b8c65b8409013a001403f4afb8082303c0258c6302de32ea174cc3519862234174822b19060ea60248c63007e059c60742e989e614141d48427186a330c205888d06560cf412382e9007e01246078c6315f605b46554afb95f6318c151947115c92bee63183a909e61404665848728d90ba627985050752109c61a8cc308162234013832b067a091c6419475181e013ca3082e902460a9457d86eb1602332aa30cc0f1906102c2ca8cab041a074c57ed4610e790ba62058183142616540c0812908b60ba43bf870703a6080c64993fb18e604cc0b18afd09a632eaa3ac181134200f40c58c62a8e7171c8c64b018cf22c02a38c181021e2682a37c3ad0ef31de403f546d88c22beaa35c1870306097c0775469859e47caa33c5b70bc5519620583aca8c7173c0fd54618efa0eb294fc1c7253d517e0c3818301dd2236195833d048e14142798cc3186a517c2128c83045622342048cb6a8bf0cac19e824728bb06140c3945ca31b061c0c180ef04964632a2ec1e1038a15bc012488d830a061c446888f00491b6629483650db1516e2ed80771da9516615181dea8af181c3098586a8ab16a42d3847ea8a714ac049808b0a0e0cb40cb5451a20a010ca10544f827a050c012544d889a134c240544b843e09a2a24c3a1074a107aa23c50d27b1184630886050b0d511634086850b0d510e1c08547028a069aa20c537175950fe2ba85690d1d50f61f983eb0b9a44a2a1dc3810282068aa1cc0b9033150de48381b1122d50d62ba85770af21a3c8d78024a86715a42b9862d0cc51da63638768a863145433f83ab22f24352a17c5ef07f950b61b586e6a85714649a493dea7bb14c49ee54218a6250823a4c2fd0e9143ee1a393e29ef735ec7bd820b1e9509ae87d828e84cf09ac19882668f6b14349c287b4a853185c20f542788961eba3b4c7690dad50969518264a84702cc882542186d606529f8c67b06aa17fc36987f90ff61d6c3a593f0a83f02cc0c954018a465002a0ec37b04c9506e2d781e0a83317640fc54178a1e1dd2a0ac4550215504e33e9404a8230d7c88d540f80de07daa06c2170c02026c1174253842e033412953d1a7a21fe2a05c5e10d85502632386f4a80f3efc36d8fc2a80b0d340e78301051d500e2d581e08eaf0334129875708695006378911aa7ff146436b53fd83e20c4a9fdc2cf00e644d29fcc7e70e6d08c604c8230a7df02649f753f780e607da3aac5ab03bd1cd639a8754a7eb43ec14550efa7be43bc0c653578a3e4d5a9f9c40d09c6154a9f8c1cf045a0c8414553ef821a06429f6c50b0992154a9f5c1df27d316bc2d586eaa7cf02cc88853e5899211929f1c217045d4f860e7828aa7bf180c28c83aaa7bb0dac88d53d38a321ed23a4c67d063f0d1c9e9876d07120c7c18e822f051a1d6c3a453d38e8e1d649e953db863a0a2a9ecc3f708194f5e22584bf09314f562a1855ea7a708bc190828ca7a31e8423253cf8c2a18242c353cd8cee1cda9e5c5a70c494f263f186c0a76719ec9d953c78cf24f1c8b746578bc2195a9e3c7f90ffa1e843ca846509c2154a9d1c36927454f16290855aa787) (ReplayFast.packedGroup 6 0x6f40db8c1c8647056c61741bd837a32641018c8a837b082c1088c80836f30341028c0a835f16ac11e81e0809f0ccc191832b071e13ec0d7806b00ca51740c08069001206142798339010225442af855b09ae0f9c093804f196e313c2d581e319ee19bc15741af98a60ccc191832b071e13ec2798339006200ec43f8b2b02f602140d7855b07ce135402792310d3a0b7a0d7c18118b606f488381af036e20fa883d2271061314e199832306560e3c0c2818700ce00c401d887f18a6013c0e3913b004a0e8c033818509f614040c1814b095e13548fc4c5380ce00c401d833306460cac1c7808507be317c97a945d10c3314c67b8cb6837b06040c18855103a06f44304b319662322263bd10718bf03c40184b1f849a10cc58f8a2086470c8c62f806718e5317e1918185030600c401d8b2b10fe51e41f283e703a6317c0a5814905a651da62fcc7702d6317aa3cc04f22ba31ca43fc23d10fd242648481ad123551de27d850107be0f9c257432386463466004803b0061325e19584f30c5618a42d386e6966334641028c96864751dca3c832300d2013c97a859f00d601a40328181030e518459885cb010217a48d3861b017d0c8ea3c9477010a00c4078947b009e0f9c1918cbaa8f706140c381c7245600941d184fb025e140425c8183196e313c6598ccf085e4aa2a3cd47728f644c40e39478a8f701a4a3c4b3189f604bc28084b906660cf41318cb7189e32cc6498cc7199e33dc1268495166151e61f2804f997e013c64954778b56078c150815518c5518628284f3084200c4032806b196e313c61a8caf196610bca305469a8d2386a321c6431cc551d619e832b0302061c06080c5008a090aa39c185030e071c03b8024a8e314140c084f3030e031405f8047083d5186203808112a9517e03982cf03ed51760c08183138750dc4bfc9c3036625faa1bc1b9035a2902a18c00901dd4cc695a83aca657162c10585e2a63701bc07753098302060c5568999035e281a48fc91f035a2432980c51d06ae1b5a96fccb7085a32ca958c18324cf03f40754cf7886210bc67b4c5b830a061c04180250302060c62d882f037e20f262dc1b9035a214a62bc07726011dbe3a5876e98a7141427d84f30a02315c62d842d18a525460c1818112a2499c48181b71219499e0de81af123d25460c1818112a1483e0c28181241d48ee649820b197d249e49380cd189d2546a1b895095fb167457e8e62a46f10bc43b487f807e5172427c821109e06c443f51f9a3f206e491b4005880e001291bd1f903062154913c1b11195488632f85e8a3f306040c1881d107e06dc41851cf822650c28cfcd45004945ae2f69226a26306140c383a1008200926a2c1810306207c0d6884c994f0cf41998ca68f3310bc02e879890a320fc0d688608e3706b4418409d8302060c42881ad1045001601984450f321e6c002871b013934ce32c8d33257e34da69dc2410c55329e132945e9947173c2f44c9da262189a600c5bf23092376016802918611e0602c8781246d22362bd862c8f6f00bc3db921690af016498d48098baa18ea39dc65b0ba244f2069c05d01a51a962e9913c8b2316442ea85d11945164669b85d9193907ae8cf81ea845308a489e8d328453169c1148d3724ce3512114c5a70cda488469d8ca7006b17b48c840318e7632fc01880350d7632aa027c205190500d6018873b197e06140c1803502920b4c1144035806231cc01a804f064712ec0e9815918c5074e0c2818109e6140409392df0249013e639873b197e00c43578ccf02b2318c91786b5199500d663980310e7632fc0e9804f19260c8c2de828709760cf419584f30a021abc66780350bc6191c35a8ccb19a6169c33686db24421a2c09182a3090209041df862a806b00d43e64323840a082c641803f181d013e65f804f251a08a63578cce809f013c639405585a21a7a01ad119006a013e0b18c0e806b010401e8caf23f2318a018c73b197e30d40c18031006a015465985bb009e303c020803f195e320c10782051956324c65b928d23f651a4667877718e645b403084950795013e10882130416320c6558c930092318c0c19469009d015601a80310e7632fc1148c0f04220154641804918c508a61ee8cba80ab084c1058cab19260544027c15718e500d639d8cbf00620a1c0138c350a0a06042798035008200fc01e8caf1906318c65b842123f6101c3bf870703aa043c4c940358e7632fc01882870452009c65d81d3181e015403f8035009e32aa143c58f0b2232bc0268c82809f1c4c39c9119004e0c8c6678809050e32bc027804918c64b34665866d05461a3a027c0270302320c42b804e850f009c026804b1906318c0ea827f050e1a9466548098e724464013845b075e32bc0268c8324760752191c2e30fa21c4c88c80270b72178c32386a91996334c191845b08ee0ebc65743238db60cf419592010d1a0b660ec8240806b1c4c39c9119004e00d4657858f075e116c16c86b1199d0b6635b8ccb2442334a01ac04d0096320c01a8c6280ab06140c1805900ae01546598c9318e6128c0a982d9059e333c3588caa845300c4013873b197e30d40e981830b1216a42d585a7195e320c66582290646303c027880908b60ebc3bf87190e0e4c24655807f00ae0154446480999060604404873d10af4cac0ea48098efa)))) (q (q (ReplayFast.packedGroup 6 0x1bbc89048718a8a1bcc2af484f84ca09a404593888fd30d849b882ac8fbb0d2c9b747c1891a38323c0c52f032d1cf6311812c882f104420b85068583169c01a42bf85820c7415f41ff83fe069a39cc10126451c7e02b8e148e3b012c8aa4713807216741d7470380ce45222e0cd4b1c66082c7134287830a061c143459b8b4e488a2b2c1ad036a2432191d11922cd08a603680ee804f011c1f94007800e009c60741d380ca317a0bdc98b035a27f2013c02702f6255c27d84f30102156c68c81850302061c0c18d45109e0092013c1d3006234646618229234e106c01341d382f6255c27d850100d6019c2588183122224bc0998c7282f705ec1ee81d283d702d431241d382f60f8c68c895703d6074c19142298302061c11441d38102074c0184323998606040c39461045308f405f41eba8c2255c0e98027990632bc01c802683a706140c380f1010232cc65b8c4f085e351443b802482f7001c60740898b8e018c32081ea80f300648ce402792ae330c0c08187018202fc1ff8225047a2bf46414007996e009c0e98cb3000e255c11483e1195e00bc04485cb00f22caa044c00704520f84657802f03a632cc4ab817b0646313c0378c930b8e17040444323805e32dc66181d31966001c4ab842f230a16fc9128cc682f7001c114856507c232bc0178cb7004e074c659805912ae06140c3817b00fe1c44320916d2196324c0e38025064648dc627432392ae074c659946b198e16fc1914565800e08a41f08caf005e074c6598957199e170c2b280898112331a2b2c95703a632cc02c8cc3045232dc00383e1195e00bc03c8565199e170c2f68659230a10bc31f825f189d159666785c3030a060c64987dd18e61c7424583cb02921e2415b8745243501e666785c300b201fc8c28711085e45b4627806d00f108a665b8cc303a632cc003807b12ae32ec1f58229186a4c1ca3642299986009c0e98cb300b2001c2cf89570302061c114841b018e089411e8c8300fe1e043898711199e1ce48b685cb1cc615942cd918507964b7c2458d330bd1074e013800712ae0f5c1ed8cbb196e0cac27d833309e6074c1c7855b0aa24c220e9ccbb03a62bea013c007198630343818cb3001200c40238caf008a320c2ce804318c6009c00389571926015c03f871322320f6c9398cba8e070024661800712ae016460692f51926331c65387e9189d18f62168c008b83489466145b78cbe48022c8c11302222412003c007197d0a1e0e280450049033e2179184800f033c003804302ce318a067c007050e164406783a328e6255c2db85c100fd16de6618713223216da2e0c0571925164606783a3050e001c4ab81850302061c06382250b221f0439e82e300fe01448cf45919986061c0c080c7047a320a143c0cf000e330c0c08187004e00bc016802b050e16a420d83c3018e0f5411e8c8910fe3182143c1af190d033e0038cc3019e17b44ab8cc30302061c65980590b7608a403f871305c6446439c87d10b2216dc063804700860a1c6578c630bc60ebc966864708b6332c9008c968b6f0ffc20d9167195d16464ab8cc3044a08f43e08c82845306040c38228819f033c0038957198606040c38cb3198e16ec19185b70453009c11443239966071c0378089030a061c013802f004a0e8465740cf800e255c6618181030e324c02b85bd1966331c3f48c4f019e4b7c8c28229805e00b46578c83083604de11e80c6819f015c00480272319022696f918480f331cc3e48cce80bf1c5c70a40078062001c02f80dd12ae24d202fc00700f64ac2003c05f1966001c02f803100a2255c65f85bb00f201cc044802900fe4614389871105c644648b687d1189e00c4039842f086631d42dd80510796122c00b87c9019e079c2c88cc319ce342c68985ed0fc2343c35b925f19b1033e0f385910b76330c2d580090032255c19c85010b1e485c1d683af0c8e0ffc22d8137019e078c15182290cea00d469b4229a3c6302a09bc59119861adc11440cf8c8e44f466f40898b76255c61583230e2245b41e4842f187501e603c8029186901e603d803100f216ec0288957030601fc388864122da0f2c2458089189a434c90d40898b76255c8c2842f196d001e02f8031067a0ccc65985c10496098c0f88073197e0e7c018805112ae237403f87110e3e45b42dd83cb0c7a31246188c710112033c09b813910e2001a31ec03100a2255c03f871122da16ec1e5839f0e3e1c4c0e08c4f186a31cc0448703026e033a2dbccb3189e32fc66385b7086646122e0c07b12ae060c07b892b124e2442191d3130645017e199803100e20cf403b826300ea005c4ab8cc31926313c65f8c3518e632dc2de80290b824c4c66387130e220b8c2f685d3223219043e891fb00be32bc66787e1199616342f186470c79255e661822785d2255c91d8c2f035e00c40398226985f32fc1088c8292af013c607422785d231cc65f8211190616ac0d780310012089c0ab8c62927f32fc1098caa85d30ba40278c2f035e00c403a806d25ea331c6278cb3006201b41998073067a098c219895701e624fa174cc2f035e00c4027833d0666060c17485cd0b9e172403c826524cd06be02281ae985f013c6068950983b167c9104c0d8b9e0ba2605c33d06664a049d6922a92a3324c6418203181d21fe23e86b5191906f6025920e836f) (q (ReplayFast.packedGroup 6 0x553622b8674a72f19fc28a8113272d552e37a939493c3044c4f0554986a23262aa0d5411689551e1be954586b60e52aa1c5cd0b0d5506a1c8bfa828b0e040a2553f86fa21da98bc259262d54f6194838eaa77044c7504c9d8b4e3272a96c5ab2a5954e60f88262aa6f09dc1a1553584324394a99c2432a63011457e552f84223ef2a96c03f03c554ae2d085e90aea1a2aa94c5a50489549e2e78e62aa4b00f409255238ad21a2a13ec10504f954860268e24aa3f1684345551d801a0054042551b848e090ca8cc04525fd52cea5986fcaa2f13dc2105515808a010c155551386ca527c1c95511971e543e34b8bf2aa1b0dec43b550b868e08b2a84c6971ff54ffea8193ff018520262f68808aa0f002409354bb86ca52ec375550584d2099403791a4aa07004c00480c2aa031a8482954ff803e004405f54fd86ca1a1c29486eaa9f70e0ca3c80e300ce068aa7cd4df007e0aaaa78c5e129e24dbaa7bc5a10d1253d62ba85e8a9e70d648d054f1899a19e49a64bc58c062f12a77c3cd07e135366e784311a9953b610f80a7256553ae2d285a1056153a62d3862c8d4715ec2b986a2a9cf0ecc89654e58b4e189a3f6c7650fd9538e0398266a9c307240e382649baf3efc7a6822b1bad537e15594bf03c153762d58626a3071b348c151d184aa4742a6dc59f0bd253662b98626a9af050409d8024a9ab534403982629c1b1b2c70654d38086011415854d184d2098ca67c5d52461533600480e8a9972e3c56d81e91689527ea4f892aa62f024498b52b18a5e0d8c95854c98cda43d4344535f8d2e4d7aa63c4d30905531622a8506a2ab32ac1b181810a5e0ec43179154a3cb19e48f254c38ad61a228aad155191553063f9936ea97f0aac2d782aea97b01d40a751e586aa08bc8f283aa996709c465954bb855a16ac8cf54b986aa4dbaa5bd107068552d601e8126a96714b430b86eaa96301b40a454af80ca0212a56c4e5093152a628b94a8a957101461a54a98222133423454a786fa430aa52c527083d05162a38145035542ee1be90baa9471a5c22584bf027212626c2c20f1f21352e6a58e2d041a384a6b9cd831ae6083c6c254a189fe13c4240549f854a5082a49c53128420a9437553a9a9263d5c9d48d94a927524c10582111e8952662f2866285e70bcca4c549d80ca01a41314297866e0a5c121549b861252661858aaca92f1b241b08cc7048613cc15186eaa92b367c7cd82031ec151fe1b0829128fd524e6ba82051b01524608890d4a91f15dc2be863aa91b0df41c9548b86c21a1430f86e4a913004c0fb54478b96511c34f5487a2ba398c0d1493f927e303aa42c27105b5520e74b81571dfd52060f48d80a8ff08d41a1547d834e01b4861547b86c2047405b8190a8f30214a3b803d032146fe8df81a2a8ef00ec0425473982232b41098cc0a8db019c0a4546b995a32541038c10a8c30cdc120545d8d120acaa2cc065237d514e22c8506a88f15b42f454398c662f62942c065250950b6033814ea8031e7c39153ff801a053a9f8c06925314f9613482630baa4f7e0349230a7833fdc7f986491fe94eb61c190ce991318546445389801207da9b4d419224a07dc03984b4a6a7050c0d2534784e603fc155532b86961b52991c5d10d4d4c7e30d8244825b185c09653138c36090a985c1cb23194c2627593bea5c31b3410e8342a5bf061413990cea3bf038c8ef52cd8cf213349a952b1823a50e2649c61319254a4e4d681e9133149ce861808b1a25499e16f925f80e607ea91bc5330a0d48ae34482aea44f045c08e802485e70c1c1798aa299bf149c66f52258766108a911d44f034d48862f68242a41f0fec68942ef83d20bbc7c351f9866e0ca419e8720a3bf038401251cf834e43640a751bd844244828d3c2750ce9467e15682af233b01240f04aff8bfe2bfa8c6c273004946161b090cf21ce09d42c351678a4e0ecc653847e91bb01a446e4c018a5e0d8c60083b1032a1ce43179155822e0092890c2651cc609a2883c3f907f6088a881c4f30a0a51c42124e1d832a38740cb4721a1ce1c841a150d3808a4b1a850c06f2455398e03792309c3b010c0614e15832e065402191bc9c1b09d41a14d378ada15a43514d338686439c10e8586998f0d846634d1983b60912689c1a7218601b40744d0f808e0f0a685c01b029d33de1f9929307d1339e03481f699bf0ecc20f4cd98122088a667c1d90489331e1218cbf85220d0a65dc2a104892436295890c996f08749824cb387020d0a657c21d0bf132ae1b18c00994f13f420f4c998bfa4ffa64bc2192171324e1da85b2991b0ecc2424c8b86c60652644c36103b6321e10c8242990318dc31c858698ef16f49954c758302514a639c50b27c931c629193c08c5f002c3174c6180de31da62fc0590791316e1a891ce98a710e4a234c4d86024fc242bc21110ad312601c9102987704149704c3580724c2a618c5af28b130be01b92cc9857174c98f4c0d86aa4f7a605c367268d3006295936895fb16940f14239808a08e23e4c0610f912bee1be91608f67428435486b10d5e40fa1d8c18107611ce60c187b285330a6439c471d8b5a1c724fec3a328e5262e0268e1c925f0d7ca00492b8a6250b2493c04d23bd24460cb9451018524360ca8197011644ca482c5210ab12376032826690ff0cc4192824290ef) (ReplayFast.packedGroup 6 0x33b60e285a519d958d601792eeabcb1b3436583a32bc9588e3268cc8a62301249884ca58d96588a650c4f9074207142d884f10d9a140c1a08673194a2f9c3548ca0ac47175c250869ca2fb1b34364900d188a08f4a6e4cfbac3e16c41d086cd0a060d0427c84f1038a45f42c68cfb1a3e19cc3578d3ea2fb45f4b1185e2a2fb1b34281834109f213c46798d110ce645f25f3c6cb0d922f9ab19d61f00ae1b2c3648cb52c662f9c66656338b1a1aa466885d11992480c65c554399a219ac66652118e2245b49088fa097cf0a8c5f34c7987e6128c0ad8c7899db1b3436583a32a8533963668503068213e42788ced19ca0e8c33956318d961b24344562f805200ac616562d88ee1a22b15c32d066a1b241c786f6ac5334543588cda93933d1cb1481b3035a2722b14ca470372260ab13c5af0d1158962ad91baac47193465a85d3199158862b4869cac3f1b3436581c5074216c42c3561d8b261174202839cac171adc6985331880a1654998844892d70d7cb0541ff859e07fa4adc95b12d6180c4ac495b8c0217fc4ad561b86ba0642b0cc54506fa069aa8cc2a32a31585e0598422ac2b0fe4212561384023e6aab5c2b70c82486a7d0c5c7232d3da66d2815f1ac5075e01c81d696d355ac5b44f4b86ba55da6bdcf4b1af636a41008d869e973da410682071e953da67b482031f4158461068f58ac1f01a40fd5507802a541ab06c0b504892a263008a88a4470df4911560b8de21b9a995c35f0de20e52231c7e72655100e26486790a321b1c225853727da1ee43dd879f0fea118c36a86d10636100c3d756098fb61efab03c511121d58161af86ef02591fae3d587eaa60b182c98253d1a6fe19fc9e8558b80de518aa51c53f294518be0c0862eaa9b0dd4ac5548d86ba523213dc27b2a9930ae03a8c2aac070cf400385fb0656091aa1ac5692869213ea70884e8ed30d2c3b44e0580da38123a0c0630e8158061dd92cf004957fe0da81bb103957f60dd8988abf706d40dd8970abef57dc06355c186de0db459255958746071cae04e319c6256547c755f986aa1b52afbc01b024d57d619282deabe7004c00480c6abe336441018f8cabdf20e433c8846abdb14ec29b8a72abd716b41e155e98a762492af3c013001202faaf2c5db0b0d343e20d8d0eabc744ec25755e186ca1baa6fbc6031bed577e19783250559577600d800d0185576e0818126ab8f0714ae355d98a621baaaebc3ed07420ed42c355d5a75232fcae9ccc11822082c64a55d181220d0a2b2c54b0ac94b3e22892ce88e709d42394cb3830632caae7c61929f957361d385810aee1a7c25755cba44e0652ae4c3a70b0215dc34f84b8ab8f072412155c58b5618b2ae1c5fb000d57062ed9456ab7f173c33149118a6244140458910ab7b36441038f8ca3ff169c8ff862cab7716842d282acab730d94a4955b7a63a0ab2adacf0520820ae47ce49038d2e3cba2b2c5650376240aad9c1b512490a5e1b08296ab630d94a2286eaab5f0cc40d355ad9eaa3e3c1018d92ab5714b420f55a984e656a2446c56d111956a619d827528a5569e8db84aeab4b02bc01252cf84e64b3a580c5ab26651a0e2b48b0088e71a0c227446d88e611b2ad1c5a90cc550ae15882af06c20782699c3611a654dce33c942a9f3f0cbc0854f67818e03f27a4c36126e53d1e0da81bf037625ea687c5a91a1d369e1978325056535e613982b2935300f4159434986920d1c1a589a89aef0c941554cbf853632fa6b9cd791b4e35dc10282111ae5369e6bc8213041235ca6bbcd7704163d1a6bccd791b4e08041068d729b4f3e7c1018da69af33d9c7a482071af156862d68688ab3f0cdc19482b2895b12b40d3559dab3a3e1c7c882131b015676ace8d950412362aacec20b040e3ef2acdc06d00de5212accc3470696227a5cac50f0a1a2e52acbc36303024636873918d068556561268ff6ab2715d42b486888f0302cc3c04ddb9bb608ac7aa54bf86c606042bd8cd91c19245e0da81bf122d24a618282f1125148aea5f922aab23133c3604d0b8026342aa15c60306aa50aaac7c355259956362958c0aab1714fc09c819eab1316042b7868eab0f1d1c1165585848e01249cc5583842e0942ac0d50f20091d564c5875523de108aabfc1ad143155f61bc8394aaf729e40d689f2aaf347bc99e8190aad30d0c1618262a22b073c7b54be78b5e1a2a336c66d0d1615a488a4b6baad22f9c5b555698cf655a2abbc52b032d55d62d581e481cb0394a5855738c9e3fc2ab8c30306122d4aa66c00b299955be005800901cd3a76a8e942c9cff00fc04240e5803600540724e759cfe3a741028e74a6b70d3c28b935a8d23169c34850cda19a45ca911c547244555b61058f9a93c3043c4f0556b95ae073c58855698cf22d82ab3c099220935268f781dd007e3522ab2c24d1f35558e0248240aac30d2c36b5375a6ea0eaaaafc4530a0d19ce2eb8672a41f13dc907555d82264352aadc375171d46b610b834d0e0103461ae80d087570d441d5449f8aea127a5e3c00b003604aa5e2d42128a204aa140c7470e020a041164b13a1fa17b48d64aff95fe2f1c589860117f12bfe5e285fd15fd2f165e28b108e7b0da439e555986d20d0aaabc5ad0d1d55562d58624aaa71a5c25f86beaaa3006c00a80e8aa9f1fe48b44be78cfa2f9a338c6710d15))) (q (ReplayFast.packedGroup 6 0x141f08cc0888b01ec19f8341066a5754a394055800a587c10485d507c2191c02a854b09ae4c741ff8cc1088a3dbc3e74055800a015493480052c3e08242ea83d507c25484196833b263a11dc23c82af19823254002820b2c65154619f832d048d1296327864b1a510e7e002898b12622b1405a931d1576135c21c8ad6841300141f085fb0cc6262c19f832d048e0f5403d961f0b6a54841a08335196a3324660839f00b210b42f5864b0b16480c1e488e328e657543c195190bb2550c3e34055800a262c02a850309e217ec21280a9016a587c02683a109f213fc0e283d5041212942a885d900de12e4a2780e68aa30cfc27c833504ca03a4a3e80ea894b174425c944f00da4692104c00500aa13541ea83e11316140c27885fb084a02f405480b52c3e01341d084f909fe071410484a50ba212e4a27891e894b13e419a85dd094a06ac48f4209800a587c2d883a10d9a0cfc36584f9066a13fc8c885d904d212e40399147027e07da02ac4d3263900162a8800500ee176c676820900f6015463c912880ab07142a880052bca16bc676820900f6333435483f3194a3342002ccb100aa0014104855119da3304327963522321f34222cc77192900166628ab300aa06bc22281c50aa216ac676800510f233a2559d63d157e15446768209038a3304662820b0b56579464a4209800a08246768cb4841308242a84631886231522a8c005196908262a88cc118220f741d1963d0d960714b1f86310d6a1abc6988d3f156608242eb93ce8c630e8c3668503068213e427881c51a3a347c2d586a90ce634822a8c3a300aa58f436686cb09e213fc0e2863117ce306c6748d29080a174c2c385af1a560f7468d847f08ba346c27c84f10ab615445df4c1b87461b3436581c51992174c2c385af199a1ad41ee8cbc97cf18c41d186cd0d96071460f8c230ba6161c2d78c2517771aa435a8c27194a306a318c0550c9618c42fd963d1962198c2028bca90f3335c6724055800a33cc6768d0500aa00146798ced1a0a0e8c3668503068213e427881c50b5e19cc5f3962884131b3436495c480ab344435486b51a2a3294681400599721b3400280550b9218ec32e8cd480ab00146588209080a101c02a8879035e196c6234879996208242028cc480ab58f45598d2700aa1e62104ccc12c7a08245598005078a0cfc196879900aa026412383ed007e43c40f047998d9a0cfc19a863b01da1754131420999820014104864700aa1e646284055989630dc64a805504161de46084799885e4b440b64209800a32c402a88790c8e1e643658cc5198231442ca8c6718961ddc64a916d041608247d08c11195a122c1cc928722fd21e6002865b19a91de60328778800b3324b1e8cb1085a001443c8bba983303c4a3b4bbbac7a3314559c6cd0d925552002d63d19622acc3238bbb196206bc0028445880e30da002ccb1085a06bcb1e86cd0d9216ac3168225000a163c60c83ad22321112002c005187930660d78033186d1116216879b08892eeeb1e8cb10cc62ace21686cd0d9607142d28ab311d2161a559c5a5085a1b3436485e50c4a331443cc4050c962eea3bcc0f11cfd05b602e842f24f10156658963d00aa48a455985a500aa1de4086963d038a21e4b1894a117ce336c0b683e7183121e608686cd0d9613c436484ff090e34442308d17159a21e42fe85870bca2b2a559c0550ef200dc086963d09e21b2427f8ab30b5e121c61685bb187e34442308acd156a17f494e4c3fa5de44246214c2d9a0a34ac202846115692ace02a963d156648a46824ab395660154b1e8cb9080a193c55d4ab380aa16543bc80370d961b243238cc10b76178c94e87cd08b6118488c92ef156501563bc963d0d9a1b2c36480551a1216ac3128647188234142dd929d08b61184559c6891a21015602a963f00aa0f1455985df07d12ace3bc810d00aa5284b1e8ab280ab1de4b1e8c2d187e0154559cab3180a118443c8cc50d9a1b2c36481c5035e16ac61e85870bca1892559c407156a11846988ab325ea34aa02ad63d185a30fc3bc8055080e2ad42308ccc80ab1de4b1e8c2d187e16ec086832d0d920cec6028c2f08c21aa43bb8acd156a4a748b6867b0c8e10ec54a917d23360abc02a8c94987f1b2c3649626985b58f455f84d715b610e45634779ac7a32e43bc8407157d1de665c8c2d264213fc2788c3f08fe58f49148778988716ec32792168ef31de498685ab19891de69908c050ef2310c0d78d349887337435b8d26980b34c40d78c428ef3116c990922907ce30143bc81af0b3234c23bccc05035e1de46105229880a2afa3bcc059005e1de49144c3f987e32e268bcabd0cf22ad2633c03328c9310632f8d16987f30b4b1e86cd0d92590c202840718ce169466281af0c4a197c6234c058b4a1b343648c05187e00bc31286590c7a3102633c407080a4c846338d35264206bc66e960b1a4d34d661c8c430d6e30f2633c3c5261a0a842d5933d187e0fb4b2080b1025113a622584e921a92ace69a842d156530b66338c2d2c8758f455f4c2d880a101c63581af1859015636585d900a9590601f82a12a3a04aab1fc5af2c7d4c36024930c9a5b34b43548d42ac7f1b2c364932129421a22b1ec50309e210840d7841e923f159448f563b99da330266bc6b10d52335c5f38ceaac7311dcb1bc6a91849) (q (ReplayFast.packedGroup 6 0x4400f80c11ba6101c408439b90a206ec0dc9547119507060ea80230022049c1cd88390b32214441f81bf10620df4af781c107290e6e0118011024e0e6c2cc81bb0c6a14b433c88f88c6b226c008801f11ae031c04d8dd28b330e84754857d0ade148c2908eb30c5a3b14202867911b50e6e1d08ea90afa15bc0dd88eb0a461484759862d11aa101476241d58afa15bc008801f073616640c581d508c222540dd88eb0a46148431688ef11aa031c99d41d58b32062c00883a1003e37c40638521037607522ccc57d0ade0e8441c882508c205a4089901f1056166441881bf107e148c29088470c5a20cc30190668b3315dc00c83a106b24d941868827104248c441681e91f490e6e1cd845d88ba21442b3c83f2a8e06fc418445d8a4657ba1cdc111107206e40d688c72a8e216a0eac11111d50706296856f0022007c8a583690dc60d9441280c71056044c73d8ec50456374a01cc03921ae07540e04285907604cc40e41d58302060c42884d7074233bc0c08183004600440938c6f08c2216c0d6883883830e84677818103060e9c4b5847f1a46117442d8839036223aa01cc0390d9219e44804039984a23cc1d08cf1000a323c01c8599074633f4196833b0aee008c00c8581038209fc15684d302de1a743bb877f1a8e45b438387c903aa31fc696814f059e0f9c65482031851070645d8005191e07041d08cf10b320e8c67e857d0aee0e6c01180190b020a1467184d302de1a743bb877d1a8e19048b685c30cd61f242b38c7f029e0b3c15b8ca900c6070c8cd824b0c6a191469e4c25874233c41d3896b08fe349422e84cf11d5109e1d283a71a82350c28340bd8a5e02f42134c238f76154a60fc3a5074250a24b5cc1f0a4a25ac2b086f311a206e44254c2198421c6e0d9871a984321540dc881c983f46a4434856112d61bcc0d988d091b3148c36483a5074e236260dcc1b086610b47144c1b9f5210bc7154c158372230a5ddc543095d23660c18bba911f240444788d90c062272447c5fd0bfe223a454c8a91fb1304e2a184b0980b0df49934be78d921bda5ebc37b22f52efe29185430ab12eee2a2850691cb10cc4724851abfe2142562c53910692aee1c190c295671484a2449fd885a23a24edc5570aaa435a4c6c359072925ae1d083a307d224c62bb856f0bd1238e33c88d4841310b4104407980f203a2470c4fd2949009e01d802691533fec24a8ef290f30b2494447cf8bda17c413447c78ad215cc31447998226043c4ca4779952a04444c6471186ba4d92358c3550bfe143c36b467386ba243231ec51f0ab513fe1cb838f06be1bd2222cfe7041e3ee21a0c8e110be03344544209a65252aa0b7c039075d0156291896a8057013400289fd28b5001665c800500560f8c0b78055195a1aec65e416f82de00ac00285b109e213fc1cc820882df001401583e3197a00142d880550d961b2434486b519990156015800507ca3302015c16f0d6205bc65a81c5000a16c4af2863d19420014b0f95210e2207142d895e50bbe111427c83a109e21b3428183410ce618f4151816f00aa16d402b802b00fe0b8c3e883d519f51c4600295210c7a0a8c0b78c15184a33b45dd8c1e8c7b05bc31e86b1ac7632d231ec16f196a00142d883a10d9a140c1a084f909e207143398cad0d6233420b7c3c5000a587c0b785cf07e21c44002961f02de176436683a10d9616c48c885cf0f3251cc3e3863d1a721ac4670463d8f8e588c002842d0ef218f4562932108ee58bc68786628f8f01546938d29035e4c1c61e4799800a16c4986952105461c440b7961f0bb2173c8bf816718d11de602c8055260e480c2c68c048e230f14366800507421b2c2d8816f2322587c2ec85cf00aa262c6108c1f1846309c0d79623085a1c4430d931d2c720fc2388c0fd12bd12962a586f482df0154002961f094a30446628cc1035e172461b8cc9260e51ac9878c6502de0f8465e44a5894a30442ef83c5000a587c2ee80552a42016422287790e2201fc0148c37035e3312388c7112ad648423bcc0551936327c0d79307186512962528c95000a54842ef84452c3e17441e28cd10d6258cc656402b8bbe00142d8802b0ef206bc8068c6b0d624c3466e4779800a16c4014962f261a1f1a252c0052c3e1744a908c270d62304c151963680ab015460888e3196a00144c585fb067e0cb41238779094a10bc62844a5800a587c25285d10baa262c2fd833f065a091c47187cf2a420e8427c83350d920cec27f81c50ef21e643348961016a028498e90c307c60204b008693095e053437c830d05b91296002898b0bf60cfc19682470f9e129433188790ef215444af8005131613e405a80b1263a276c34981bb17ad238e1ec800490f300141ec8cb48f9f001402a83e518211546217842d18b90e7e27c84f12c4901562fd80550aa20e7a3e3cc3d188a1ac461c4551800a587c2a88ced0bd7174c3314551800a587c2f2807b07e10e7e02a807b000a587c1cf963b0aa20fc427c84ff0b92172c2578cc9197a32d4668842d091a2f4a2a8c64b19821724664439f80aa13e4278855b0c9e177c02a807b000a54842d8898b038a0fc4af2839f088a2b5c5628439157602d4498439f800a17ec2a8898a84134c3424140558bd6193c002961f2a420f8410485d5088a01544c585fb067e0cb41cf82468bd7) (ReplayFast.packedGroup 6 0x204440b8603101501e665c86c90afa15bc27883a1074a0a1420f862700720cfc19684f9066a15dc00c8581003e23a42a8858501ce01e40d3826522ba0e3a2c2c3a1074a13c4210841f105616122a8c0390aa218c22c2c32d066a054c1ca865f10a213e419a83a30742430c07883ec850b15f4364856f0c5a00e41d18cc5050a32e41d3ccb5085a3322142c8e711a6180c4484153807215f42b783a312d6054c37986f10aae155414286271566223c66190d719ea34bc4fe8d08850b0a141ad803912d6054c2aa85570de21bcc2be856f0046006400f83a70bf6189400390b721ae0cd4b1585852c32344c87b82cf09aa053a1d3cac5156651d41c990d6850b0d6c4b581530aaa155c37886f30afa15bc56280b50c4a0e4c4ed818306660a141c74393867e23ba142c15307161bcc378857d0ade25ac2ab8555158a02d4312803907460e8414288ab21ee46d44ed8ca318c20fb2142c96b09aa25ac0a98019003e15541c586f30de215f42b78557158a02d4312939f06b615dc01180110b021a740a58843050a22fc186929f03c64dc417242858aee160434e8019003e00e4077857d0ade189480688a711d21a9c3198d3921ad054e2bb83a3004600642c083a702a613ac142835b2a8e0e541bc869f029212e4409428582a6148c28f856f0b021a2401c83a30a4a14842be80110742007c31680c70cca223c47c90771c0242b483390af085a101c47188e682a7157c2a18393117e008c14288d90032054c2bb85810d3a4ddc451439392d60a1402a835f06f20e4c18684d72b1116164038802850b0a144388585109606b44344807835a201a430c6310aa234342198c588c6300e41d18cf90c6233ca353c03907462182142c6a70b0a15f42b780230032004400f855f0a8615140a588df0c4a204c063888f1c023b1479d818b0509204e2bb85810d3a0d6c9ca839506f2204a46fc57d0ade0e941d08ab30842189c05a881a91a302d421046a78b0a25ac011801109ae049a2c2c81b0b0a4f9c9cf857d0ade18a4497888f030215dc2c09123066a0de486b85430d4e22fc8064585807215f42b788950b0a4e7c415862d0cc9204e45f88a28b0b06042c290d70a8a25ac2a1871106ba065401c8667072e0e541f3930f06f2204a451c0190aee44e400f80ef00720e8c859907b1e86397c58f8fb29027006400f80ef1026221c00c85772272216c01c83a311463dcc01c83a30406306c7c548a38aee160434e8039117e353242dd5f11ea516161ae8335072900e62be8577291e237c47d858500721bcc612403991a2237c47d85850a4a060462190d711461b3c61e8c2d10b600e2616c8df11f61614292832d032e30b4002833f291e004400f865b04862acc0614c4391be23ec61cc545084d309e28a844b02264f42451c8a3120122ee1c081a69147237c47d88d9084f30f446840398072109a2c2cc3911be23ec613948f1566196c30d83a1074a148421094ff0aee15f4322936506b200442b781e50abe150c32c858507461604aeb80f1000622ec45181cf110d309e613948f11be23ec61c86f312d615f42bb856f0022007c3229395018e18b4334881b18830f9c07e4c27a91e237c47d8c390de615f42bb835f184d30f60d988689873206c6108c2d91be23ec2be857726b21912562c0190062435c196833f11eb001412048839f0e08147de4875880e37ea436c8751106180c43640c19006007c00880c1102e20442be856f101618b404d8df691d70d6c47548df90360e841d1948f185a19741f484bb037e234437789010cb62b1446f857d0aee15bc32288e906f610e429c87b5114623d460f4c2d958a237c6168ff09867237c616c43911d11c1e1ac8706985306fc4684c27a6ca1912612c7110c89307e0dd884a9577037c55d4ac58376206c415884a90c70ca416782629087210c0d6886291f315f42b786270a42223c84548f586ce02c40c88245261a4cb245fc8bf0d2e23d2477c005048523ae5eb81fd254922ae002833f065a090a453c8a70bfa22aa46dc1cf0005235e3c58c5291ab143c28688da9197149c24348c785a60e5a44dc30d07252256377887710bb0e5c1bc949f0625216e2b785810d1632ac344485588760fdc9a4477d8f024e4c3be4847816203e241fc517107719f486a4839824a121a41ac3690c321b92419c369270d20c60e78f4c905b14b460f40bd874a0e8430d80bc904f008c0088367104d20ae1d283a10a5e02cc2104827816256340958190904b32ec711482188764f6240ec6ef0c3250423bfc5e120891df631493dc8e370dac0cc4707861a4aba22ec35908b91b8e297941e8cd719e42b34635860244522b3c34b21b9075636481810a62435a0e0c03903aa070222ec271061a0aba0eac4bb0a3e14a429384f109e60e9423781d4873709c4186837905b507562be856f0022007c22e856703aa062c1cd80c70c5a38040dd88f90c06226a0eac83f108e07544128ac5106a166621c87b48acf11742be856f0ace211c0ea862d104a180c7624567873606ec31a445d91ae06ec41941d590a20e6c2b341c1807215dc1d18023003200442c0812703aa3ab40e0845d073614842cc84d5029639c4335835b072a1a741bc8ed1092a22fc098885c8cd71c6c0dc88548b333acc2cc839b07463ab42be85772a8e4d6460a842d0c8a3b2a2ccc3a11d52))))) (q (q (q (ReplayFast.packedGroup 6 0x241430b93be98830604364836b21cd22de45b85ff11692226444867b113d30f6444810f104530e6437867b110114ee29d854117b123b645b867d11d922be33c88ae92b709bc997493b88764e3a49cc5cd24dd24de4ad8937127217f449d4c3784d200d41314919923610e448c4c3384d253844724393800a0cfc1c982410cb6213a616c37d265530a628f83b30eba135c27e84808ecf1b1c28a8766984b15145494c2184424c1260fc38301be068a60dc383112d30561ae8525266a2dbc0ca4c09a18651f446c4c0188aa04f42594b6fac322bac57d48b1843222c25adc219225e22c613190e50382090239cc5450e71225e2a291610022069a321c3650dcd07b61678ce6805b00b410180570c8607b211dc23504760d0a43dc87b112e073c4584b598882461c93c4b1f805e015ca374aeb8116010c0084ae9a1862b961928196958b262c58084229567148c2a2836b032a4cd4a289161034e022c008445f8b3a117c0b74a938a42157a044c5d10eee19048b680890af6432a4fec0471a1e0f0c2d686ea93b717bc04783fc802300448624673802219ca4d2c011244525ce008960092d70044ae54931802234ca486c0112b612406008930a91f700448c648f98022565a479c011244d23be00894d691d300448aa48e780223002472c01123bd238e00891848e43004439048df802247e246cc0111219213e008884e850f00441434035802200d2160c0110581235600893ce91a7004464048c38022513a308c0110c2122fe0089456914f0044a2248a3802244ca44ec011278522560088e04912300448d1488f802246422c3c0110b0d00960088024910f48240b648839106394c2179070910710b42188e4890db11e48a748698896218628a93d081a710bc0694859a5320b7c0fb48518d1a4764240484b9096214457285fd15d1214630185ff16b1212e5ad8aeb0c022dba421c03d00ce03fc0a791f1025520b62cf881a905700146428c3704563312104c2091969209e2e793de9037197c3134039807255fc4d24817800a3212409c6cb0d9216b4b16480b800a0cfc281832d09e21b242108d3a8413325465c8cc5199208246584799800a3254642820318211de65ea8b3f0c662fd22c0c5cb0d3915f608190d9064a06522bbc01106fe086413890d125be061cb019515004a566ca9c456f86ae026c8774427866e0ca415543a7809a262c97c8e24874b004405195a48747004405591f6874330246a981551ac50ad61818309152507563cc8778838300442d5803482a700441438030817b003415a407980f202f46f984051bd502f6204840b20a901e683f8df9080e417201cc1b5037625ca008c0111035008e06f8383225d007e1c193548033151c55d4011803e004400c896b07ce00e4333803912d607044ed833500464584430880a80471bb44b585550aae0f9c01c857d0ade0e941d080f10cc62b143ae862c803f00641d3896b00f2155437b807911b2007a008c011003323ec03c8c28802301e44b5801111b200642aa801f83aa308200cc5770b0225ac26a80110d3a008c00c88d902960e8c01c84d7017a007c0a98bc501f603bc97e88bf10163fc421390291b6e058478d4427885a41346e781611e7900461d183a107da25ac26b80bd00220e9e1d3855f0a4a054e4b5807902a630821d3c07918710ab627884f90abd00462b785810d1225ac03c80230022007c2ab81c113b60cec19680050dee0ab432f812b01fa0e4c5599214838301e40c18181184102f603c8577074600641d08317062a02f41f683eb0382197c07e80fb084e1bb455988130306037c4ed81fb102e0e9c4744817865a0e4c002885b10da3422409c079184206044ed880b19720e9e01c83a3074d202e03c880b1185109e03c80190022007c37c882d06ca53f4a4984d9018e510c077821906fe525a0e0c079062e0c541d083a307d6070403c8426901706cc42c41c1a886054c47d84d91956307a0a9c03900f215bc1d1858109ae151446c86890abe14944258c15038242c483c842d212502f62bb856f07460e842f483ec80f3054c47d8c1f00f2206c05e857d0ade02c49f393932c3618944058e2290230d5c0c6480ba61a0912403c30d22a1200e71d956520291c8e1bd90f68d4f02c412040bd9036054c47d80790aee0e8c2c088030162443c413934109d61a7c26780bd2b9a22fc7fd40bd82a623ec03c8803104e4d04058910f09d6133cb0d810d2b1a1a9c05e835b00720e8c011801909b2572407e812f029201ec1f3837d0cc60e3c2fd82e711aa05e439187f511e64df4480480382a6307c47d46a780f200e430c86ef0cc9192626785528b0b0dec99645519f7e58446cb42858dea0342060d0e9110608046c24079903601e40a988fb27ce307a03cc56f0022161403c81e11ea501e606085851fce161401c8feb050a0e8c1d080c107da01e42c28649113a08ac6ec8fd723ea239471742858afa15bc03c86290b0a3fa2060c93100f316140a988fb0022007c03c80c70182154462086a68183030437785851fe1030603c8585018101e62c2889500f215f42b7862d050a3fa203cc15306ba060447d85850aa201e41f386a7899e3f9203cc585002215bc0f08f5300f215dc00c80fb110e57c40fd9231234218c612a88788b0b054c61988fa8aa300e42be856f0cce198c377862c850b) (ReplayFast.packedGroup 6 0x327e13b9414993715ec3144c85a41a05b2072c06d190a039264ac4052956192c9764c8f854a0c4a646c5b12619321607481a12ba13206287867b0fce1dd263fc36b2bb12b960d281a309d62b9263cc2a325fd31be0068009029d31ae16782c3021531a60c2889d2c0527fea90842292e331a44b881b913fd31a60d681b3132111162228f5296b70dfc10c826303e21b241b48b5b113a0614a9b4b5b86d21b241bf82192c06454c5ad423b800a08ea482c6ed120915be28d856e907f045441f4c4f83064eb2622c0051ed9300601e8e1a9567151c600480798822aca2cec379100d075e2ce81d6917b0cc445e49db882a276a621c60f196d0a061a68280987b51f48e74c3986fe55a2598cd0b27fd25ae1b1896a86730ce4ad448fd85f24d7a47bc00528fd23b6b0f8ed491bf001465f48bd867e237a45cc37910ed22de13c8674915b1144240488186d2188c9c04393801e0084456936506f60e4c440488786d2221a45ac0b5263d22be1bc88a186260e5a44fc6c92ab11a9e1b386a6913315fc2b881c9038a09040f595c68efb1df444248938b3a2c7a444c633202921ce2f48865838e326c7cd8205200d1df6192877d103215fc2b8887310ca4e4c3c0862929260c5a432cc590efb15e42b881c7038a1df444285e910ca0e2c06048658d92212647e809c8efb0d7c3be886510ce06b4424477d903215fc2b8877c910f1864ae3488186f623f243ec2a5062121ee1b788ac90df0dfc172486583061b24634484dab8e30740d8484586c20aaa420cccd068520f62178886906f135c64648238a8a069a40fc5150cf212fc231481b89aa158231ec63d0a3e4d7240ac26f272d203626386970d7d1c6e1268f8c890b071c0e4838311650d06298871a813b0d0404e837b06f20df400b802110ce22b40a481c7110a07a40988ee486830d0404e441f838e07147b096131f8d0d061bc88bc839719647ad409d8396221404e82098af215c42f486c90afe071c0e28c850f3233541f283df0cba206c10441cb813a22140d8c1c7038a33046428205192902760e3800f0392005c0e5801d013a0d7c6208343000e00c463585fb018e24bcb02886b036203c41318017006203c400385fb0a0a060cad583e3083e133c1a08c4e883f071c0e28b311a8906c60c181c7038a254440f884d036221f204ec5710b06208c4068815013a107c1ac835d071a1a2c4408485106e0f9c2b0886f113207140e78e7902d63dda41bc5fb0cd23b3c45b810f188a2102242c8810bf620dc41e85ff116a19a41f283e7090920f6422883d0a3e06b443285450abd107e40688230bf6003c0e48017039600741a184f30302141401880c7083e21ec2b885830d1606042fd8505002e00c4279800f003a031c20f8ccb030222040e381c507ca30e41f18b3102d6318a43dc571001e00842c181cb038a0ecc093945c813b07240e5887b06b202741a1487b902a15c40e48583039621ec1a1868b1112332a440c00f0042049243dc38d0ae2160c3458889202d2056450838f06ba0d640e38583038a2214060951f10e645d444c81cf038a0c0440a8c6f1ed521ce0e281c7018221ae2bc85710bd120f642281bb11ed20560078021024a06ec40a8303021e3a8241ccde304563d72406c80d10720d6441e886a90df323c43e486b8ae2160c3459016907b071c0e29495187120e61ca880d904607240e5880d068607140e389511a8920361c6835d06b217ec0e38583038a2214060951f038a071c414800f003a203407e80c7107220de41b88ec9073003c01085270766107c27e8838906f19ec4574823800e439c1ac883710460e3463f83030afe15c40e381c5188621bc40d8d7a90533d747cb82031b35208e1ae83590ae2160c345883d1052208c6378c3d103d20f643983590ae2160c345835d001e071400e883d0ac2135c26a88b910d63d744068c811ecd21ae43d81cf113e316c449483d90de220441e886a9167037c13148738b0615c41ac868b06ba21cc1ac88b3191e22e463c8c3c991f06ec40f4c3d838a30f263cc1bb18dd22ce0e288b3102a21f461ec1cf1eb92266647882890e722644114837800e439c1ac835d18f20e3445c883710e522660dd889890e7227c2b8800f0042160c345867b024a30f474948378ae2160c345800f0042049464f8837103e220443e883d835a043c28e867b109a15bc6128872906f07140e78ca1021e044c0b58c6f107a20dc26b8f76994307147394c9f8376207c0e78c9b838a3d82647c1bb116522e61ac88b8990306b40dd8815184a19ec4324c7998f231fe1cb8c7f0afe15c40e381c50182206c7df4c7f8ae2160c43788810d1619ec7e14c79838e071463c80c1060621ba63cc3970afe15c440d800f004204940b483e702ea3ada63bcf4d1b16080c7c34c6f8cf62112635c00f002e00740c080bf006123f60e481cb06b6571cae18342916b22d433d88fc902b22cc33d88f6901b205433d880c98d30df46344c43838e07146214c6986be439a633cc67037e06ec4174c67907a06e44644c6598ca05ac0b981751aa531966328da502d2355a632c17102ce3a6a630cc6118ca056c0b38e6698cb31846ab81551ad131860b5817302be353a62ec17102b63c1262cc8cf18ab06e44244c51865a0652623c5212719311642285ff10450dc61b88866988735cc43749058a46)) (q (ReplayFast.packedGroup 6 0x34ce13b82e49a6319f40898c729a5f187c306804c9a5b0dec695c6f522452e2ea878b8a9a4f15b49554d25876e108a691cc59222134861be932c9a3f178418086c29a3b1b2c8a94d1b86f60d6c10c9239254932261ac936498670e0c0c1861b06c2086464492f91c1a22ac05d841f25be30ca68bc36319f1345630d922485031fd4363956122e2137c1404d1386de2cfa668c35519a1343688883b1235e029c2c388fe9a13133c682c3031901236646c86d499fb133433c934d26d933eea0781f700e64b0a67cc525266a06540218cf587022254045916099e73a540c58de499e35084429910499df117c451481d8a622072676d49f072d33a6290887085ab0b54672c10500e6053a671c6f30e213376378951299ab179c3344cd3843e161a65cc30d29e5325648690c284a718cc1bb825296df0df42a38b6f180931a62a383710355319e62a85e898b3029c05c802498ab16842cf8c7e9883011c8d84c238a8e11342958181034a430c5748371066a49c260dc36727212bae2a3890d034a2bac5744c15921a0692604c547180a0df4882942116df214c0d34b5b8a6211343438121298d2bae04f83708b3314e42cc4ae5a19a4f4a4d2c455027a045c9604973887a154a4b5c78b18452446572890d81b6035c01248ff870615e40d1489991f20e0429581a3218604ec27b83a3113223c247cc0db287523ce38180fa91e3071c92848e781b6239a417c35d06fa20ba025c36b0a6227f41a0804b0e3a0f0c2d48c7e91df161c38148e983d20afa39ec6f10e79157629186f10ab9239e06b81c70dc5239634390e08f57135465491d50ac11dc63d5877086330c6447e48d98cee1b5c2fd916691ab1bccaa248d38a8a14942af48cf8de21582466c52519512316292855a8ed317f43b448c38f5e5302460c5fd2601119e1ac91948573119c26d8468805b0ae401648bf8466237a453c57903552296a418d9e9147086419382770486439402280248c17182c026489d8a461baa44cc3a325ce025a44bc0632426483438948958a8a222e2c381a68afb06042be8506910f0dac48842079b3e081c7cd488589221234780487b804a049409580a52aed21ce1b3819690d7037c13348679e023c2c2468f04889f19d422784ed09fa109498e48658b4e17bc026400f801e2d6a42fc00f18d1214e0078aea909b003c60d4849801e225a41bc00f16dd20be0078c089033003c60a4577801e15da1d1c00f07450e9600783a48023003c0084673801e19ca407c00f1349201600789729007003c4b547e1801e2432308c00f11e5161e00788ee8b07003c474457f801e239a2bcc00f11c9121600788d888bf003c46a441f801e234a1c9c00f22610dc600788c2853b003c3084209801e22fa0e4c00f114d071e00788a2838b003c44e41b1801e225204ec00f0fc101360078586804b003c01240218476078200ed2350dcd005e0268c78801f007400b81c9001e071c442841f013a15fc01080850f320c5c402838111f2203a010c1b10042107c4428579183a07140e4809d062e42e410485830362008420f8579183a07140e4809d062e42e443582e70dda0dc44078cab119e566447883890eda1fd43ee88fe8363107c04e802110060c5c24286ed03623dc41b1924506c20e4c62a845f106e0a720d8c41f013a316444281b1083e027440183170afe07246598021090a1bb400b800f038a0074353852511f21e040cb837f0132214c4524485883e0274010880f090a1bda407c41f013a3162401c8850362107c04e83170b0715fc20f809d001e072400b801d18ce20641c088f88aff107c04e83148ae33b941028ef4883f221418588851972071c0e280c10af215c41ef83e5004217a432e865f1e9a3efc7dc8fc11f6a15fc2168c94853b233433c88c4813b00844428579013a0d6c426829c872722140e381c51eba3e5c1029002853b00841c5884880b713ac0d34021804222142bc857110e50086442829d110e02740078021083e016c18b86d9054a24ac093429d853a02741ad95c719ba22140e3800f002e07144329495010a226407883930cb2200a14ec885038e07240e2805b0b06203c18b8315053a334c66a8865292a474c91f83e707be0b2c25a458380b622142bc81c70b0607144078317054a2194a4a90170d3a40641f386ab1ff9203e20f88848aff22140e381c51ea23e2c1008fb688bf15fc2b8800f003a18b4063882f111623046ef405b9d2e22140e381c5292a107c4328f9b1ec2005c01083e507ce0f7c7ea8ffd1fc6117c03185c70eee45b402d83cb24263bfc24592472031201640781b31009214e0d988669033217c429477d816603f2242c77d18810dc6467837110f6121440c4ce18a8a47aa66ec1c9038a495404e4cdb9ef6336c7d882031b8d336e10882051b0d217e0df8cdb10bd230646686031181336e0d9885299af0d8c3c04cd18bfe10f428790c09997423c2178e5c91934a5c0c8485390a606d4464482f911620bc04d88c0914b229444588cd1182085c1aa860323ce4f4a662cfaf1ef2080c6e24cc386aa4f4c3019378997f143c9c2937e997b0c1c3354cbb8706227a65cc1c7038a31da65bd2572bc532c629686ea995b199c2f686689953135488b4ca583b2240216bc2d705aa0d0a3e4c407186a48343e446718baa097c8ee4295852a19c2650c6db0b35) (q (ReplayFast.packedGroup 6 0x3ba091c0b704a20d6c091845308db0ef47bd4453816e02c4b0d958d036a051441285fb08a610e45314453899e04342868a7f278e29b20a2c1b5099e298c28685390872154c3dd87f51c5d048e0da81bb016e09441ad854b222e048c299898903060df42a3947d034e30141c7813d121a0714189814503b20904122833f2166196c32f850708a6129c25485dd08bd048e1289117037602dc1ad912703060df42a3947d034e30141c7813d121a07142678313028a07640918241048a0cdc19f90b30cbe0acc2368ecb133d449e0da95fca22f06d40dd9443131144563009366a213180c5ff50fb981229f287ac35d01621a9cac2961aa1df22bc89150e9836a2852873ca7f27a6287a86ecb4927a62b8a68cc6151a3138be53f877514651c6e7f5871b1c5d433686683fca1af57cc07950d58bfa180450e4f059e0a12ba868c4cb17d943362fb8342a19706d451250b1887642c2449c203112500862d58020a0f741ec9b44a9186162a42233c37908cd22561c08894984f13046134c1980ca306280bd2a504320decb01835b202d331e4558cc6901b0be4406457786c215da2bfc1810afd43161b486190dd5430605680fc85730db45c84251837e0ae2127c2510862093a15ccb97057210e45ce50b3843608741fe50b18c663d1a857c111169d3d1e30086529bd30dc40d34dd9868e45ca15cc1bf05712b961a58ae48e0b0d543824a4196f229045dc4dd3838a03e2611c52b0a8e308c0558ae8877b151c4d283bd0156027c486837103490ef62a389a5216624441b8890d07792e560e2824685730ae4a218a43836a2932520cba7102a2d5a15cc2b9036a06ec4a98a4d0a9642bc4e742b992a642c45cb8b95036a06ec6e98f47146a292c52082f9099e14e42a987b50f7628443cf87f506ce02c4ac681911486043433c82b922de102c18a8de89ba72e545ce84cf139e2ee429c85530f6a1eec57c87f5181602c46e984ef134a51ec488890d1bb142ce1b1811d032142c64a981b5037629344e78aeb8a8e1b249ee8531220a51444ed857d15d542be2a381810df246ec298836b220a5084a288aeb022e46bc2be8d87215b276c7024db7962e17f458c46b197961ac45e643bda1860cc46db8ae886830ef42d941e583ca0124022834084f3086413c50a389a647f2677c00719de580a84bc941124a03344b05055a0aa19120a2d40f0289423e3d99096840f081c7e3507b98ae4a0416784b49edb08447b04f25a0ba3d4a786c041078505160a294891ed93ace89295a68b8b415431f402d8b8a00b273cc21903e639e443c4dbf8b9e0fb2330c1f92762173c33041579b7e3c940ab8eb29a8b35147865079876e0fb23e2c6990d361f1283bcfb10bd141c644882409c4f384c71982051c4d41767c682051fcd415610e9220a09b0de468e427983e209e40a98342a03f46d45eb82c3203d1b7e36f860d2695407e1bd8219113e407c31c86f4a03f0dec10c835b23060d0c31d865b115533be2fd947484f309e40f98cee94d719f4535501791be09023e2c2c70f893ff60b08f1c9f67167ca944fb1879a172c25a4faf89d6481a7d4c06901093e96ace8c5707e13e8619b810b11213e3e1f883eb0b4645da7bdc37d28863de6189838e9edf15b487a4f6d828a4e246344f678cf620a279dc2131b212a4617c830315213c6e020803d090122de22988b69e0b46dc2584c9f827e327a45bc699116d214642884829dab144428589e69d973d547c782051fe53ab6a9982469d5356f47dc4ea59f36401c1028f609cf31b2c30788aa9ce308641ad939b2215399e2b491269cbf364c0b28d608e7f061439f4e5da68a0912656c667195a1912729cd0f07e538ae2768df326f612ba714c2470b5609023e2d2e100990eae9fa83aa8e1f1c3c3e24e2587d201041f84e238bca199a653c4ed194d32ee29687e092bf19ec5b24959843232ea4a2c185298916462c8890b021e25124aac955087a10e44ac495592be10fc4aa4e1b86ce0652702d31518fd37ee2f98df981260ff25a5c30905f22d2a6fbc68d16aa428a5d2c147027e00925a5c30316952d565d28b550cf22d3a54ec2f9153937ce27692fa8c4309c4172460f8c42183c0264deb8a1e142c4b1476795fa54841f7431b86361d9a6f1c67908c937660a183711122025a6e9cb57282e2ee2453c383114d35a66b48b5e9b8f548497f847e9b6f13bc04b4da588a619d26c3c01b08aa4d2a6c2c61f0d1d31ce2858c729af709dc44f4d69970a2f4440a8bde9ac70cc4a3e88909a43151c1c190c3034e04f42bc4c738a1a2f0215dc1e90575138e28785390c66154cb048654816f02dcad944c9899210fc28686790bfa45bc3fc87fb0ffa1e843c687950aa6138c270840d27de31ca490c1b5124132fe4ae843912c121ee29c8439197d02de2a38d5306ce21ec1c182192186069c0708371016e558c0c8487b9aa6355c2a3837d034e04f4602887b1ac6348243dc37d28fa0d9c0749273001621ecb0d4d638a8e0df40d3813d28fa060ca3d889124e6443cb0d84f1247d355e0df8952902b0bac40a496b92d6314a6a9c1bb121d353e1bc9544993715b464d4d4d90f2347420f82649a8f0054004812a9a8b055c7524d438036040498c4d41899e2fca69fc41f0cc921be0f9886e9a7b0ecc26b83ea9a770e0c4034d398c0243ea69acce504c5) (ReplayFast.packedGroup 6 0x283e21f89dd0306290450789ae948318cc517c655133d283e55d8c1f09f2346c490c9ab0c0235f2488c04914b120961be8219134512a602484a9104a2eb44908b9d098a510428684390aa61eec3de878b0e1224445bc8a0f220a287604c8a1798a617ec63f86771019283e5dc859915f20d9c058958d1816064452084eb141651ec08b890c9223152c4888af90b322ee43648605a20a5144302809f0b0e307a505c1a50e0603ca4adc3812186068c2758a2e92234e4c1b380b12b1a302c37c819109b213ac2788df728f6045c488890d1ac603cc6598702924306d42548a4c904b12a4385c1bb139d12a6254835d036a01243858db32a1a468417388f3104a24846c48a7f147a287c5108a6c924323cc1ae950d1b6606d49a09579124228c45058a1d039e29847a949219b6613147178a1e91e7037c55d8c1f09d628bc43bc8f325892096a868db3036a285c53884cf0b32296a385c1b50a1a1c2c29b84c5104a54fc4908877141e2d245ef8b93087204d434b83730aa61ee43af879312b64f5c5b98cab17dd283e1be932d05ce24842628a0f19562d6c21c859908062c2a5adcb8517a22c1c510c6972b1d283e1be916690ef13142a5934111f23acc26c868d10ee2dcc5f7867d1ff121de26285370a1a38a43fe87950aa610e45af8c2717a1209626281b50a1a152c41286a1029a28f409a869705f23cbc7a184d90dde330c53f4825898a14dc0da8379268221dc53f8a33104a309c5364825ab1a4d0428688250aa61ed43dd87f5141d2096ac6934108722094510470b94e654fc490870a9347037ca6a8c1e895306d40dd804916b654344d184c5224e094425449a3930227ac12884cf13b216644d14b5b8376143452c8537098a449ca9f837d135e12a44ee89f906b610e41c7855305ce1ee43dd875f0fea505c4dc9341137e267c09a869711d129660dd89ec945f23e444c813b07461fbc079803d0325251604080f69247019c07d4605a20a027ca10836b0a6206041c088f90746071c4018d430c0a3812385cb0f17aa1c2c5fb492186fa02c4605961b09d6529c0d380d70022246e01e80fc894b04d40998a3c84a3307c55d84f901be0e0c0c18bd7225e346c0398639246101260248250816f18045da4049894a0124690891b016e354ca289132923712942a38abb009124660e78f58922725145e245659436180c53d44a59232129449081b5016e244c300843f0aca57a428684cf0f6a154c49187bb220a1e2c04c8c531235246625280b7009206d448b950d1231283e50e8775141d28a61bf9194942b18e471149fb83ea099a252c1bf094a290a4b5d25d0c520884132470f823e046434dc0d901ba009213cc00504f114d61a38b18856b0c2c15a44a580920dec893932d21a206d48aa91050132133c25295b90bf6143487d843f14c614e44b544a5836a012489390d10a96454c25291550d36133c8828099284251441bd835d030204ac08091830a621b240c0850d1b0e14d487d843f0aa61eec3c58a6318a6180450f469b86f64cb45ad8312894b152c024915306f64cb4173912326821294a109105021a026434d84cf22962f1411085310d9206042868d870a6a1c3c21f85530f761ef43ac878b0e12285462985fb0c0231fc4fd8677281528565148a591406504c50a470f945e297c50d8a0914d20d3421c81cf27da19f4387828e8d371a6c024516f86f6459e189932ca2ab152c024912721a234b28a9c37b22a3448c9c986f4a1d3180432b469b86f63acc0f8814701ba098c133833704420b9434d863aa1a30124893950d036a43a46d9c2191b6643d2759c35d1e9646bc1d14e29a7a61dd45764db38162405a6c4c37b265a32ac1894d7d8cae267a6b4d34113713346a258c4981f203ec01d80c6927708648a196031c5200146a6487b8c663342417d34d0ee91d5eb0485528e17133c2cc470586e61c12024c04904a309440dd81b513ae295c4ae8c09077a151ca218bcd16ba20bc5bf881517811c160f495828093094402481bb036a26bc512894118120ef42a3944316922c744178b25102a2ce2324c9450049048e10b837707ee18cc3ab404984a2048c32487051812012405b913280933014065837d0a8e069c09e882f288651f4604850d077a0e8c48680ed1ad2586c88785390872453c01e804909da21ec319893b0e161e443df87d50aa63d1c25d817309963acc6d98d891afa31245c4487b97fe43445f6887b16e131260f48c488e0b048c0da95b30c920944382812314fa19249c98a1f0c02441404c843f099e45443ef90b114c5454628687950ed64fca382c1b514fa10fc53f84c9143e1c143198a62899329fc53e835d2b1a1324536514ba8421b241ae818106f2119c39f8bc48c93048c12881bb036a262460280cb13ba27dc29c863312761c2c3df89dd087214e42868648a28f1bd4aa35131837626ba091c251024654fc12881230dde0e5c893949f21dd1a9e0da8988824709443538123226211b4899c4cf12de24f42cc896088db0d742365131836a048c874ca1f099e29fc717c59914c5330e2958cab258a28cc08693b294c310e45304919899e57a4491891312321ed2412d0e9140628a410b81cf19851a9e09181bb099e12a64fc89dd0b3226aa0a2c38d0685048e12881232a8e0e5caa28331016e449c05886a7028a0a84b0d44538436)))) (q (q (ReplayFast.packedGroup 6 0x350218fc31f10f92bae11090f89453073c50343bf884610941df83fb00490c7e1b58781063e2f22495c61d19750c7e18f887d837227ca18fc3870dfa0ffc18f81b327ba24ac3e3925912560e1c1798a7915d650848ac887d20a6410c2638b8a863f2c545fd8601070e1bf40d983ff061206e44f986c903020dac9ee892b2842441433b85a7021a0264314876f063e15ec2f88c53144628a45164c538702194c92d476f868e1dba620d24d05c907961b5853127d20792374d4a30dd255325dac1fb05c92e5e197833704ea30da5cac1cf15452d6e0e78f5a8ec71a5c17b813929461d8c474483fa6b64e9441f4a61a87e455a51ec79327911d263008748946f148c378855e9443022c0774a1d8896378a461c44b1185285e50587f2941f15143494307860e0e220a1d16103523df41988143027a2e52505c53d284d25569a786d08edf4f8c3b78dd892870c049f049158a8e37a2091c43b0a82048a488c6f32a8d23f628f848291eb4ec4333429d8d020a72478c3631916045c475c3a3032d0fbe1de83ee91af09c4159489b8de24dda44cc3690dd653f4a8d4887852e546a30fc3690c3e168437547bb862e28a418a47b984320dfc6bd47a5a43a0fca3cfc8eb23691c5e34b8c808d6304d40998a36893717844c94499850a12640df8b9689330a143cf8049178614dc2628bcb036a295c4ae8bbd087a06ec4eb888716fe04d424c8cab18e62f0434b85530f4a4f5a24cc285009225740dd89d7036a295c3cf888714b22c0c5ae834d16fe0bac1378bc30a6e13145e58bbd087a1ac4a10810d026a1a5c24d855309b612643d387590512073c55f449b8d2e0d34175826f026a131429b87b90f761ef43af87930eb21c9438488fd057e126c14481792b220dcc031871f03a2073c38b46b1979a1ac42879384910f2ef45e5854b103a24844ad8bcd160621ec59748258a521a1ca5d481d8a6244149c9865311f2256c04f914b25e63b6c4018e048f3f0a143cf81bf036a2e5ca9f8a568faf1bbc87746058d924e4c302479f837e1e7c142804917862e5c5e6835d0fae2d740da8cab14ae25745e0837d07de4d041c78b0316fe0b9c51047d780920a145e184c50f3e309c5e08d05036a1a5c52b895d0ca62dfa3dac35911351e7e14281bb13ad1d8602195f6833318440cc4757826a04cc51a42bb842e09bc1a681cf0576561c3b0465391f2226406b848511e2071c19380ab0746161c9d544cb843e31221c8c3290721100e33f955c87df0d9c05883ef0805132618692d2895304d4099891485770dcc15d443f8606250a21cc21f1451100ea3d8c0b032213ac08b890d14150fbe058836728f621cc0c888f909e2045c4488cb2850b06fc142431b86c2086447a8c4e8633334c6594285850a254c142831912da0fbc49e860112aa01246a989670a6e131428685530f761e2c3da896f220a026418d431987de24f40248d5312ce131429b81b5063225bc65f87b487df01246a98967098a14dc286854b080625542a987b907de2524655896509b2112c4b083f71a0233fc3d743ef92ce14dc262850d12aa154c3dd87f512da1dd4181896f07de24d2201c0491aa6259c286881d12de10e44a48cab12ca32fc2014439898a14dc3ba87fd0f2a32fc2a942bb85ea0aea206c69715490fbe3de910501321c243dd878b098a1784361867718fe17ec18dcc5312c10c66882853106ba387404695dd2a06221ca1086c90092259c0c0854b0dde24ac8ac831906fa4b0ca468343058a342a18cc6ef098a052c45c8f31026a2452142c049095220941429441175a2edc2628b9d0a1a10fc2a987bb0f160fdc18c8af90c021ed4629956717710c663fa93932b1a2ee45d38c9908960c6a142c0490632132c52c83ef0a6e13142868439087e154c3de87090f761e2c3dc8793050a441404c84c90c02314c2068b8509ca166609a8697093113265838a1715e10a162a582848873131429b850d17222f7458b84390b32154c5ff87bb0f7a44143c5870914390fbe52c837d06ba2fd45ea8b0f0c02132406f8abb183e468427592c5221e4524381809900e601d4629886b04c61e342fa90f10ff618ec31493d30b920fbc5fb44c997ea2c3c3008bd5167e13248588f4b0fae026446b44cb8a96248447c895b1d66132429b84c50996283c286843f0aa61efc3ed87bb0fea437432990b10f6a2f7a329cb071b6e18cc32944cb898a14dc759854b124214345ee8b1717da10e42cc844b0aa62ffc3dd910528421e7c04f86111a622dc2264c50d17ea2f543bc8b0f17c610fc29c8f4709961d5a18cc50d0092152caf68bb5122210fc53084c50aa61ee43dd87930f161fd418c9153036a28f450f90e7026a18048828099081a1a5ca564319abda14345da8911087e298426285530f761fd43a387b90ebe432c0da8a3d06e613245ad8a1f220a180410b8099063208ba264d39309912ed62a58921122257b421f850d14c213142a987bf0fb606d450f90e914192d6e0da90e694c306d453943ef98fe56e46208e1707dd29661be80b11816586c275947d2292069a520c30d04e252ea507d1052842452c04f822325e61844702495b81be256a490c37922a124460da8a7c904b12a489389110e16131429b850d009206ec4fb843f0aa61efc3ed8a0f148220944904a4193ba27dc4d780ed0c6626fc35086972025) (q (ReplayFast.packedGroup 6 0x2bc61d28a29809603f250cc697172527fe05a8d14937b195449a49ada59e046c083926292b32c3c34b8af091872f0c34b8b7e917302bc07e48998a722772443c0db121a0e94692488197be18cc5ff486b84364aca41ac3610c364e0c25c83310436245236cc3650d0e52cc36c4535869614d2419c0b50c3627fc45a442984de0dcc8d684288fd302cc07c437786ee4e723ebc35d2af109ae9bf867f022a09aa37ec56b249d1bbe4738c228dcb0e0444546dd8a2a230a140c2810ed91a1619392ca8c3336a40b38e9e85b701b48a68228852f01d40a5427d943228a45164141801650c2025c08301020092007c04b001e0504440833106d202d4311960d21c20e3c1cc80fc83f3086c0e4c0fd01f20204077400f80960da4364800f1132060c0e48219003e037c1c189591c1a22c413192df015a07142ea80731a5e229c44384eb2bc1072644c81c92a7e21aa0e4c04b11324e4c00783690d92526c0e486d903f2186441a8833052e13b427584b904fa0c5416d86dd0d0a0cc412380a106e2042c60a46858306227c342821b06e11b763f48b8e8d0b042c48681aa85b74c8406495af048509f625c8cb3043609f416d44b9815a333a16dc21b070213ac27685871f42036c0d5427d87024c8412280ad0b0e09f20fcc00f03921b64a4d804b11324e4c0fc83150fae22e43f48fa30a8e4494a0c81f719ce01cc25c80091b62576c6a241f9801e072436c804b11324e4c0fc9443293627cc26c8b8b17d2410c08882a51d7907e644c81c90096003ca45827103060da41c092e10d9232cc10d949b0dca1b9c11a84ed09d63f1c1598adb03f20b3c1688c5723323bfc80c8fe30972405465d849517e107e61c08ea5292a493c01e89bc8393526c0259393001e1bf430c95cf03920c543eb82db0dba0a5c37781d926421a149d895bf03f11a1644c87e90a8e003c025829706d21a14198824701420dc4a0a8c148d0b1fa444c81830096227c10d83710d091fa6350950f09b22e2c8204685922a1a12377c04b11324e4c0c1800f06d21b241218245055642cc05681272bb6032400a850703ee151c342c6a109b22e2cada42db80962264a4d800f0dfa072418a861906d243143f484eb03b20b6c157832f066e09cc123890d014206ac63494cb19ca3e1a16dc00f00961bf444c93932936573c0e483150c321fa40ec90c509d60da409380c9002a07dc16d8331048e532c773815b034a03c46c142db8096431427581a71131072644c8183001e012c1b486c904e20e0465992e1043626b40e4868503b231e42c393030bb20b6a342c00f11320e04025818306d209c497089ad03921a1434086c91966086cae7861927260914056858704fa1bbc96986210f8a4a1c95f86628ddf173c377427d84e20a94093930304fa0b6a4d6c6c906d232cc10d838104e2573c30c9393218a13b427589ad03b2161c0d580db1f420a84629c85905b526b61228f49015a26b245cc8b90fae07a494981b9155926f62c38620935b03240d348b9964e06e44d647d78fae2dda377c5d50cc509f600a9298801f012c0a086ef2a1a226410c8183003e037c4ac8c1f21e6003c13e489980964e4cabd46ef82821bbc025939311711bbe5b686ef009605049c983691ef655ea377c6ef00964e4c07686a117f627cc5c78bf31976043ca8781351d923cf463791ec8ddf012c0a0837910d61bbcaa2487d840a3e52435c0ed17f62f245ec8cbb08763faa3ebc1b9137905065d9814110f91ea622587a92945181615184fe8a6315a487891208a5314a444c4141a726012e0a0804b2c0a2ecca11887c80971f5c02581410dde33b445c404b976621ac0dc87d7028227cc2988605077a32aca1088f1171e1a845f9950f09b2012c08b84c7026a3cbca16807507d52d6e06c944a90631aa47af47d7828220c43eb88b9aa7e55ea418cbb310fa2c5445c81e506220bcc5b6883115b521ae4358bb29173050445c8bb310fa0504302886b836629e21dfc3a5077d20761c088f91902068a0a0c14117f51d362e58c1c8b3b47bc70c80f2863f17841808c5282830c7c1af81410b3a1d348d08019183e4d0440e8adb0d422e3c2f09580903b3b5c90c886a8e9b0c7c2ce837d06be03b465d874d071e2b6ca6585e11f2a40042e794868eff1f1c974474d863e05041af830d0a3632ec076874d15b51676abd831f0b3a05049a0835f23424f9ca1081172b720a843e38c6714f22b6c5c781310bc23bd4a3693fb2751167658a957b063e4f9c2ce476b8ed605c40ae8d6c8ed736ac0ad8f088e9b0c2c3bf459d8e9a29e228dc30d04e256ec2f48ca30b9616720a0c76b063e20741af91a10626207460f80df0282146a40ec81d16291dae18f876b0a35207618f851b0a5a0d7c9f580ed16da32ec5ad8ada8ed74f9cabd451b962a0c7c28d835f23420c4c28d881d157613ac60f831f06be468416793eb10d643c48bb876a903b2074abd496b940e06b44cc481d863e146c1bd81e516da2b6c5e4876b039e180462a8ca312d63d623b5cb6d22022b6a28dcb15063e1dac28d831f0ed60df41af8f788a3720745a289f31792146c5ec476b94f22c543a6cb4517b2048c5e4451b8c0232fc28d809b0e9a1dac4104cbf86a6503265dd43916892cce59981e9158505060a08c81827631ce1d280f898a73ef499c8f4c863f0c7c5d94b8b898e) (ReplayFast.packedGroup 6 0xe942c3827708a2069c08584f91f5e17ec30386d717de1fe438483030cf6342436186950bbe1a1462b83ec949706d40df8a4a93ff06d44ff4d41a846126257cc1bb093235049f38af89a8306fc5dc81bb037e1264a1189ce9a7f037c3f440e381c602d480b4b1b81661fa403280fc911703f48b1808309ee222a45ac0db12464b0a1b9cb2906e62de22ccc61b116a2c6c05a92f888d3145423443bf898e16621a7c527077d09ae1a7826a9a6b0dfca12496babf625aa28dc3590a35287628a8a1c9a6314549dd4921a73e2482697c5172921334e3098cd480930d740244b1b90661d52201c51508050b6605682d88f7306143dc4835906a2c6a142c27f050921ae054886a8dbf1b2436f4cc586fe35323e2c2cd0f8932ee2758e2a98ab06146c34bef830a350a00ec6cb00392d8e4d7863313b92be6b0289f89483073c7aa47a58f4a17a41f94a2586524d8a4e6cb63039e2b32477c50b0a6e23ba4d6ca41144926966ed8ff492e7406c81f84611d35258e07d885301f924b633d8bee923b19ec33e8bee91ff22342d3868a860f394c07e40b78c0602da145c28b063a0c1a479c5ff179911a633f937f22f211a23a1d08520ae102c6fa453984d207cc45e44e79372073c4cf44298a7225ca176cf232106123c83542bd86e609bc29b82ed09861a5c21482bd09ce1d0a477c55324fe20ea3dac67d0f6921a6180938a8e2f130c38b48038d2e26fa3dac2ed2aa51c5e17687168db32ee45d684bd897a21a2288cbb9173a2edc43d8af886331ed42858499063214446558cd7036a2472288c499224e0c664018cab1aa609fc14286d906b2200c65587b50a22143c2a5934113f2037c60f801919560e0c0c18687063203ec4d6942c8db3200c65587b50a22143c36c81bf13991b66401854b0db1200e3da854d0a16143c2848ed506c6335c0ca8d5712c6200c13f8285022e4ac447f807318aa23bca168cd70a9624ac26c919d2b5a24b23dac0e31aae12640718cd70e1706fc38546578bf6195a31cc8bd0bf1121e1fe92368347069c65d81a2860f0d1c18340e384fe0a1469780e3003223cc13f828501c634bc00c9341183e0dec06f89a518de342c1ac91a1030618e4a9f80fb0e06312426781bb05ce26ac4df89f913da1a5c3f386770cf20acc24389e68c7309fc14280e326820dec6978019183e037c1ac93650306152c37a8319099e06ec35089bf2a1227b218cc9a518de342c26c868729fa0084159811b0e06452466990d681c734bc13f828506f60d642a58d5319560124a7d83192a1a53cc26784d90f6a12642c1852f01c618e49629487054234c218ccd531a5e0d64024827f050a53ec655854b099e136418c86f5291a371424c816702b6160c75e8f3100e60a846628934863332ac1ac80490a961364267827f050a53ec364942128a2441408b88ff0632053c598807312564674698d5ad126934bead98c81224d34566728cd28fcf1f9cafc47b586f60c3468a87b496ff14145bf4d259b6e2c0a68ad4f30df1341603694e28873061c21c42a781be03ea124c2a70491340679d8fe699ff3e5c6cd820b200533b61bf81f10c41339610f80d907f6028c04b4cd3809603ec07e80dd074924ae2b4856b125518ee85a863a890f506c24348038a5e18bc4014ccf8bfa2082470c3b307d1121e2938291054200844c588e1090d330e89f926e997f106c07c41a38346069c8ed930899774c240238fae9923401c7b68d9e935300fc4d44c699b3e55b48034c15ab76467a604ca150412335469f49fb9e3a125483446398c7227ea4d2c3371a69245e06f8383030608641b08023016a383445842d984320d8416c490392da10f44b048ef87062694958857929da31a2142c24f0509184630881908fdb04e448140cd819a1ba2142c1b509320a140dd88ef2b650a160df81b50a96245c3f68285147d2906531863314f927fe0dd898691df4f9c4c44735a24a3c12382c7350e0923a632285c90cd1239eb028498906b2c741278835128212649f381b5037625d242cc859073520d612789410932152c3f6ccd713911f6611a823308451e3e37a898c849f093c3c78b1d0932335c898478f849e25023a8c5752a45093e12787d50f1e32043a847d5837626e207ac65311ce04640d1942d01e91e3e12789488ea3093c0df8b568e0347046a391be8cab23bca2c92c28c0b030470c959c85ef178434b82f711d21fb4360452d85ee4ed2271c697129913763ca878f09ba154a127c1bf0376302465d8c1506fa152c24c89dd133e133c185824f13ee18cc21e85e10caa138c3ea87d913f21d3c384852d0c0a1b0c4d586770e0a29044df424f86fa267c4ee83590306152cb0289f926820e3c4df8cfb06e607a412789ff116a20d44f382a309b219e47d5424f8a1e1b1c4d5821706aa3e34648824f0ea21fd438086d726de09b42fd89e716fe337a65dcc1519034f9c24c4c158932335c4e74c09837606fc4a98c15121e1264b02854b1956302426784d90b06259c0768c550d4225844a6896d0c661a5c84f4c238c662e7260acc2312a5012660a804898ab0df4186959b2875308e24c8c23216e243a611c49906b2308c60a890e984712644b384c51846243c29792c5021a24f44b78deb12ca0d5450e917926dd308e655890e982b14bc9628b6f032d181687086230c0a58325bfc503296d))) (q (ReplayFast.packedGroup 6 0x12459b4a7780922fa253ac049175129ae0248bf094bb01245f949838092260a528c04914a128b60248a2c948f01245234a43809229d2518c049176128be0248bae945701245734a0780922d824f9c04916a527be0248b10937b012458449b580922b424ccc049152d26160248a8492d30124503494b80922a8a494c0491559240e0248ad891df01244da48e780922b22468c049133123260248ab89133012456b44418092110243dc049170521ce0248ac290c30124596483380922d023f5c049164d1f7e02489ee8fbb01245f247d5809229723dfc04914ed1ef60248bfa8f6b01245e447b39d6a3a041028e768f5b002400a88c910e51e5603a806707d91e4e81c82051f391dc6660821118211d661f8875907d91dbe0dc81ad286e28fc21d8a488ecb272c0d989848eb3135c98e472792a606cc49247178dee4d8437a4701977206cc0dc8986869f17ec30a8007069d1bbe005800905b203ba36ec4d50a864f1236cc41f0d8722f413446ad8a8a458463a88488a5b1a5c25f93d70fd614b2353c59f251d195e36586cd00990bd649482f5129519562d285e88aa70c9470f454f8a4a322a135c27d04d5153629091a8881f147404d93d30c060fdc3fd87fd0f1a1c34207936b0319152e03892da8a6f01244f945278a422342288c1c501f9143e1d98cdf0db611fa286cf2d033a3952285c50b145619e4518450b8cf629aa26fc4df211e1ecc82386b32151137e33b86ad0f66426435c904889bb180451f427d809209f226dc0492ae1133e2678acd0cf62a52267c6790cfa2a621c4c77107110afe25f82bf2971131629f817f0d8e1b72261c04917f912f60248ada8933012453c443d80922c52145c2fd039e0a2a214c4bf057e1f7218cc4bf057f45e450e42bd80922db215dcf7d034e0c9470a428980922e3a142cc9b08b1093e300876e81c7012407141d1809254420dfc5ff0bfa2bca0ddc44b097e21820dac0491689038e5ca8aee81a301245ec40af80922eca02fc04912d101465cc8049837e06ec028804900be03446a986a70032038c05789ec81c7037c60f837b0d9e152c37a84ff26ca0ca400f82630baa4572068c50f036a354c068824f01c503466a986a709320a1428789af099e2774a0b87fd0f2a10a44fb87d510661efc15d89bf102a279a02fc9cf0093014402f80d11902126485b831912920af424c852f258a0434640804912ce12f44b28b5709c63422068c051093242dc4a980b31486017c00c8abb09ee1b8c08683190d9e458c36c405f83a2014415e84992222029c29792c519020a1438081c700be0df4907835d0762012432a90b705121b3c66f83b30c0e0fb441680d0857b3204ad942899902126485b8941127a258443d896c83a3254c24c90b71486093c02886cf165214446ab8bad0dde510c5d388150aa5017e038807525850146028805f0cae12646a09605139d017e473805180a21b0c32b8d41139e27b44fb81b52bfa006460289af019635044ee843d0c66226426784dd0fbe28ba028c0510cae014426185531a82273c4fb835f036a1314afe89dd03a2017c2148ed50a4e0c4c8d041d18e2e0a1202fcd4113ee1ef438484c50d2e14b44cf40518a6e130c2a9896f121e25b48829421021a12642628135216e029c18c893d12920d344b084e30f6a0c0c137850b12ca10a40e384db09be01441df82bd0f4e1eb43c987590e4e1d943f1828902f20afc296959103a2017a285c4c50f7a1c242968934898723bc26180af11cd130e47785370986142c32b84991a823b540da95fd13ba1c2c293450b8a161534286854f12de581c4a9896d12ba2594882836b235e31640da892516ae50ec4b08941019618cc26e87df137923be3618d0d0f7f445c4f646c3921e254c4b380492b65154e5bc894d190226fa261c4c30aa6195e5dc8c8113f1154e24c8d41139e27dc1af84c5133e0c2c2f089dd087a10a43df87bd0fb61c2436186770cae32c2261c96f121e254c48184c3129232e414244c389865084086896d0a6e154c47787bf12ca1f6c24c81b5124a2d5c4b089410c6626f218dc21906c20c6c65282409afb4b6c1f44d7b816a442a489c6c91225239e4a988e712dd343624c8c81016644145dc4b5786ba343236ccba70db22d5a1a7c21906fe347420f827984320dfc68e90f703e609e422f8242857722d44f689ab28861d4c4df812f027a0d3c2fd82bb133d355e0578d568e030df4297835d22224b141d8870081eb1bbc07a4d4d95be18cc56347b58d2e4f5c3f587b49a8b040c0954d438412109269fc80313d92be6033814a832747bc99e81928ea70df43a94a4b864e57d2513c1e91e8927fe48b90ae93931a5c5bc4917821e044c4e24527837e06ec4fc84990a4e1f5421e81bb050a273c1af83b311164fac7a984e71355222e31192f68fab02bc0dd89f68e2f126448b83188e17037c40e40af815e1c2c24c81b5037e06ec38b850f01c64f9c66b8a2681c712642a589c912ee038c14247178e2e4f9ca118a4a8e2f152c4ff960513911c2e24c80af049e166418c8d3f0fa902be57c8c270932122c0da81bf015e4f9c526849927ce2e9c07ac781064a1b8c05980f4815f06d4afe81bb15f2126438b80af01be20744df40af95f206ec38b870b184e13144df89e709320ecc13f8833116a0df41a8850f103a035c44580af01e2) (q (ReplayFast.packedGroup 6 0xe9407e4437931a228217bca0f15f6035c616805b2c3210d49ac864701da10dc3b482f702762254025879109ca1d223c8cafb01ae012c06d8c2d0a42309444383a5076e24dc210926f07f220b41f644e58c66191c315891f2112372421d817117822afc4eb8bcd09ca2c0a3b4c43726b2191c0768a0f15f6035c616805b2c3210d409e8ca909aa012c290862b0e9218cc48f909b02e637223a4cbd1158e2c1c4ee8bdf061613961a994f085ef10dc9ac864701da283cb0c812f185a10d417b8c2509c90bde21b93590c8e03b45079619025e30b421a82f709cb139431986470c561a8448f9089201a10ec46144e597a2133427242f795f6586406d814f26b2191c076812f086a1514290854d09761d2431982f70ef11d26082837d199243645bf8359071a2a447e044e1a87a119602380fc886f4d6432380ed141e2bec06b9619025e30b402d837d086a15141ad838f05ce10dc654855b0976138405a80fd009604ec27286330d421d245fb89ed17c6119456a4749a0261a5c4018b931712119455244e597aa0bde56382f7170913860c1837d06b6586457d80db071e32a461d92e10a8a156caa38a0f01ae0ff427081c5106e04ec86c8313000a22ac65082b289c303f402583e321b2202c455443786fa0d6c1c782e72a8e191c5078afb01ae30b402d96190a42155c21b8c190096020c09e84e509c2399c8a28c1d19ed1386122931d09c113965e08abf13ae11945e644e180f213342638be2886f551c2ab852109e20df41ad838f141e2bec06d961926b2060c07e81c5015a20dc082813d02760d0ca1e831325e608ccaf58f48886b283c48986c70e92016c9ac84350ed2138421b8515165e26bc59283f7118205f4a2187f314162cfa270cb3905f22a3c4d784658bc233f221ac437086a1d2402d9359022226ba21bd359167110d69ac8b350e92016c9ac89af0a42244c9ac864726da19e421a87f90f4234bc6548778886b244c1ab85150a9a12ec3a48afb01965864097936d0cf21fcc3fc87fd0f221c943d0870d1a5e1194a54818d09ca138404c8435086e284c17c8cfd02f2016495c4a1395f6035cb0c93590dba2c8409d8a2892271d24616935916911d269ac8a130e9228ec9ac8a528e931d2452a944308b64d641de8913164a2d2440a8b1c92270ef429285450d92508c5e28913220a42b462a4a55a6b22cfa3a4c7490ed34d6459a474994aa0ffc1fb843b0a264d64323853d089628ec0dc89af0e924e7c36785fd0ed218ac6834749947629540dc848b0e92005447c80db1efa50b407d4749a6b22d244d7852328424e7c88288f1021a2b8c04c87491639295651d8545156a069c52a9160956b4d641928b2f0f02294a52ad3590c8e28ec5978c250dee33c4529c1b9135d28ee9ac8b28942715143498b3888c719e428a846293ab1f7c62688ee93a7073c15e49a7926e33da4d0ccdf09ee1a4a4a8c6570a0d24de2b494d88c7744f431d491f9a4a23ce48f860111e5247e8848bca903326842ff89d48acb435450985ff14a90ea62b28a528657269c88a89d283a724dc497805e82a704cc09a8a3a824b0614195818103060dec092869b01ba074c018838f0086011c603814b18c652c418682cf07520754279944c824b0cac1bd838f000e17ec19e832b103233bcb018243183254640a9806d00de04941508c06824b580c05d80070bf60cf41958243030a06042809521024a0ea446581d518c5206600385fb065620644978ab5000e17ec8818936903306040c1891e875325441d48818956b1bcc9b24a9f8062054c5614a01953e2ad43748a0095870cf419580070bf6090ca38481992a22bf491d8c0e88db0cec00282aa85d738dc0ce8ef880b7206402d805e84df0bac137867f26e9016e236805a955b3a3c0b38d96906b2b0c556881510692bfe150819294b31a846d7487b9b3a056c77e4877857a130c7b384bc80b7206402d805e8c3336f40ad8f20832f18640b881691ab1016e0cb887700b64b0a43bc05b294e13ac43b467395fe21ea02dca5901be036c339881909b22e2c02d419786fa0d7459b8191032e13aca5381a7123606c259bc8f912b60df405583a30162027c2c38b3704ee088c2bd85730d3a2ed202dceb306fa4f9c40c835d03a21a84841805b01560e8c04f8b3725e6088c7b1900d0ad615cc84f83c3227244a482f8fad20e61014564c42d1591016e0c881972292016a59bc37d06ba060459b94a7034e0414008834309e24b1259bc37d06ba13ac27c873f25892cce1ad9312965b19eca024b27801e1bfa591c42f08852c561b0834311f632940568b1483d31fac0f48a96962b0c9ca304b11816a186c21145f78d920d9465983810a8a060c291857b0ae617c42fb869d2bc253f428390c908b2188400a81fa819b13545db8bed17ba30b406689e1835a29f2066cc2d14fa27dc5fa8cdd06f60de45a380cd1721012602489e096130124aa04aff80922cca579c0492995003e024800e95df01245ac483d809220f2573c04926612b6e0248b6895b301245b54ad78092556a568c04915fd0bce02482f2959b0124a4d4ac980924baa511c04914452b0e0248b42888701242214ab980922fe24f8c04913e111260248448888f01242234aad80922c8a551c04916992a660248b7c952f01245bb4a678092299a54ac049170d2a160248ba094f3) (ReplayFast.packedGroup 6 0x73c3018ee111fe3b7218fc2e7268214dc6d993e709320af425e843d0f6a19ec29d8351039e180c28c8c0d07561fcc18e93bc803f4d041bf932d072e4684952835f003e26ac18f85370de627dc4dc8c4d133d0c7e4f889b70de60c7c4fa401fa3420d7c1cb8a83003e0b7e26186f317fd007e54188db10aa4684194936301960dfc19382df025e007c1a28397254a2a2c24c867b21be1fcc3fc90bd0eb62af418e8942957b14ec0cf4943897a250c21e4a8b8de62f7456f8b1714fa073c18085410cf6437c3f987f9217a1d6c9ed819e95132b1c6268b0695074d0442a92a523420d7c194801f11b60c7c0d68a2d941a313450f431f96322b840e7831e91b74d0442a91a10652007c464c1ad146521561cb837f265a4d048d0832706be0d6c16e82df03e6097c42a8ce511922a0c46d4985930a28b2541c59d103a03ec07c803b174a000c13e8039039e26160d688ee91b720744b548999132236c4b548c98de6148407d90f321e23b5c31d868b07c6137a42ad1a106b60d7c5a488c90de621545ab91a106be0d6c46486f3123d2346468898515122af24c2c5ff0bfa2a0a468cbcb150e180c56e485595be2a2c1bf932d133e2afc5708855158d23261bf91a106b60d7c9968b4716b2240c4c288d11192226442a887296b346841ad835f168e2d245688b56968f46841af835b16920dfc19382dd04be191c32e8b47097a2d5e1858fbe968f2d1c9a0859d01f60c2c2228fbd1c5a457c41e83dd1f6d2d4e1bf93a6969b095c9514b498cb618aa5a3c903130a180c4644b4586fe310259dc407167647ea5a1c033080e2d061d68b3ba56a112259cc5ed0d0619124ffc5cd2865253e4a781b91215245e4ff891713612cbe7dc81691d110ae65b8810f05712ca60dc8952952f251c7674a798d1a04a42c889471d41058e0b18f13204605846da416394f23c040b18da094f305940bb8d64803b1b9c88d801d1b0928c64f98a31150a205454b4835811a00923b4c83514f1182e0888a0686df1b1c26142818c3a182a10bc36f042e0a046ec46fb8df62ca21b6c8db001e191c37d8b2906da10f45978769135d0db646d80af157613dc4898225037214dc59c88db1226256c1b64b398a2a146453b87b50166458a597c8db015d244e00784c291b7003c2618b2f00b614dc323891301be006459c80d1057a089442a87b501f61d5446d84bc90ab147404d885489ff037c27f8c1e9673191c21e800f228d2cde74681671b292cbe32386cf0dea191c594c0ed16124052590cf031b46058c8164a538be6109251fc053144710bc9328b2293831f545118633148526be0dc8536910322045a4497f935e2f2a4bec50b03662d523b2ca53037217843b24929925225f40dc8a3e8edf1dbc3b2897f087625f40d989c0919b23345db4b1d92e2272c58e8d6d02be370258ec15b02e63b6410182111dd23c9c2d18ca2961b2c0c4e5c9ad036623344e54b03960605d40ae8f2a960740f40af8f088e3b1c7408092cf2b6d2b8e24192e511391ece27692ac8f271ecc0b581690f263d923d9c7b302ea39d255cc31715712b0e51d8a6a953b0c2454e4ab9856a0e8246bc36111ad2ad615982710629282e1b78a0a910b22148144aa5891a123c79a4a9188ee57aa535c9cf14ab06b45264a538bc2272a51dc1b303722622206c40d15a9272e51d89ca949f1d9451dc1b9035a2922517ca3512f306e44bc4a29835a26ea494c1b3125128763588131149d284e0dc8d3e85570c541554929835a2702460c9290372234242ac5fd10aa2302505c5151979278e62b958b07e10e261c48be0935f2cbc3198bbc919b308c5944833921a3df2277c4ef25911f8e27792b68fbb1484a8b93c48f430b5c9fb475f881210146f6470593960d1c4f443bf835a27dc0d6875f03660efc3d08707172204c44b6835926ca1f745358ad316764e7c5e98779161a1c141bb47dd995606b43af81b3077e1e844b6835926ca1f7429287bc8fbb2f2c8878c0b01324f540078a0b10661f7456889ef0a32085c8f247a1939628bc5d5852527a91d7e0d6896d077e26bc4fb88cd17e919b64f1867913e90efe4b681b3035a2f2c1df89af176e19b44fb8cab17d919b637884c117fe27dc9b0939f021a28743d087f927a62c5a1dfc96d036606b43368bed077e282c3368561019a2ffa336ccab13ed0efe5e585190d8e14fc0d981ad02fe0efc4e58a2f0a9e04345cd83f70cf213a21dfcbcb0e0e2e4428c86c70a7e05fc3d483f717b90e260d981ef94fa06e40f7434783de06cc53e42b996e2044c4f141ef92da0d1c1c481ef0702201c4fb41ef92da0e2415c8b9113ee04d417884c717da1a5c1b5896d28a2122c3508387195646bc5b88311121a07bc7858e450ebe52f43f19035205220f43604389870e1bdc1a388d313ed0d1e15c848b070e1f7c3ee800f159a1bfc655865315722dc45c883110cf619b215cc7bd05720e044fb8d17100e2dc46138bfe8573112c5c882b913ee4e7c58b834705e22f7429e8389077d282e0078ab88cdb1a5c829866d20a1272637887068c87148c3214863983e037c1be800f09ff1bd427f8863072926be00786f486db10f4057836d0511244e1c1800f0f1d230e8079573200d22863198b84900727245d647918ac247542ad4769957613ac605436d8bfe0d541b682f127711d26354901089cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e40c093e706ba448c9b093370a4a3acc5e391cd074609dc081918305ca2c641a7855516e6073c40b934a869f18ac0a3855b09f21cfc12a80fb0006073c4e6884b099a3fd2146c4d5195247c429289e5135626dc2668a4084434d641bd932b003e36cc0c6c9f9027f06b453f401f827e06b41109359069e0634110851f027e06241bd932b003e191c16280f901f61a4c26b828d09ea13e427d87cf28aa1e7c313434f84fa29f20c6c22126b209f453e82212682007c09f80dd031a4d640c4828d221628b451943219ffe192c800418da6824d64519813f06ae14742fd86d70ffa1c349a08221021e063404c832086832dc450481cf14350c8626b85610de61a4c27b84f50a3e0dec99580fd22c63c6c738862a851b135c2b0838d0d26150c27d84f909ea268428f9341051a50f407d9521008e022c64380c6851b3c6c078879f051a031a162c0dd1246236a13ec6f304f3135c2b0425f8a46003a01cc27904be007c09f8341272a062418e9341007109e600f813f03120d0418e9341043200e601c818921be261212fc01f071a09f4092813f031208841a0831d26820dfc68e825f059e0b1413283430cb6197420f800511560ee4190425f803e0e3413e812506fe347406c80dd027e06241a0831d0a3a0d5c9a0827904be09940f988790cae179c33185fb00721b5a12fc01f027e08841a0827d024a037406c838d04f2062418e934106fe097c32d865d083e0b940a382770d360f04190c039279a16ca13cc37f04f20d3c12f88a305c909f600f813f06820dfc1d588db04fa27c4aa2427d803e04fc110834107562d140c4831d26820dfc13e839506524d8c31b803926021cdc2fd86770f0e3354447427da682007c2ce813f04420d041d58b450586236c0c4831d06fe0e34243827d19a100e61ab851d0ffa1c3419087f90eb606244c2896b0072062c596432183120c840c6427d871a16740c480fb063e07f427c90a304f9121e5a2851d06ae0dfc07c80fb01320e940c284510766460c085810d031a1cac3ff93010e6e23642fd867707ce1e1c2d9888f0cc50eae0c4831d26820b3c5eb859d128603ec13ec003035a09f218ec0df063a094440e84ca86831b3c1bf84ff268209b40c4826b11310cf66349339292909ae0c481ad130a09ac521426d8d9e552a135c189189a00e2110c13f03121b3c9a081290d1a08841368ad9067a09ac503433da6821b3c56c868d031204a40888ece863b0dfc06f92c3059e22ca135c10f1d9d088600f813f04da4d043678ad9071a1a340c4812905ce0dfc1108d150e16061413b8341068606b44c2821904d6299a110c13f031208840c2833d024a0c7c5a98dd28443007c367826d0dea4d0409f818902521a3456c831d06820e341bf8221043224ec5a9834304ee07121a0c18918da0c860878984863f061c0928c4884434d0400f826d028e1b3c37a868d071a0dfc1108c3910f20d0c662826504ee179c32d83410d3508869a0801f027e09b40a38189063a1b3c299868d02520dfc19b821f044231241fe825505ca0c7c2438107009621da18fc549193e12745d284ab009603f402383ea863b0e340c180df157623e44f884f918920a3610f8c3884db04fc0eed35926821b3c3468189025207740d68a6c83bb19e40888e92827f007c1739341027e0774379826d13ee0a344cf89b913ce0d44a78428da68209b44dc813f23e20774379826d13ee27b4263899f0cf6313468f89ab0fca1fd4aa491690bf635ec4eb426d827e077437986cf268236cc9f387170c5609b45b8867b063a247c146431da6b23acc8f8870f11b64b8c07d428d8d1a402a136c26d0cf60d4409f81dd0de61b3c00f8717021a4f9c6d9862b26b20b9c9a08a2d123e1b4c3f987f9217a1c943ad828d063a2a242a0831f01f6032c387819f0d1a056c6e5431f803e4f9c3798db30c561c5c99b935905ce4d0403d8c19063e23142a192e311b63acc346909d02be3ce218fc10d09764cfc0bc819d1cb509b609f933701324f9c36781dd0de636cc9a0884b04da1fec3c68b5d0a3220845af426da7ce36cc9a0823196ba4f4c57641dd8e224d044dc9341027e4e540a385610e2226ac27386cf0cf63e1426b868c828f07748f7803f01f904fe09f87110a6d04fe3679409003e1b3c1739341027e1f7c5b88db327ce1f5c33d835115b627bc568862b179645a47c085190ff61a341d5874b1e960c84118413f803e0e343679341027e04bc46d81470a6e06046d987d71d662b64346826d057a12f40e78e2102b605546bf940518321d6c41c954e84db1b3c3468ad905ce0dfc51589bd272e09b41728e39199a18c20a3c12f183e051c0ce8982828f007c09780cb168a0b0c0f988db183e4d041bf8db30fae3acc56c868d063e369436c87d502be051a3eac0cb0bce03ec1ee83e30b66196c0ce827d0faa3dd42198f82863f1a3456c8b8b09b2051e0ce827d1eed04fe00f86cf268223fc18f80cb0a6e04fc0a388db1d662b643468b8b09b23cb20a3cdb326821f5c16782670cba03ec03392e31d662b643468b8b09b23b2c75d89990226239a09fc0cb1506051c09f83a301f12a0e9a086cf11b63acc56c868d1df527c642f901e92870dfc1678147027e098c5eb821f18e6312247fc95b0a6d0c7e18f801e91b7007c9a093fd01ba2d1242ac6cf057a12f421e87b50cf6) (ReplayFast.packedGroup 6 0x155c26a83e7029a042c27e809b04da2dc204dc6a10d1a18ac1d5809b090e381c4ac80c11bae133c468815d1e7108ae07e933703d60a5427386f306f64cac9ac801f06b208ac2aa8557063e09641ddc4d50299096612c80f901b218ac9ac84d500960f9c139918307fa026c16cc3bf14f9026e35083ab0b3a37844ac882b0136141c5e084ab02060444730425981f2037406c862b26b2096487990ed09aa020c47d882b13562c5c4ac848684570d64a7981eb06f64cac27386f30c5603f499b829526b2007c07c831f0f66036406e804b010609cc16c84f90a8623ec350814d04aa096408582a107760f641ef822a877718ac22842d984e61ecc315855b09e223ec12a825905b20eec08584b105421146242847d07ca11444d28ecb150d121635083ab0b3a25644d2815f035a1594539848d1e2d0eee89a814d095e3dbca6493332b3d0b6631583d907be0b6489a8485179627dc03c81ad077512168dc93c102d611fe746864f1d1d0b66139810b05420b62115c47d0b3a46e49e08de112b208ac0c6447d979601e4228c3bf14d2130453742d98c560b645e58079077e0eee2668a6885b346e49e08de1031a08ac2668b0a845708ac0af8ef683d74a9410c84e70de60dec995801f0a620c4c16c90170d9a07ac45542d986f6007c10c84e70de614c4952939f052a4cac18992df05b2405c093869b016a213c9f294d5251e301c663429999461c8a14ac451254a4e7c10c835b06f64cac00f851f09ae1a4c3d984f909f60d0c14a8481053218f214ac3b907761f0c14a848288a3135c2288329043e11f407d80fd01ba12148f8943d07760ecc063447da3e2007c9ac837b08a20ca41c7821f029a0c4c967804a88a347c423e837b26b2007c0a68451259e4eac1938f7882a7054c5fa445188a203f407c80d9009511468f8801f26b20534228837b08fa13fca6880f109ae3182228c01f23e24d64228814d259e3452228cd1523e2007c9ac814d09ce11f4379837b265606149d584510676268464e92631196155420b447d8a3e139c379837b265611f46728533007a5274012811b0206268464e83b309ae11fa299c4d70a6516768068549a026192c7f7453388fa03ec06e80fd074a040c08d837b0a3e139c379932b1342472464e847e88fb14cc1bd932b09ce1bcc28f801f01f247c407e8cc30d4200f434d811b0206135c189854908fa0f9426f454988fe54ac1f4453386f6007c02184ff1d66031c06c94d089ff0dec06e95f304c632ac9fe932c89cf0dec00f8436899704cc09a8a38895728743588b7a890f40340d685648757191c3508d3f1356403488a8818869f142c0d6867b060319f44f2426b9cda056c6ae423182b635620eec56d2c41063696e8f56807304a4632401f86f600e40ee9175254a0634135823126564d6400f9341028e0d3c1a883010cf627d40d68a7a86a31d4490f430195be0c047b581cf162d0d3e0a3917523e21a34136c26d058e2b7c1808f6b035a0d02163c67b0cfa2faa136c9ab133619b431a41dd8072007c1bd82d103ba0d6c46a90f717ae478c87881250f8907761738039031a09ac118837b26564d6400f869503ba26ac58c867b27f212ec2b086f3035a286a0eec03905ce09ac118801f0d2a09b433d82c70de607742b084bb27f2267a163c039031a09ac9ac827d93c227da136c231268200e40c68147003e0b4c135837b26562b840e78bff0de609f4771812902aa39ea0eed3410072051c00f82d10de609b20c6c1dd04d600e41bd932b26b206320eec26b046200e49ac801f0d2a0d4433d81dd058e21a43f287f521be32644eb42c7933e06b450641dd846219ec323803906f64cac00f934103ba4a9436e91e30955077632380390a4208c433d835104d60dec995801f26820b9c16882c7078204942438723069e0eac8f881dd13ce53c44cf434f8c8e0d3a255c3ab069f172c3a88937069d0eae32383aa890f0dec2e891e321e243cc9ea8657071a1c821e0c26315d6099a1d5d21f0d3a15b469385e9069f46e418ed00305bf193480842c5821e15ba135c23106f600e4995801f0d2a338c9f3932d1b660b9c13582c506a24b3416f85430cf6247c8b487f90e121af42f08693159d0b7e33d891f22d21fe438486bd0d7e17842638ad4858b36cc01c835d268255e49f38ce304620dec995862b16322b84479891884d700e41bd932d05ce4f9c8918ce304624cac00f869517960b7c1a8867b0a321b543fc87090d7e12ec26388c50a862fd2118d34106f600e49958b7326820b145b8837b00724cac00f869504d64f9c9968db30c56212c17382d31536178411887f91dee1c240af86c084d709ac6b442c584d600e49a08ce313710a3632b872084fb09f401c426d867a15841f38ea484d74d0401c9359119100e609f8039093208860d68536827f00e409f801f06f60c74a9e8159983e44ec45940398072244c00f869526820dec9f3835d265a36ccabc82d3097a10f415e87b510aa14649e9867b0ff21f9c3ad8159280904fe007837b1a5604fc1368912827f12f44899341027e218c489934104d504fe44c89d5135500e69a083030616266200fc01f001e00e4261401f86f64cac00f822117fe0dec995801f027e338c4fc413f803e0dec9959359027d088600f837b26562b841bd932b003e4d6416293410442051c09f8647051a)) (q (ReplayFast.packedGroup 6 0xc5415586d5055d081e11e87b90b5e036410c801908d6222c00793a306d215ac2b9860d113a090c65782a9029a17a42a34011803a16bc11e80dd10be036410c801908d6222c007939f04be0da436481290dde240401280112bb6141c1fe85ef113a0aa4121401d8b5e08f406e885f001e0da40f5821900324e7c12f85550dce03f405681c5003a227c12d820712e100761b4832f04e600722d7c4d7001d08f600784d704790cce4d681330ef108f623585af047a1864114800f2746222c9958332847b08f430cc0a101f908f62d78141019611ac445800f273e4e8c12f822901de4c6c038823d0dd61b5c1bc86f1070e4f5435080ed06260334103870b0c3226b43bc81ad026634fc791470b8e162b0421d8ab68e17280421d8ac68dd7003c9d1846b11160cce9cf83328d372fb40888704866703b434d423d84be11ac1f6861f06660cbc445800f273e4e8c1b480550dd61b9c2aa838501fa1b7c11e870b2bb60acc18b470ba49e0b8234dc76f13961862347c01b002a03ba2d7c46b1116003c12f83690d92060c616854501ae036c07e855f038a02b444a86870d360cbc0d085af0dd608f436f810305660c441d0cb4b074116be12f83690d921b6c12185af0552141c14181030d1e1b56151812d07410aa627e83fd02160aa498a469b8306003c44f810510451a1e19890b321b111ae343846b08ee1b52343c6870dae1a6c07d46d7801e1bc41cb469b8d361b5607e825f06d202d44fe469b801e097c8d486d50dde1b54007868711ca097c8d4939f27460da407e8c6510a61c7434d80ed16191b56007868704be46a49cf93a306d2548436980fd016a47c463282b503621dbc59046d3815a1b4a343c68701f91b4e8a181408d0f097c34390e106d227f4056846b001e015407d87b315c61b4c34d87b902360c42369c0fb0d0e0da423590e1015a097c00787b315c6214c375823d2352015400793a301da4e7c58e446b84be0da437585fb000e1b9c870800f0aaa03f405089fd08d61b7a343c25f06d21a1c23b93b713fa03f2343c25f06d203f405a89fd0d0e0c5c360c8cf001d148e2918fb88d7f1784185904a840f081ca4a46bd9b32080c7ca420798f2081a358ca4902662eaa1c4c38917451a5618589708c272ab42bc864b1b2215fe0b38e888af336640b38e908a8f128c1f645238c9a3f020b2cdb902ca359a191c25f0a46017a131d27724de098a000c44115de1e6c0008322895b0f943be83c2894f3a840b38dac890b19e44af441d8de6139a153c65d25b60fc2128c4e312cd056634681d5099e3a82070c01901c2151402f40e182b2038420a841d0c3600641c190c3034e30f4128885318a105660708415083a060c2a381590bca0f3434a41598c260a9c10440e182b2121407087390345121607083cf003251dc24284ad02b20f342a381830a421354559802707e6229c1da8413094e2542256c0e107b6151c00c93c500bd12160708547070612b20d1d2db293244a2070c48500320e0c35886bd034604b40ac85450a4245844d091eb0d42069c07085791832214c2bf80bf186629e22bfc383034e041c0c1857f032a1a34196827b187a10641fc83ed0bca179c02641a380320e0c02d92a503451af6242801907060c54189805b1866068e12881a28d63121400c8383017202ec63781a2890b00642428d21076e0fac26a805e8d2b121483c8d20890b00ec69042a78cae557a128cd0b18de02fa0acc01900bd04fe1d38244825b0c2c54e40df86ca1bb4096408780ea4b6a00cd3590032021c09f81d10d42037c26c8b8b1ff5037e153815905ce4d641b68087027e11f400c80df0f7a0744128805b0706430c27a8c1f0e06342c62494e7076612ec465867727f214da0acd359010e04fc1c1838f06521212043c01901be307c0ac8c6f010d05669ac895b135e4d6405740d38a6e06e4057408781f6307c033801926b20db43de800f0df22b3450a9129010e161c18a81d12a01021e00c8c1f01be0e0c12580871a16087c1318159059e40dc8298e472056170c06942178bfe085a0ccc363033119b618594f08c6f186c33446359d9e3b443548ec28c2304cc0988aa08c1707cc97988788093012430588ee889b29140d689c68687209c1334023859e01cc011923082a32ca4487402382a2008c90c94ee82a3008c167807303da45740a88cb709d613e427d85430a8e51b4a349137226a4a6c1898315001e006c2b4837b06b24b1496f834326660954acf9593076631220a8c2cf00e6041c0a48023089a45742b481ed02a24864712929b06e23ea467283c28b6741fc0b98dba8a67006c1b185832bba1842298c0fb00bd008e93b921907e248641678073285a4f7c0f6814d2a3a533c3fb802326b20fa41b6800f0f7a198c65f868289ff021403583e885330d6ca9a92f50b3e0a62264c27106f2216225fc0fd01f6028498d44b186b21322255c6ed177d0b1e1638b70890f217c58a448586f6268a071c0e3154511f61d584c2812b02541a142ef849607dc17744518a8e036c9a943ab801e017a18fc131051109b619b91d084b30e0465981a70276358a115c679097e4fe204dc29506f64cac273822b0d1a07ac37980fd266e4d6400f808301f20c7c0a3831302521a6c1c783270652026c3d9810b029a150c65b82651dae43cc87684de813704a4189868d0aaa) (q (ReplayFast.packedGroup 6 0x3d5c0e58f4f0b1e084c7a985b90bc61aa40c6864f25ad11e60b68f5107ba14c2109c16d1ea20f746ba86df1eae205c64193a904263d34298925718ae3d4c625863125ba1ef43338663071a1b8437c416d83963d3c7a986df078a0fb40b6800309a6171423c8dd48dff10b400045c58dbe3d5c59d86df0bc23d5a269cf5303963d3c36f83c507da05b40018f570b7626d42698dd523f611d43bb8647031a19046258f452436022434b8f5e89a705b40e586df078a0fb4001847981e2017a0b6c1cb0dbe0f141f68f571e9e3d4c23c8e1300be05b496e883c82db072c36f83c507da122c7a78f531eae11e4709805d257237540b687850f3a10bc40b8c83001e20f422186470c9e0ffc37f8f611eb22d24733823f0f3e171223cc48b0dbe3d5c2dd8c191baa47ec95c877700c645b47a283c7189610b47ad41cb87c635d40e583e31aea0f547a880590dbe3d5c2dd84790916134c1e587890e8a1c643f287e71aea016436f8c4b1e8a4ea4473921b056e0c4c1d589030cf23d74152926d1ce51f9e7a98e1300be20f407b864f1a1e3d623f2c3e31aea0f547a880590dbe3d5c2dd848b07961e143ce8f5325ba3d6c216844688f30f8c6ba84d908f2059c73947e190623d7236fc0a507ce35d2052c0a51ea5072e0b88f4c814b02946ea83db1ea20f847a7840703961b7c8bb85e91eb616d42168c5f0eff461c22146df814a37541f08f4f039616242cf8b431eb2192c8788f5a814b0f6c7a887e109ae072c1f08f4f1906056c0b881671da63d3473980ff2432214c02191c11e8a384c064920b0b8e28fc1ff84051eb21dfc97480a50aea399c8c586430aaa1b7a3f0c07b0f8a017a0e5c3db1ea20f847a786470e421f847ac85bf03951f8632387211eb219647ad87df885a111c8c38c5e8fab0b2c91f47c59aea03ec07e816702b639cc4298ed28dff003c37f8f608f47044418c440386aa073c17f81130cfe1e8c201424d9dca3be41268e088f87219c3e19023092a41023e1c48f11091ee63dc8f2f02b6370a3dcc17302be35c227fc4ff07e51eb68838edb08491ea64c592d5035e1d72255c4d5095512fe67384be8f3722dc140431986324dba3c3cc570f2e339c1f646ef86ae0d544d5409d8ba20272369c3571771186629f86ee8acb18642b245238a463ef2356c6d32add098e89f82628a67005429944c9861a13222fbc5f70755074e2fd81d2823f047c356477d86ce1eb239cc519199d1c860178ae68d4f196435346558b9e19521b9d5c106e51c768f5800e8e2f0c8c3f04711a742003a06fc0df075511b6196846c85ef0bdc1b646438c860eaa21ac43506d91c3e44d800e8e1b3384007470b86465782377c17f0f511b7e31186de8dd7195c49846e78cae238a36ac525222600f43f7469b82821a3c09340d981b22c82343cfb91f7e193c7de463387561be230fc8a9091e123477e4619954a3c9c24a90988b5f3bbc45484911fc1159678a906d092241d211ec23d12d914a6866850689033fcc0ba8fbc875315941d4446b8cc60da64b68321a3720da4190443f8ac632a21d0cd911b2a19346cc4369a3721934327900880ef176c03b854322510aa64298c6484bf0c2421f423d92c218cc4a0417780ce50b48b2814a81e7276c1fe809301e50596a418dd0819b03340b9815f1ad90336795815b1b810046235800f00224e7c9d183690d9203340b28177043214a42fd800704be1b6c154863d07ca08f2154c5af0199097e15480cc82ef003c06684d7001e4e8c076816508d64e7c12f91a902ed09660e2890d01f1059600780cd0de209e2066c01104be003c1b480cd185a1bc402a8a370dae4cac9ea839909ea0cbc19883790482053404081c5191e042a066c46b0022003c9cf93a304be0da436480cd2352156c27d854302ca08643dd876f0d2a3f948e2815f25c63c0a0b2c165001e033412f91a908d64e7c9d181778ede272c7f54165801e4e8c008846b21e23c34066825f0ab6150c9cf8ed702ca541c6be4165801e097c8d4855b0a8605da066c46b019a003c00893a306d21b249cf808301020f9c42f823d01da0e840b285450902096429143a1874215142408fbd04b304b412c82b489030c5c12c8314874303b43b789cb210d08f600c82190f761dbc4b8869502871d9481740cd89020e84007939f2746050c11e8a4f070e1b5c99580cd0c1b0de4189423d801e30b4103c2070e09050e235823d0022003c9cf93a304be0da4364854327aa28dc36d8a4f0286036c0788245048e00fc3438890847b003c12f823d235201549cf93a3149d08f60078055273e4e8c26a823d0e09151e0e290708903003c9d1939f04be46a42b086f1149d11ae008800f18e20f8c44543a1801e135c1d043bb812603e21d0c25f001e4e8c9cf82a90de246a452742a984f2003a11ec00f2746081e0dc8bb682ef003c9cf93a304be222c2b087b30de2120411e84cd02ee1a6c0888207133d08f65f68acf040f17843b78fe682ef3ad40b2c76512e1058672f817702c23bca06cc16502ee3ff2008c01104be11ac1f9861f001e4e8c06c85cd0bd1036623583eb0023004407d401d8bb636fa008d0c1002208f406e80d9001e07ac00c80250f72007418883bb0741007611e80dd01b200943dc8011003a217c007836903d6086400c846b1116097c36488fb120209841038c55029a) (ReplayFast.packedGroup 6 0x640078c1b2b1a016c4898d4709b60dcc1878a310ed20bbc2b38aa30cfe2a520d2d39f06ce33e435a805b05ea1ca429281950a8a069418a8d8b02e63eec26a86bb8d421ae61288fc48d6b4e7c49a466b80b60c520d2cc1918020692306ce5102be383a256cf1702be41ba1a6d06110ea421217ec66306421ef213cc303136109be57d81a9113a1bda127cd6102aa3542091c67b105d02fe2928c0b017e191c1278217221e02641378b0f024632ac5e18bd517ee2f8c21d83f726e509be29292c5181624bc02a86d70b4e18a42bd92430d81048e2928217258a043405f82f7049e2f0c5ea8b6714e61804091834d167e0a54387801f17c62fdc1378b8c842f085c5d6424f842e508c9f38bb919ae02fc2928c0b049d085e0d9821684df144c13740bf84f22fd429280bf05fa2eb43798871029a3bfa17ec2fd04f212b205fc52505fa322c8ad809f022e171408e827917ea04bc41980bf095b4d045d640bf895a45d437982a1009603ec0379495017d12b6522813116e90bf613c8bf5175a45d4379835d0c1a0e5213cc27917e90bee333854b07d90bc62d184ac849f2bd45a88c4d1555085e13c852518162fd45878a73086a006410b8b671a2e335c8ad8b8d17860264178824e842f09e45fa852518162c3c17d8dd9042e1db45fb8747220a508c04c86b484f306240d98a7300321c346898bf704f22f8c28a83090cd509e613c89ed03660bf407a8a7285fb32acac686ed14e62c3c5e18bf716ce006417e8ae5167d1ade538801916791ad659f8d391785113622681b30372260226ec9290c0226ac0dc81ad09b919c655a83168cdf419c204905a8bdb441431545e3955e06cc50445c58a4a23c22dec1b9141625d22dcc3b309ae1f722d0cf191e56123479e458f87a649dc16e458d91064202180c301136d162e5dc8aa70c062a02298cbcb17b6180c58244dd942213745244095812a141a269c91702522d54750405780ae2fd2250cd0b18de031a195c545070245840d3813b110d06fe19589ab0c02206205bcbb9037e02dc57b42318462059c0aa8d6a846308c473440b78bfe02dc5e5449194da06b40d989c4855303c4154448f89d613b48d584ae88f329d43d18a8488eb0fec0e4431f86da0c7c24c40498d1a01240948eba88b70b6c07d444786f608641ad91b52a0a0494ab790e50482237c9cc43c7864a492a176c42d085e390a0e7c1cf00a50b8e2bd8edb1c190a761bf8219293904fe09f842282b304a40ac416d89ae351a06ac2ed13f612442468f10819f033c06a8491092a392206ac7c11c15033e7258e57091e384205fc6111409027615e867b0985022614e864280ff087c10c80be80af1a5c5c84053806635d401481731ea900ce0148f5500a6015c01983e51eae00a47aa86b50d5e3d749178f5e80af00a4935403380523d5401983df1eae1ad47ae86af1ebe1aec7a6929501a900ce7a780331ea600a47aa8f5107d201fc02b8f5b085a0f1c3c1911901123d74355961d1ebe3d843a68f5881133d4401483e900fe00cc7a980571eb610b41e387850f3a168404486470c96455c7b08f590ae61b6c31283ff088502262238f5280af3d4401483e900fe3d3c0198f531eaa4bd47ac80571eba1ae4355961d1e9a3d7c3bb928d22da465c7a240578052015c1f4407f80523d542e185bf0b8e3d7c7ad8f45251a3d3435c8f5d00af494c7b0405382d639ca019c029098e3d52014c6df1eae00cc2f080891aea05b426b86df1eae3d4c019864f1eb2014c1f68d0f1baa00a47b08f510b76063432380cf1c261cec7af86710e823d12029cf53011235d40b686df0066063426a83d502b63b4c3ca92da806702246ba816d09aa3d4c36f8f570066384c029883d1ea20f547a7858f005e49dc6ba86df1eae3d149d485bd0fa500ce019807f1ea100ce36f8f570112015c9d48c4b006642848a08f5b1aea1f7c7a9407f81121b7c02b93a902da135493b4057811235d40b684d500ae3d1403f8f5124f6056c769407f813a375402b8f45011235d40b684d71ea61b7c7ab83c500b20fb46878f590b16480c03f409d80ae3d140448d751ea61b7c7ab8b3b1e9e0f547a8930700ff312c7ad4057811235d47a986df1eae16f402b845b1baa00a423a807f1e9e1c5417183d50f3a1f447a884490bc64c1c204858d0e823d6c7ac8f5d1ebe17b404e445b811235d402b86df1eae16f422d8f5107aa1edc7a7445b8116022436f8d751eae16f4019816d09ae0f141f68d0f1eb2162c2f187cb0c821c7c90d824b056e0c543e283af81d603a40369618811305b426a8f530dbe3d5c1f183dd00063d3c7a885bb075e022423a8c191ba902261d7816d09aa000c1ee8f5107c63d3c7a986df1eae191c0c6864f1ec23d647a98c19189637547a291fb011219bc3f043af8dbe3d5c0b684d500060f8c7a78f5318323754109c5e1167500ce0b684d51ea61b7c7ab821307c60f740018f4f1ea200cc0608c191896375496e8f5b080e1bfa019c6df1eae084c1ee8f510b760f8c7a7816d09aa000c7a68f53183237540198475187e063435b92d684273d340b88d74839710b4577416d83963d3c0b68f5107ba35d401786df1eae163c10987cd22320ebc22d83dd1aea056c76984a309b1084e23c821302da3d4436f8f5703963d3c2c78f5309a63d7c250854b25ba519c7ad44d38dbe)))) (q (q (ReplayFast.packedGroup 6 0x66c1f7821b046a12e4407804917163b2a1fac19b07de086c0f4805f046a12e440788b504b242ec1ac837d0306136408d83f507c611dc07e88bf1af10fd602f81e9046a066c1f7821b0972203c00781d10d4242ec1be818307ea034e45f80d287eb017c1b68fef1fa6379459d9004846b0fbc0cd805f046e03f4041805f06da1ef41f7819b046e03f411a81e906fa263432d865f0436003c024880f0d422e2c76583dd07c60fa42ee84d908e6117a1f7c1e906fa42ec0c188df01a5066e0cd80d285fb10142048dee8337017c0f490bb06fa00640c188df033603e407e8cd90ad64cca0cdc05f003206bc8698f6305f9034e0f4837d00be2634007804906da1ef445a80190336014c1f78753180a04f448683c907ea03f49d4885b09ca2dbc32f8aad07ee101439080d3290221821fbcf89040636321fac05f01ae012a1f7c1e906fa017c4c6836d0f7a003c02480190d4207447cc8fef040a080c8028d9d07be19747f09013085a19ca179c05f003206d20f4c0a71182029c29b81b9001e0c54179805f06da1ef400c81e907ea18cc47a83ee87eb003c02f801903d20bcc18a879707df18cc7d143bd8f2e0ef21e4c04108c90ef68928ce707e10ec6007837d062643aa0b9c17318b90dbe8da880917ad0d8e97883b123810d163bf83c8864f024c045875c861f02cc31781c885eb16a478642c588aa304a15dd2010f3505f60be896d06ae2594147c66d126905f60c4895d00be1bcc0be828306fa24444c6893d0b22251c2b74283835a24920bec05f0de605f44929357029a259c263805f129a1a8426b87ec82fb017c28f887082db231cb0c410f87ce1582069ca51001e2a6204ed3d30f69012600c8cfa801f017c00780490ca6034a007c00f2682510c02486530a6e05b417384bd0506244c15e83570a3a05f41b7810f14ba1ed404e80d1098e0fdc3ba93f90a7a048c3f987f90f5e1c943ad8493051e08440bc4283801e4d0447c80490ca614dc40e80d705062434372858704ee13dc9d5810d057603f404c89130a3a204439587ff013a1cda15dc0f122c50a0e0068af082db0064007934111f201243298537070243ac1c7832712260a0c40e80d702da314a141c2bd087a1ed404e82c4809301243de836d00bd012615d80a705061b3ca21804885770a0c05385372682510c1ab81b908f10a0e02f870d0985069637687110c2e47ac33483e11f5d06561c088f9103a208c06b816d82762bc2090c4d70312508c07a93e7016603f41f191e90bf604845d381b314d90486588816d0eba048427783450a6a1bcc3c089ce82db14dc66b84c318b60af2090c0fd01061d741fa83fb09de1bcc0908bb913f206cc07a8a7e824319e4262831926de04343fc86e30e1226244068895137d012656c84d91716012208fc54b13fe49ba08ec0fb1a1e0bea067c3e52b463c3204ac0950a51030e02f933701324d84090895d12ca258428980c30de61bc44b6896f0e7217f433c89548187017c4ae896126c204844b2851307ee016c49285250e0e253409893d512ce0534350825118fa186205cd097019d029e06180a70172335c02f40b9814e030c05c90b707dd038630f85ae8173017c053c0c301ea42dc2a2852f07fe016c0c0867f01720ec499a8cf9032a029c42486ff109a03842c18cab0a6646a44698315023a1064209898b09aa116414195de823b0cbc3c3811d1efa01c41f692c7182a04b402985b71f7e165c08f411d86e204b435d40e1818614bc8d480b901ea06541d89335014e21340708f7d02da03a2070c4d7238102e606180f50cfe1514297805b064a0ca419681a906d60d8ca3e81a7023a02e462c818f19ea554409e857d08260c3c13183ed01c204b4a958d3d128e129a08fcf8718ee3ed458f8d8a823b0d8c06192bb064a15140d380ff023e0dac0d4832901ea19fc85b852f11a61b7435a40f581661e0407a86e301fa0c94317803d1091030e06182f4822f517c45d81f6818711c42a78117023a030c1de890d106605dc07d40c38a6219fc238854f023a345c1b193350a4a06040d282bb1c2a030c598871522c2023c19a849c8a6311c468b866a89b714c45e78c5b17b511c626d84708dff149419a832d10920652238c1a505ea11c437f85251c2a063c33f805b09a30c5c2754471834a0bd415d867f0a4a151402d81a915d233e40ca8e1d2a065774187814f178e134438a42bb8a4a151415d411fa29e11c408f47158e2a3eec0b98d8a8e2b05c40ba8d928dff0bd488985450a4a441426d805b23524cfc18b8693056a1b7e4a38fc28d6b108c21083f9105a483c66183ec8cff19fc0338c0128ee444a33fc5451efa069c032832528f1136e17a852509b633e499a81950cfe30644218f7c8cff016c17a84db19f20c3c2928195266a03ec429852b0acf362c0ad8eec8a5705c40ae8d6089b70bd402d83250352208c26d81a901ae0c944118653112a04ec05586d501f9136e18784db01fa063c275c4eb02e205a46a844eb9b16059c74144db9832210c88942f5834a017c17a836307df0bbc0a3805285eb069417a805f0f02006400784c3087a12f40da87b5060a2b921b9c52b235e23aa177c43d13a612f20d2c1a505dd0bd602d80ae85df017c02d958d1836302c058810d09d614241f784db178e0bd448982ef1332252c69888e685eb246c37242ef87de) (q (ReplayFast.packedGroup 6 0xe0409d8c948f0b006c04f86d48e37059c0aa8d6e82f73c9438d817a8777276c1dd942e8d5b1ab42a3477f8c9a3f423becf1f02aa3aba3bac2c705723ac23b6c4b9071a397431545ed8a7617b223ec1b9121d108623884230842197c27b847c8ed30ea40d980b6895f139424986f907d214a47b784ae8da314543684639809a107c31c475da38e193432590948d6738fc72786b31c991d667c982031b2d1d4e224874fa56a30d23a6c471030e438a2cdcca10b360c8c23e474b9f6253ba3a2c31d1fd91d0651291a0864f00441b294de801f0c9c007416d82da003a087c10f001d0cae195800e84df09bc007473da23a003a2dcc5b9001d085e10b800e817f02fc00740f581ea003a2e2c5c5001d06560ca800e8243048400741a5834a003a39bc7a9001d12ae255800e8e67304c0074731a5b2003a1d7c3af001d1cb639e800e80ef01dc00746dd8dba003a20ec41d001d1b5636a800e82ef05dc007472ba5aa003a394c8fd001d07ae0f5800e8137026c0074295852a003a392cc2d001d1c7e9ea800e8e33231400747159342003a386c833001d1bfe3ee800e887f10fc00746fb9036003a277c4ef001d1be63d9800e8deb1f8c00746f3941e003a378c791001d1bb64e4800e8d9f208c007454f8a9e003a2a6c54d001d149e293800e8d9b28dc00746bb9222003a35acd3b001d1a4e674800e8cff2354007467399ea003a336cce3001d19ae469800e8abb157400746538f56003a328c895001d18f644e800e8c674f14007461f9952003a30ccc47001d185e31e800e8c0730a400745ff920a003a2dfc807001d16be41b800e8b2f309400745879526003a156c2ad001d15f69b0800e8ac75864007405580aa003a2b0d32b001d157e57d800e8ab721c40074559925e003a2abd3a3001d155699b800e8a8b45840074543a3c2003a29dd39f001d14de7be800e8a6b45d40074533a226003a298d2a7001d14be8f8800e8a53158c00741a98352003a292d1a9001d14868f5800e8a3f1a4c007451d8eba003a272c543001d13662aa800e89af135c00744d58a3e003a262c6ed001d130e2a2800e897b1bcc00744b98de2003a253c561001d12662af800e8927156c007447d8ab2003a23cc557001d11de292800e88e31484007446f8f8e004473340f38bde03ca234c5fb000e3a94634803f273209c4010446587ba117e2a580fa88a70ad418b8522887b003c2ea8521006a294c02642c5801e2e94162440984ce02d4897894506fe48c21a2c42d0b7e0d121fac025122a0dc47cf43ef96ae008c7c943b1a0020eae326887c86ef363c6c0836d80c6171c0e14367801e14842e4916b216a18fa1aac00f0a42172431d431f801e03f41f383e50fb90bce007851f1b8d0af65dd800e85130f241f6425381fe1f5402188348443003c021885301fe05dc8f88ca90a4a0322100c6cd0d9253a20dac50708de35120cdce8b1d2a123474340d381a6259a0c8d3af001d048e03592da81c7135400740d389c612a4785405f8eb2003a028cd3d001d01260b98f68801f0eac26180e3001e012402f81230a6e2484ac680510512205453b4051857a0124028819b2682014406993f700920eac37a820081a701241d580d30dea1c1a069c051009203b458480490f7a0eac02f86f5063e3cfa028c05101c5003e0c883ab0092038c696800e80a30dec1d580490f1d003e0da80510a6e003c1d580d304a601243de843d00a214dc00785ff0f621fec3ed82210bc22704328422180a20882129c43d00a2003c1798969009214dc3de87b10fe61d3c129887285e7014429b800f0756034e0d687be80a30eac024805100be4f9c3158ad105e5014621e80d300921ef402f83ab17721fac59385ff201e2c4c444805085e701240768b0920110bbe326901485470d6415942358266131c779422f8be20992100caf31f3503460298c77040208346c040b1818254b4ace40af835e434c3344049824614dc0578289001e1264071805f27ce11f409880d101621fec399804881a3003c24c805f27ce1fe43988049809236cc0688377036902c6057847d0e4a0a24007849902620be456b80e300be4f9c29d823500f608bc058958d2c3629dc08684cd02f108be071805f27ce003c24c8ad7051204c429d82350f6a03443a5843d00920d5430187f3217a0ddc0cf81b501960dec07c809927ca08541174235801e126402f80fb01fa032c058819f0e5a012210dc8e90cc902be0719341015e064629b8123801e06b424c40af81c602bc1ae9579057a12f40e7843c815f034c057934100be048c007801f0932017c00781ad0a6e02c442390f50efa114a091c3ab159a1be406983ab1772003c52389f3035a14dc1b3805f016219ec323958d18160644542868d0a12043426684691c06424c59d812281a7003c06941e987e607464c593a883370eac37d40e3801e02bc069c1b309310276216842f1f82312c7164049813a10f2007c4bd03d2017c069819b028e003c02480e305e60bbc51340e380be034c0cd8147001e038c029419b81a60ec40f440d3897a017c0f490bb06da1ef4007837d116a060c0cd83ef066e086c11a84b904b2203c35081d101a6346412282a30bca09ec37541d180be07a4007819b07de086c11a84b9101e074435090bb06fa029c29b818307ea22fc1508cf287eb0fd402f81e9001e) (ReplayFast.packedGroup 6 0x1ccc2c942a387ce1be41f287310a2a53dc151451587ce0f9437c873107be54ac18982c5069e40443bc84c71ff113462cf84bd09a1142e1ad8535071e21fc23fc59f09a10d3e285834f035a26cc33c89b6812735b40b38e6a805b024c045847f01d603c429d82290a2a00b42ca92e882af05546ad402d8a2a11fc07580930282022c114931b01e203bc038802d016a14ec34788ab02ae16563d884bd09ae1a6c4524157a6823b5c2f4944702ae15b42b585a307fa05941f5451588fe03ac0498141011608a498d80f101de01c40169341016a14ec34785750ad215cc2e585c907fa1454455858702ae059483b87b9019a1ef469f416589ae136423c80e32a0e301ca2941578b0e4d04253879b0df60f84a83823102ae05944bf83330c96101402b8f0e8b0f12f43324515816a161a016c0b506b62bf428a802d1d5a161e2f2846e805b14542e585690aea0d6c2898011044a0cdc19892f305ca19fc34581130e96161c01690130b2703843bc402d881a015c42d88290c96164c77c8d991f2a00b40294587a01a10342a5d5ad0d5620a228ac0b50a2a0cc4979867f0bd2044c91e45158a2a00441ad8ead0bf6167c0038625009a14d482683128a2b0d6c10e8ead0c124ba2289c5c920a911fe049835b03d60dec09282192a0a11fc97a953488ff08641bd94f325ea331a049c35b012607ac10c956f0482405c57e409386b603ac0e48fb301fa024c048824708fe13441f387b089a311bc2f4447f87ca149a23dc14d0952094411e8f3c83af30d488681d688931f145b840e780de039a0b8c1710f110e7625e8ade87133a940ea430381a21032141c4c30ac6069c1c08315025a2962109c283121d07be2618498836b03b48f18b4483270e1c0dc81b30922142ca9d8976831f19e434b8b88828b286435b411389ae084c01b83e7022605142ac8317056a1a1a0a2c68d028a400c3278fec828b24740c74113806e0f8c1f3821309ae05143348479098a12f43468317056a044c7e1818f96ca19e45b94113856a0c5c346818f022619f4750901d206604a420287530a76064c7b5418f8d1a24b480e90330b2a101422492b5073905165b8830309ae12ec071803700f605e42ac82c70d1a0f8c0408213031e0c4c0a28bcb123e14ec09482b90eea10147534145803e0de4238842325ee1cac85a8faf074a161c3d685050a0609dc0a2418fa03a40cc09084051ed62f2c97b814682f30ad41c4818f030205e428a85130a2e2ee45e594230e09063e053820682f32dc41c4811303022eac3588179280220ea0c0c1b303de29ba01bc0370426038c26b80fd01f606040da81290086063c0d88477017e14ec05980a7032611ec029847f11a20ea410181331dca3bc4625864b1df111fe2ac8c7f08fe0c5c15a943f0c9e455c7de447b89ae04a4053847b0c7a0b1c1d481331df506d60c080370426038c26b81b50a960ae4744872109a11f164cd8acb107e2b4a268ce8507aa0f84a90852b1d1a215c02941b589a2060407e80fb0116038c17b873f029a007c1144181806e084c07184d7030206d43e2857d0c263b5c3e547c5862e0ad46c541b58a960ae43e2868d058e35720c0c0fb01fa00dc10980e309ae04a4021818f0362060423b80bf0a7602cc05381b508f618f416383a9026635ba0dacd910c9630446cf81b51b311f2e6a88d911b2a193c15c47898f12368a3e2c559040d1cfe0ad81671cc106d626c8dfb0369152e0c480bf0afa508429d86e3068e02da295c1671d0d11fe18b82b502e2010c0d8815b1e0505c60b381711d3104862028752806f038c26b80370252351c5e380bf01fa03ec021818f074606c439f84c5097a1a340908d611b3614ac0998d8b0a1619cc1884121806e135c0948d47178e03ec07e818f07461cfc25e8647042604841f08317056a3ed439087c6824300dc26b81291a8e2f1c07d80fd031e0e8c39f84d90086038c05f812108ee060432386630a9637ec02f81b500a632d442b8cc0806f191c10980371aa23a243908e8507aa0f847438e8d10ae014c23f805e806f191c10987c50cd20f840b380368f8f0c5c15a8fb8806f36446c684050b2a00dc5a047c5897a134223fd3b7124d084e26b821308fe03f239fc53b055a199433580ef262e098439f46779b9a059c762447f9b2e056c55687c51ded084e1098559062e0ad47df421389ae0f9c1f1821307c60f9c1ee80e309ae3ffc7f48fdd1c6a20f432388c309b211fa109c68d01e2402c2678fcf1ffe3fa41098dde88ff11fc805868d09720c5c15a940688ff19dc137847f0e0604a405f8c7f0a1604cc77b447f8cee09bc23f84b928420c5c5ab897088ff0b1c7e78fff1fd23f7423f8e35190a30ba3e2c04323811f063e08e6902be135c75b47c189ae05ac0aa8f288f7f27dc3dec1ad13591ede0a692cf06211ed61bf83c08f670c5c31083148f6312f425347af8dee53f418b448588e244b478d80ff00490c062428300807b05740b48ef31d16019c01e91c10b8a03223d5c7010cf212423d4c46f22791da63b4853b1252293c2fe87008f3f23340d989ac8f37135c253479794b606b44ec4217842e113223dc47b262a1a340948bc70d920c8c9ee818109b251441fe81b48f230ea40d681be893b141c24e81070f0d1e3ea108e1b0c551e260b48d548f0f05dc4868af88e074b8c381803d0277))) (q (ReplayFast.packedGroup 6 0x6bc28e83fb261a176c2e987c3000a07341e2847107ba03a461887550536066409780550b2a5372097c51d09ee180c2fd831503b203d406f84bb01fa253c4b38727127a112c29e8381034e32cc0978215092e1e9c3a3950b045a1b4c48341d981fa25b42f08b3681d306bc28e83fb09fa17ec4ab80e9062e0c540ec88f705964af401240e9a76e1c8c07485c10abe425a143d30d08461cac6538045050e0fec0f181e1004a0a4445f810b06d30b2c285831483b71f0c3e2813f000a11c402685ab08463ebc39582390a0a124c1ee80e3225249bc0ed927706d21f645eb87ba86d316ac211823906d1076e23887c5027e1f0c02685ab08463ebc24980e324de44a41ee823903b60da63aa82a101f60644af341db8b56108c3e180b503b60c5c31b863f06d11f0e23887c28f8b11c42e683d70b4a01343e1c3f9216a06bc28e413f8f861f143de80b5027e3e941ec86fe8f7b1bd439b413f8f8a1f0c05a813f0c1e176cace86f50f791f163e2806b1cfd1f163e183f3005656723e1c3dd01c649dcace47bd8e6e01ac1ec85271cfd1dc60268c4303c118de25e86368063061401883a5153d1d8e37b8c908e971dc4014420f8e96014c106820f1b291d2e029952f1b15047e08f83f08c0301544148419058d093612692e9276e24da20cc94705ee0d3a135c34f0e3609aa1a8c41906a1128e17781530c010316251814c808f031406384e7008e00740fd46b78f360472335c6a11a9e1ada300c6a100ae35c200ac4710cae44a4026801507f2514a177cff105de401a29fc68d0d42015c16390908a5b386449a81cf839e2522245c3c91219100e2b694f48377425c71b41398ef21a5c02b88a11649045608a89dd01ea2f740d68402822b04545e880f517ba122c02d857d0aaa32ac5318b5f0266258414a853b27ce3acc3cd80ed166a2c1c5de84b90c022f7c3158ef7098e19ec80582db1c2e01cc718411582722e141bc93410ac22d7c5ef81bb021a04542be89dc827303d45ee81390807298c17b8960827304e429f80f517ba14b456340f581ea19ac3e18bd108062d7c3838b850e962f544c68c8906fa2cd4563876314c51d2e071874a88071d2c3de827f0cd603d44578ac70f862f44335867f0ac22c1c2018bde8f87135c3a547bd81c62f52265c4cb170119ae07a87bd0cd62e740d98a628f7b27740dc8b9c8f130d7442e83948e97129c07ac4bd0e962e740d981b90612258453189dd0a7603d400c8b07177a2b9459a4775816616e23a5c4c517bd02fe05f84cd13be06e40d68b9f0ac6299239ec4c70ef11cc6185840c8d67038c3598df30c3d1ace36e861f01c60e5c25e84ed08ee135415e83df18ca258c21d86b3299a0322359c55f212e1aca1c8c33107211c861f386328e3f179c20f83e708b6197477f4661989603ea2e4c009062a19840a6810f258e21eca4a840c8113004492e8ed70cba172404481130e2115662ac91570e160c5a382d5f323e648b40a441bfa076057c2468f071856409205bc0b7037206fa182c16902ea3a2a01ec2ff060a00f45a884c1169d16b63b780d48aaf197476b441982b605546af43519ae2059c737407581c608ec1f080748477135c687407580ea011c11d85ad076a0d4442980fa86a305342a788d70673031caf9914c80eb011c0c184c301f6022c0368853121a24042e28075020e10640638a911e910cae1f6832b0306130c07e80fb0512022c0368853121a240403a81070832135c1e1432b87da03f411dc14d04e24d0405e84d7078602cc06480750476136422d8d15030a041c20c423b992225c203ac32d0475017e26b80fd017a01d4195805e80eb00140a68271017a01d414b85c5239a006c19580c7002208cc24382cb2856564c894432b816a078212fc4c306560ce407d81a1187a0cb4002823b90260aca08ec4bd0df619a408e80fc8327038c08980bd047655d201cc3170326097c07e80f9007213142ab8711220a0f9c4b886671896181201cc03904be064c10b82b501f203f4041831707ea135c38283510ea249bc3e181b10a662b0a382c4d701fa147c27a872925c614867dd84ab82be3bb21fac68d12fa3f0a12fc72703270c5c261851f0a42064c053825f14f1064e26185210a3e1a3401c831701fa020c05380f9056a035c26986e503721a8469f8fc480730c5c07184ab0c3e14bc37c8477007204a40c99443169629e4041808101f2035c1fa41938c3e11dc297812909561a3418b82b50326134a35bc683111a1a72358c68d099e4142355c4311c7910ce21684331c7d19f607192768c7b133c0ea8e9284f309e42694609a47e04a22d0c2090c71165625e86668113022439e459388ee12f438f44db89b62dc221dc95d12c210ec4b642119b2208447f34515826a1d5c099897885fb0bf48064513817e259a09dc3810276069a285c37d0299134626a811b11590a8e5b189f6849b4ba4733943f00a9090e78784051e45043e016835b03d603ec07c803b0142090c00285a52a6208cc087934107be12f49278ed70bd20f9c0408b2b0df20af447d814d071614545814243805a03ec07c80b507ca028401d81eb002214ec1ad85130a16043c25e84d107ce0204025824328c60cdc1518221049a54ac30b8128849b03ec1ef86f90e664d04a2385150b2616541268b3e8b2b057c2c687968b2712942d045158df2) (q (ReplayFast.packedGroup 6 0x8b41f480e30496002c01f80b100ca021c73f838301820c5415b804f06520a7c13280330cb63022019c3ff006602a461a87770c820db41028f9723c61aa47cc404f802a08b41f4800b031a02c40328e7f01820c5415b8f2518321474281800f007e021c18d8489009e135c12583ff0ce21eec2d388650d124c5c2da80df0db606dc01982ef186a1ddc3bd86410f3a110406982050386018c7ed40d39f1610b47ca40b1802a08b41f4800b007e063426b83c701620c541bf827101a602144d485a70d121b6c23440d3802a08b41f480e3001602c418a8267007e1e549438cec8163002c13383c7031a005411683e901c6030458081af1cfe0a744588795025a1a841c180d2807f0c5c058400b809e005411683e9031a135c03494770a3a13dc005803f062e0ad40ff81ab065209a461b82c10c3a1b7a0d5c015045a0fa40c6806903fe0c5c07194770a3a140c27b87270356092474e913b169a0b5a0ffc2b5062e5474071838306fe2be435080d2807f01a42448e7f007e0ac421385a7186e2e5c6bb403f862a0dfc16781ab0e4d002e0c6806928ee147427b8fa90016122473f804f002a08b41f484d701ce312c12a825b049200fc18a81f303fd00fe28182b10b4e496c344812d01be00fa124c453007225b20c6c22d04920634059878119ae4f9ca1196170a7603e495080390c0a24dc731418d802a08b41f480e3003209240a6808100623394025808309ae0ffc1e2837b083a1a841e883131202063465384230e56042c60c85030542182400183d704ae0c84208c15300ae3bf21ebcf25039a02a47138c350ef61e74221842f1fb6193c7ee418d802a08b41f4824901c61a840f5841d0e1e00640a6808307fe500c49b93df227a3c941338c19031a3b4c0e683ab1de906360a9818d01d617847ed8ddd0f9240121e8c1eb083a1c3ca7981130c0a24dc9ef43c5802a08b41f480e3003209240a68315025a0f1435088031e161d5c10b43c58492005411683e9025a0c540718019029a0f121e7c7651f790f1600c80e30d42085c0dc85151a7e3c2a124c0810062339402580190106005411683e901c6135c1bf801f04ee092401092f72c2e044c999892b052e28ec1a4cbb9174e273c3d18216852f1bbc1a48bb88493007c15b8019002a08b412583ff0492030418b8cd7052e014c0548c350eee19043b2836d9fb60db47c84297845a3c941ff8647039a014a124c01f06fe02040188ce50096006400a822d07d2038c26b83ff03e60a5c60c80b300060f1432386d9192608240d2868d194e1cac331850304ae092463584450ea61a547da43c5852e306405981f308e218ec00f837f002a08b41f48269117a0f14495828102250f1600c86f705de293a14bc1f3003e11c4211851d04120a0427b86f709310a1e1858522845b0f9411681db050e099c41385cf06fe1b0a143cc190a3a13dc390422d8b3e3ebc39041db883e0d520ecc251202503a64b682510b39021e00790be80d7363c2468d9c807f148c4b64015802a0f541ec81d8802b01ac00a80e9007e021c36e9276836f25b4075c77f1f9903a62e683d725d2108a00ac06b002a0f5c1ed8420802b01ac07483b5012e0f342ed8014812f11c402683f91a85005607483d9007e06dc1d983b500d6025c98485eb0029025e0ed80e907b200fc6b98315062e09c4ae981b707660ed403583d50bfe1a241db84110412175c1e8822d0036116420b84c3052e1ecc43786850662369c04b91930f0203aa116cd732ba606dc012822d082e130c07e8726845b0c5408381030d0a19c2074c06b007e108caca8087a75214741ee86f480d700fc1ff80e900d6191c04383d907ba306431986dd000601dc10ed05d039b1d4c054cfcd040a3e22043c0e9007e02a403580e9010e0fcc1da841b0cc6107c62b81e880d701ac0748087007e087405480e9007e021c03581cd043b0f641ee803b09fe0f741ec84710a9a02cc25386330dba1bd437c80771f5e33dc7658937089a143c10ac4c1092101ae074808703b6085403583d907ba51dc36086330dba269c7d7421581d200fc05481d883b7165425e85d3181232b20ecc0e9007e07363198077275104fe238813e81d30f5c2e6847101d204fe02690b50c0e17a2074c3db07ae02ee2cf80e8810f021c05d85cd0c1e0f6c07440bb816a02ec035947681d33ebc31940bb810e00fc1f980a981c649dc9d4408787b200fc1eb8471017602a41ea83b50826021c93b81b7076603a403883d1009a005410e8c43027e2f5c59980ec827f130c05a872681d30f6420d83d708e202ec05483d5076a104c04380b525b611aa043c4e529de0f3c32b8648807f11c4002803f076e262c07484130152021c27283cf0c91021e01f898b01d2106c3e2813f191a0edc1da83d507b207343b8808718c1073605a85d308d503a601f898b076a07341e683d101d10736238804d0c1e5852074c03f0f8a04fc1db83d507b200ac89492db165603a2097c6f718d103a630c898b002e3234a908291076e0ecc002841111ee186c074801b10d611643a684c301fa03ac391872681d3438401280e906f2150a074c47101d2041c0a684c30a0d03a637c810a807f1f1409f81db0ad20f341e8930d050e17ec0d789570a3a13f41fd80e907e600fc0429333009654b42a68273021623dc165814c81d315a41e683d1050e) (ReplayFast.packedGroup 6 0x1a840768c190bba108c28e860f16fd07b6238852501c6020c070810509861c0c1f183e7018207b460c80b5035253e430241ed830603e421181a1004107362cb85630a6e1bdc18a8c1900222b1406040e18f0e1c3203fc03d000201a634984710a4a06541f383e319ce0c5458880c10f864ccc580856923ad013e26b88e0807b1b740e68081007a01a4000801508e201fc60c82db01de013c2dc862f25160f8c30d8b010f62085c10a8ecb27e222a203fc6dd007a07340d280690002005407c80e10fd202d40f383e911c21ef420d8663231201fc76541e7852e135c1a48491037206cc2de8986839b000436e803d00d24a1439380e18c8e0ffc2ca84bd2312129c31b8cd307c64ccc10e800280d30f94020403d8dba000400a803d00d203840e6951d250a0fa41d980ed03ce1b5420d832083cf259c0f3823d0b1a24220f3c4c114da06b448541cd81c21b7400a803d00d20fa41d98001024a03b4190841b01f20b6c34d81ab02be05ac0548e6483573bcc0aa83331d71038636e8015007a01a41f483b3000225b409280e105b603b40d5412581661e140e440e1802a000436e8069007a0fa44b680e101020ed4712812501da131c0e640e1a7e203840da41cd802a3b2ca908771149e177426486a0836f390481c9023107a40b20dac513024b27a40d68a6e80d303ac2388069093200f41f18faf09de14740d7803b1f523a92034c4d70dba03ac01e8001024a01a4393928727e2547457c84b90d42077411e911f0736251c2f090a480d3049436e80eb2a3a000401e81b50e4e08f40db80691a46084a0dbc32100024a1400a85dd0c1e2c0400183b11e4906d600080ec824b25b4075c6dd07c6135c01e8001002a0ffc187812527e24a1c0278c1901d606ae3df8feb20023f7c41e8e3681d70c840d7800301d63c92092c00107c6049402786dd010200c400084d7061e0f8c01e847107fe306405a83a509320ab427784f501da3ebc39b92f300060bbc10e8a4f072e07b40fb82c90586182408541258dba0f8c01e800107fe013c60c80b5024a12e4076819b035e24dc001960f1e4a0734075c0eb186a1dec3ce8443075638cc21890008337044c190934100ae054c0c6c14d1df9049600086dd07c6013c26b830f007a0494076813f8642293a092c081074a00c4041800100f611c440081af082a1bdc042c4d909ae12ec36486e10a0e03b4aed81090566019e2298178809f11d428e403d87ca0f9c37f804f07ce00041f286dd002a11c460c84930df2129c27c84fb1f5e493c0d792f300ce020405980b501460e94a318085029a4b8c24281050b6e037c16e803d06f2085a06fcc1d059612dc49b403d85620b741bc803d092213044b940bb935a06b41514085802a000436e83e507ce306425384710926013c9278067016a3ebc60e89370972038410b4067aa3a259c57c80b8809f0f9c1f280ba808317942f3813e80171294780400180020f8c06f8001009e019c2cc898b19ca00640058041002a08b447083b50096107c18a8663058a08240f9808481bf000402780670b32262c11680c107c60ecc1da8c09083e131433186890412176426f40a99dea193477c408784ce0dfc29c4067809e006400580010082005423883e307661b740338087042e130424880b30fe20382043c00107c601940278019001608b4054804f00020f8c0328ce500960ed4005822d010d02c676593df00324b7c49b832102a63bca043c3150a860dfc6108087009a07cc76540a98a86508c1438a4e80cf013c00083b307c60064005822d00ce02144c580110a85021676580c1042e0c5c2608cd70921019e0328001076a0f8c00585d9009a30842a14065809e3394025800107c6010400a806700c901fe10a821680cf115416290ed057901960278001076a0f8c00c800b045a02140a692e300ce079c21e8035059e02cc1f7848100ca2cba033c001009e33940258019010a05341bf808725c6019c1f1800b002a08b4765807f02d6066a043c0052a424b7c4c5408580ce013c00083e30032002c00a80e100ff144c226406780020ed402780810062339402583e30032002c11684710ba24c8c026913d06fe09dc1fc84252306306405a80b3078e262c946848116ae1114032c64f149d013e0008041002a3ea404294af07c60ed41338067083e1b744b380e10f6a4c8a005c001001607ac4c5841d003e0a54387801906f6005411683e3076a020436e814d0d4203840198411064202fca678eca8067470c31389372379002e1bd8001008200547d48085295e0f8c0198067078212d4070896680030054116847107d2135c071818d000200cc0058c19024a019404384230a3a155440584890ac61c9474e84ef1a364d0490089370c7600fc20c8744807f0ae41638e92801700040058033897a3022005c00106f6005411683e901c6063400587cf2a3a157c57c803311ba099c13491b51cfe122401f94e52b3e14b449e403f8972015414082ef072249f40f98410806700041bd8561002a000411683e901c60634005836f21fd002ea8e855f15f20dec238842312ce00eca3b8fa911ba52745eb83c700fe19b42be838f036a2bfc2528571000500060c68015045a0fa407183ff0016108c01d8c1928ee3ea4133879500024a1c5a24001862a04b47de8fb51f6e38b47dc8687085e0002005c18d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x157c62780e4807b05341288350805300a400e8726805f00143a5402989860004007801520f2135c2388499005200bc5f38315070219440d3918b0e9900a62618183076a0004007801520f2135c014861b1316083c3a58315082e0e048c581a68053003c00084710cc6107c014959d062a19cc94586508053312c2ea925f0a6d007600784d70002007408e80fd0052106c0ca8663062a00f2014c001001e135c00e811d076a038c0d280fd083602cc05a8663083e079a00ec001001e005483c8029005e0c5400e8031898604ea00ec029005e0c5c0078001003a4edc4c5401d81fa03ec66b841b003a293a014c3b501c6003c0008015276e03ec4c580fd041e106c089832b061a158c3508411003b4ea46258320802f08447a9400f814a005c26b800107c2038c02c802f062e0c5403e802919ae00743cc800f02ce167c927807f0c420e04018847101fa03ec24c80a3082a03bc347816480ff462c03f84c308b501fe238850713b603f200ec059005e0c5c0148cd7062a038c1f08001003a328c90c82c925d224ac36792f7052e198426b86f71fe20d2406f818080530f8402c802f062a005c00080871dae25b401482d1003a4ba42ce4029800200541ff885b005217ec0eb402980521d64325807e810f038c02c8967005e005c0008015010e216c90c8ef1092a3f5a043c08712da258476b8059005e0c5c1f0801700020054014820301a6007465192e912561bdc06fd0150c96403a043ced700b200bc18b83e1002e000400a80871256328c42d8d991b1e10b4000885b002a0ffc0b385fb03ae2f72043c6f71b3d016607183e1002e00041ff80590a361a8476b808701be007497480e881bf094406f408781c6016428d86a107c2005c00083ff276e03eca9380df00ae021ca6d84b92929037e0148f991b3a224c7e940878002216c0e687591eb1016626b800114c2015402c824d0225016602c8017039e24f202dc4d7128e1644749405980b2135c5308055002e000485b81290c0248642b1826a80b3000407184d714c2015404380df00b60d74996836306f2016206fc4d7025213aa043c0e30b0101664b38251128e12a47a04017810e01640d780a50caa021c00b800101f9021e2fd85a5014a0f842f4865522ee021c21180e30b9654c48698549016a059c28d8250814b0f84020408787c2108c86980b512d901662d2800512ae038c1f0804108461954927953121a6403411980b504a2119c0b3401792da02944ab801507fe191c00b80df010e3f747ff80590b4a45dc7f483452011037e000801507fe07040f64087835e16ac0008799002a4c3404381df131630c414883ed25d2147449b80550c86003c18a910701be1cfa043c1af0002188c0e583e125ea14741fd8087276e1c8c1d7823d0abe06ea043c5ab261a0c5418b86f7010e23da0e5c60f0b6a000400a83ff07da3e9c7ed95211fce23dc1a28a3f2002170413080ec802f191c0528957000200542ef820b2b3a0fb47c980171316548487081ff11ed029626b8001002a0ffc6c78d811b2e018c2d580a513160f84311860f1b2a1a2467f81cb0ba21aa46ce41ff98d20e2c09741cb9b2a36446cc83a10395029600a80011b1e0fb40208d8100c60ffc0528d99068a36420ebc64707d60fb4052802900fe0fdc61a877722da1d6497485b503ae363c5648d8083af080c7c580d318bd029697a91771b2e3e4c2d282030149073600a800107da01041f5864b00023b5c03f416788e242d4211801500020fb403e800f06ce0fac3cc802f062e09fc18a83ff02ce00a41fb81d7044a1eb4a4a86f72b721c2c49583652486184c6598a4e83331cfc1274167aa321694869930d21c222fc37b80878596229203ec50505d21caa007c02f062a000400a831707fe003c211807d06fe1e6413890cf07da434c12583eb01f603743cc82b700520fdc61a87770c820ddc101815b02ce3b941298e7c80fb00040178317062a0dfc3cc8271219e00541f6800f0846434c42d824b07d60adc1ff802907ee30d43bb864106ee25b41018f930c960d547ca400f805e0c5c18a837f000209c400a83ed08e2167c97a8087249e003c1728d0500fa066407e815080ff1af4014407d8002005402883eb005e0c5418b827106fe0fb42cf924f05ca462c3cc90cf08e2434c20a850700631364a4a402f839a00bc000801507fe07fc10e820503e607c401882150caa014c106807d00fd0876000801507fe07042ea81f1006208540e08c4b1f1e19541f080531a9608347dc8fb71f6a1d3c591421587da23b4107420586fe56740688d3504ca16942e588bc83ff03b40e6801507fe07b61858fb700b201fe7db807f1f71076e4c5841b016a11aa0e6c30b0002362a0e0d59d264a034201ec001002a0fb4107959d076a262c05a843c805f04b4017803c82ef431c87b402f800200541ff8d8b1f6e3ee402c802f00ff0d147e0402f9f7200547db80011b160ffc7c780e300fe0f840ed8fb50b12169469b802f075a03447e28777013a170c8b68c5e80ff362c02c8fb9041e56747de81c1013a1a1c577403d825a000400a8d8b1f6e3ee401e8fc123964ec48bb959c807b01641ff8344800311c401e807f2a3a0004942861f02ee14da03fc03d0986000400a84710a4a01fc071808307ce0f8c070801b0dca339c0e6810503da0c54950855f06fa) (ReplayFast.packedGroup 6 0x52d407c803b01c2028404683e7005e0cec3648335065a001437b884f0cc647fc0f382b30c7901fe07d802f09b211e41ee84d707ce03e401d804b018e061405286630b2a18540d783bb047e01fc28383350a8a02e203fc0110212115c081868924c219c403f40b981f60f9c05286630bf603e401d80c70c2a03d42ca801109ae1b2c34486c507c6135c040870100fa124449482170a321b446758d111806100450b40a581f203ec01d80c70022012c0c284d707ce00bc05c8e67035e4d0c1dd8ca1046e08fc05281eb0abe1a74b0780d3025218f4060838b06260d3c13b884081a7157c0f580fb005e012c0c284d908f2135c1f3808101f200ec480926126820884aed850702f61044b1180a9066634a205cc0fb00960f9c19080b9020e14dc527805b80b6044a05cc0f901f600ec06388ab07ce00440258185005e136423c84d70a0e0ff42bd856b0ae61a2434e826f0336029600880fb0dee00ba051c2910542042a04ec32311e244141b58c7f013e50d204bcc23139e10d452a4087805e12f432e831700ff0ad402e407d92fa17143d5406f8cc601ae1908ade80c312f43cd405d81ea017481084332061017617686ab204d016e0cd93410d4101660bc85c50ec901562e28970807b0c5c1898379072a15841ad862a806b1d0c3af834c805f129c7f883e31faa01541f3803501e2401c2dd803d005e38ea01ec3e700aa00d4078900707fe101471d842f107a03d417787a9201d00d601a83e309ae038c1f3808309de03e43c3851d036214cc01e90631bfa3b0c2038169031627444c9904b08c2016485583991d4900f607c81b10a6613bc28e8de7007a3f5202cc10718d61fda01ec40716763a5c0c5849a806b01541f183e71dfe01640788ff11bce401c277851d006a3f542dd8061167647ec01e92b90c8e1ddc625813508de47743208f9b0496070a01ac66911862f2c02d8407006a418a02dcdf1080a380202cceff00aa038c1f3853700b23fc402d8e3b085e4aa480c405b80b638ec21780f509960b340ce8a0314be11a4461405987ce038c02a8eff0a6e016c040928d00b1016e02e806b085e067402d406b82ba40da02ec15d1c8d016e07a8a030d7e297a02cc5371dfe016424a901880b3144c02c82170f2e139c19980ed1995016633390db083a085a02ac3dd1fc500f61778b3a806b108c5e5866f1676102c8454033808a04da017c05d144500ae17c8b908053293c26e80110ed100765098802802b1c443d88a4d14fe0d2c0dc898908ee187c289801514da309c18c8a33021a153a00aca7f0372262429d8a1f06961dd46558a5714664f4c33d87f90ffe1d6c3b9828b1419004e07a8161001f3ee47db809d01a1002600084030aea15b4004800f002600ac1db898b2a42005490281fb03b601bc07b846b047a188c37b9014802b0fc4071800104ea0d84365857b0aea15b400a893f042a15dc373806f025a1a8412e84090d71005618a8c79250639e4280867480270fb433e87a4801f00240008403041e0c5c18a82d1001e004c3b181f108e61b2c2bd85750d02190c38b82bb06ca09ec93b843920f20092009c00f0002100c10786cb0af615d40fd80130ec6088c38b8365044e21e2007c00108061d8c34090e08013000420185750ada567418b800f01c604bc34090e103a20fb4894800903c24ea2007c001080607a400084032b3a0c5c2bd8575025e188c38b40018066000400e800f002a0fc41f583b70b4600a4651802f19ae15345278001001e00a400a8f8f07e20fac2d18ca3276e262c02986bd10b6192c3ac841b01f900ce0148001002a01444b28961001e3e3c2668fd91fee10b47f2402f862e2bf40684029801e11c42928001001e00541f885e507d6168c04b84130b42013410483b700a203d400e84710c3e129c34e865d098a17e43b895a1066e0cc419480290ce200bc3d995ad10b603244298f730a26034c101806a805f0fc4a3192192b16541c07d80b90a2500a606892670779007600784710a4a1ec436e8001001e00541f583b7003a014425383eb09723e3cad0802907d6168c2f485731946493c63087b9005e4c3c2a5402f8f72033425c82e102c603640b980570272192c2168723099620b46b5402987d6168c651814d0a361d9c8e0857d0c010076000800f002a0fc2007c001002a003c1f68029076a003c000801d0b2a12f431b8669131600d49d4401d8002003c01780e3005200741da84d7007a016402a81bd00b61a840198513216e262c107807f06ba0c4c149837b051a07d42c14033a326541c8c094cf03ee0dec8da8561006611aa02dc379268206f4238812910da0d742aa8103072a104c26c850680ab135c00e80290afa01f404384b12aae015402d40878002003c03e8029010e12e464840878002038c00e80290afa1a8426b800f007a00bc02c807d041e0c4c1da847112ce1a2403f8da72b3e021c22393632a0a00cc94580e6810f00d421e94cf2172579a03ec0290002135c00780e3003a00f4017805900fa0ed44c595210e5a259c344845d0d42021c148807f06f6301c867408781c61a844b394f300ff03b423d407d829a01cc16a82cf239a083c4c595210dda0d6c915405989ae060c26185630abe462c625841708d500f6000800f005e038c014801d076a4ea4ace898b2a424c3414d8291061a1a8401e81830ac6)) (q (ReplayFast.packedGroup 6 0xfa402a8073005e020494686f70022262c792808e80e701cc00b806307e24a3471283e900aa1be403a8f6f03ba0b4c399407580ea10fc3509341003e0b4c0f18f250172353454740b982be3c8203ad0f1087e478a039c0171fc9018e00b8fe500e600bc041805500c63d4c2d28afd03c2493c8bb80110dee015400b81eb2682043c37c82f7057a015c26387792119018e02a807300ea3f5c1f28063099a225c7e54063898e3f5c26680630b8e0f2c3c1911907ca02e438990588173018c2e383cb0f0644641f2924f0b1205bc7e540759f1a0154039802f0102209c2e7946325d2007c2ac86f680e7017c6c8405580be3644040801700aa171404187b100ea01cc09680310d2901d6040801700aa171404187b1062a00c400b801503661ec45354073810640b48e284ab01fe0324297878680ab1ec415a8317205a12ac8e282210071005e02f8d91002e0154039807501c61a8420690351e460c543088563014312945024075802e015404080e301421a8403a8fee81430f9c0898313017101d62e2801d1a7e158c0d68a73094a3bc2039c0e30d421cc40ae8f2280ab00bc26c80830102005c09d805505ce01cc366934106f212f400f924921d6044c49b960e80e70ad42e2869480ab020c040801700be029402a80730142023c00b802f1fae017c052807300aa020c26c813b07ce020426b80e3097601d42e280bd098a1d943be40bd8f56085c38084911de20554099849508524fe44bd40a19e06055474c407587ce02f2039c055005e020c26c813b07ce01cc03a80a1017b044c18b80b9aa5a1112050c3e70102135c2e280a1088a1eac9909032814302042e284d724821eac7f6407580aa00bc04184d9027611e41f3808109ae1b2400884c500ea17141b294b52bb6006c283814324820a843858f250bde4a341648bef04f618c40f98281189101d618b8147088901ce02a802f0106136409d8479010225c447887c680ab00bc04184d90276135c3669341097a007c089952d00e60154094853b27ce18aa039c3e71e4a583c2ba80eb1ccd01562be802f2682136436684d701a6056200bc4d701c6005c0398075005e020c26c87870e06041402a8e99014204ec05c86d726820de49968158817300bc23c808109ae25c4478942107e9028626b80e30976053405381d5064e42ec05081b902222aa2050c997131e26744ca89910d2e118a02ac01700ea020c071802f09b21c0c03984d700aa03c429980a1025a053429a872521760bdc29f40a189ae04ec4b886d7268202e202ac01700ea020c071802f09b21c0c0408073014204ec05e8055056902f626b86d726820de4996868d0c790286096855f029901d64b1817080e7005c02f807300ea1112039c01701c6017c0528073014200bc26c8703165d02866808da280e7038c1f38ea900e63114a3180190179005e02f801700eb0f9c6c840178142135c0718017005e0204041878709b203fc03a814d059e3c9404780d38d9a0c342be80b983aa133c3468eb080eb11e426c80190062045c18a8f250ab600de17b8ade802f028426b80e307da03ec07e8289002e01b4429808f013200dc03a811d0afa0bdc22440a1800a038c02f80a506d2028407e802f0102020c1f1878709b211e461d80210846041c089829b01290286071836909ae4c4411c8191014102960c381850096305a050c1af0226011407188bf11be07844c5808d0ada15ac3ca80c71db6000400c814d2682023a02fc05f00f603f407d88530afd017e0ad8ef0806f135c687803701c601d42d8805e811f0c5418b803100a901de11d83f080df517c07d80f90a6e0f2401780812c1e339c1f183e5072615a42b9907b0a52124c27c806f071a0c3430588792a420234111960d0a7600ea037c0fb2c1e15d41f280f900ee106c000806e80ef03ec1f183c92c1e15a429484930ae60f94017945f0a6e3c34047846f098a01dc316408f81f600bc33187ae807701fc33180f9035e016c3d88077007603044b8403b81f6020402d807f0cc603e497984f9011e44a42ba83d900ee1ec407a81af0bf6001c11f80150c2a02846e9802f098a00ec18b831509a2240447d86890596498408680b9014a05ea05cc07f00b60bac00a40a58a8205fc07d808108561c0403e84911252085c363851909d1023e07c8663047e028407d80811ba617ec00381af0f6200ec1f480cf011e1edc18b8805059623ea047c05d056a240408d884480ef13e407c8663047e03ec0408dd325e617ec00387b10df201dc25f87a107d221e495e80cf00ba046c15a407f80b603e407d8081005e01fc008885f038a023c0d7846f268608fc67b912905ea16a4379804d0a8607acb0780a502f602e47658e3111062a3205cc15f02ea02a4291810507164b82052c9f7035a282453784c71d95023e03f801101f600bc37b83210abe09f203fc05b0df203ec07c80810076312400d80e10f0e01fc1908bcb011e27dc58b8353035a02945368a6f0f4629ea052c4d506a606b452f840f14f5023e3608a4e80ff18ac23786c119ee44a42d486290af61a742d6821680b703e407d803b005e0f9c26c807f00360284070808f097a1b34315805a811f135c07d807f003603e4050808f030e00bc26c847907ce029428384590ada15d42bd80b90c52044c38b86f68173198c38e888c814b135c07d807f0036) (q (ReplayFast.packedGroup 6 0x2b404380e308f201d41cb8047022600f442d80f500b610b4042408780de00cc02282f70abe006437987b113c656b42668bec80e700cc037804501fa157c06b837d0ac60014053801900620dc40638cfb086e19fc23c873d2b5901be019855f01ae0bdc2b180a700321bcc017808301e212f401883710192015c15186a119e501ae019855f01ae0bdc2b18005014e1bcc035802f010611e425e803106e2032402b86a11d9205ac84f406b81fa16bc2bc404581fa157c06b88b506fa158c05386f30306011498e81af06e2031ca1e8113117e43aa019c005064600640198479005e03ec07e806b10a601bc01880ad00e618ac07a805b1672005c042842d0af102162958d8e80e700140198479005e03f40378031015a011407d806b10a60c8c053811300e6534c1678677005e52544cf81b90b1501ce019811300de001427881830de600641918479005e03f407d80d700d606844298031008a02b40398cb30792038c0539593053e49bc0cb83ed29d61a242bd821b016d01ce19482232b3e0b8ca61406f800a00cc23c802f01f603f403588530342036c06b80e309e2029c00c81830942053c082806f0226121c03980ed0d4219dc00e8549040d01ce33285f5043501be979929080d71b3c1c08315000a00cc23c802f01c61b3c1c080a7025a01ac350801d02b63c2a035c01d0505016e01780e307aa0f6c17d40338066016c09683150a4100ce019805b91f200c4a21808309c100ce26186f1000a0c8c27680a700321bcc019813d08a21cd418a812d00a601ec04194b5121a096407c85450352026419794f91a92056406083df010d014e07d82a901f900ce05386f318de032418a801d0d4204b4019816b208100ce3508052800b14940f780a70de6130c0c18005022604a41dd803300de021403980110ac60bdc650934323160ae41638c6d0a0d00ce00280a70de607bc30f800d00621a8401984bd098a0c445a5868d09a600740dc8301209d00ce292861f001a00c400281130776029c37981ef194200cc00884b900d5014e00e8ea280671a8437981290dee0bdc15c82c700ae3b32002c1ef014e130c0c1805300360034139800501fa031c008836100b600cc37b837d217616bc86c92e1117e49849e588aa8067016c029800d0036029c00280fd018e0d8401881ef097a02540198315268e023a04ac0a70986060c4558507020e023a02dc053001a006c053800501fa031c1b0801101f600c413981ef0c3e130c0c184fd0a0603cc1fe8dfb2166025485c857306fa0684051926f025a1bdc3b5801701ea10b47db400580a60034018801b0a4a187c05383dd07ce0f8c00b800507760ff42f986a300b6198c19080f100ae0bf45e54005801a149405384c30306023c24e8005066a03c42a2408f801a00c413986f30986060c3678563064a0cd418a85072bb6115c193922a800b149430f800d00621a8413981ef014e130c0c180ff093a0cb419f8005056609041558201097a0bdc415805719e626aa029c61f00a6020c070405383de023c07a86470c3e01d404280a70de603ec07e80db091624340e28761008a068c1448557002e2ab42bc8053024210b47e4408f8c3e01d40f786f70c3e01d4042808f0a4a029c00c86f3002203b402d80d7121a37e402585f701fa31bc3b08198811f187c03a81ef0de6130c0c186f70d921c2c283868108b102160f7806f002201cc37b40758ac64d0445a814e80e714940f7861f014e196c02d80d701b6012c288406f877614940f7861f014e1bcc261818300de131432f865b0d06016c06b926f121a012c144406f8c561b24142850680d7060c26186c90a0e029c37981290a4a044c0f7861f00320034083957503321cfc1f3808480c711c430f845b003e053202fc6f90c3e0af42479447095d015604180550de614c4064405581fe020c040946d239a139438c91ed01924d0413886f70022209200bc055002e3ee40ba8fe480ab01d400b806307e2020471283e900aa017c26186f30a4a006408b914501da3c94035405f802e01cc37c82bd00ea3d4c0318055011e03b402f905d004603543bc80b92101017e02a808f01622b7c00b806307e200bc1c586c100aa023c07683e900e601bc37c82bd00be02941908937239216a4313862b0cae155407c85f10b720b6c30480d5017e06aa058c0ed0f3e3faa047c01700c60fc403986f9057a0204712808f017a005c02a806307e200bc03980751ea61be415e905d0046035410b86c107160a5400f8b5b017e0c4c0258d03016102f600b805500c60fa41f8802f00e601d47a986f9057a389402f80a521e214a424984f9017a417401181fd01aa0e3410b40bd802e0fc40408e25011f005c0478295003e053420680d5017e420a037c075017a01bc0f58c97062d01be00b806307e201d405e824510fe03c42a2853b07d20154076806f02f502f6008853b002e018c1f88e2507d201542d48529017a03c405a861f251e01fa06cc01b039102f600b806300ea0fa471285a90a52149402a80bd043207e205ec01700220fc40178241071a1bda03ac073002e018c1f8802f010238941f4805500be0294a908c8d073216c44c582910a52004429280bd00ea463c01040bd816a1be42418f0c80eb5484148898b0b620a6c1d38553089e091c07686eb11221774347806e80e7005c03183f11c4a) (ReplayFast.packedGroup 6 0xd64017832309e6139404180812686166c34f8df31976052489b922b1af20e2c010404b8ca600fe00d83dd09ca1c640178005097a015a01dc61f0646006c1ee84e50e3214bc0178005007612f400a868d062e06b40d9827880771b7400d83dd09ca1c6430f800500761dbc4b88a4f064254b422280691e4900ee27287190a5e04a430f83230dba00141a7868d007e0ae401d8ebb07a6057c736403f800a0c8431581eb0176404201dc2b91d823aec3578ecc803700bc041801b01c61b7429786f907d20bd40678733057a4c74190805f00aa44ec3c98ade803700bc00280590b2a000c01d9341029a1a8400d84d70a3e0a540278473259e1bd41f484fb0176339c03f804b07722c0c2ee80f101220e2c02688df0eda17e200dc059005e00ec9a086a1000a053400185950036005c01f81eb08220c8432692010e92404a01fc6a1017600fc80985e1081900fe350841080770164001802f0972165400d8017000a019c01f81eb017600ec346834f05be0ae4763403b80b200fc0f5835b0006020c040800509ae147c02786f900760bcc34786ac807f019c02c8003005e12e42ca801b002e001403d803f052a013c16d862b0f221f0201fc0050d1a0d3c16f803e80f7019c02c8003005e12e42ca8017000a01fc027868d069e0c7401f406780b2000c2ca80052a4a04a414a804f0d1e01fa001c02f09721654040800508ee14ec759855511e2144c3eb93e70afa006434680f10c564b8c00183210682131c163850c80b3019c00d80170102016c23b88f100ba11dc04088f10312001410b845300b24d4418b8347220a2e6c07882ec80cf006c00b8005012a019c527864d1fbd019e04a808100f6001423b88f101423f6426b8066814305ac0af8eef25c63a1a02cc477010223c403d80050a86114c25d84d700b2178a04ac08100b611dc478805d80720ad418b80f100b9016e0028ac280af0054023c1ad0366273a00dcfdb002e028400d80472001006629d88f127ce0062023c02f09720204216804708ee14ec75988f10a264f9c315832109b5011e2168005022a1e5a00dc0170036028402380570a76016c18b860480b7001422985e280af00142298a4e808f020400285c5012a270a00dc017005e001402393f1003603d425e842d085e429c72c82db1e66125410b401b808e583c2b4808103ee4fc40178083000a015c25c934103c6006c02d838d01460c8408985650369028e2b9856901060204002862708de02d406c854680b70de4525838e8037583c01784b9010207dc9a0875106f215d400292e305b6052c167857d003643ac62489370e2a000431e4057810207dc9f88005042e1e7c85384951e664b8c1678ebf02d24112023c017000a016c9ef85d90146011c18a814d0e1e07ac49b832102a6015c79a4047808e1b5c0f5874129e624dc07881130c32026a023c005042e011c09681890a460d1c5db40a3805e03d425e8315085a04b4822405b802e016c050c0f5012b10b4800405b83e6007c00b8081000a085c04a8321149e11dc478811300b64a348ae856480b7001419085e3149e11dc04088f116e20bfc0899045207210b402d4095803e001400b80a1014625c42f180950a464b8c0ae80a881470c2c7de40a186fe2d6c02581f3003e005c040802f000a4a3437b9233062e09ec2e282810edd025623b86e30f1d023e03a92e880ef03f403b83ec810f048c22f4085800a03ec51080fc80eb15d4000846e80e718942938626805b167c00284e7083a1c3c016837b21fa08bc416406f86fe34ca035c0fd07e20fcc01392770b5210fa011c0fb01fa022c002822910a6129c03586dd0c3e14bc63283231a1e008c1f9865f0d4e05dc315406b8df2129c07d80fd01160014114806d10a650f40a6841b1a1e007c1bf8c650e52008c36d86f7054e43dc32f811e80d3008c9468df280b7131c5e94047862a001409683cf12e101163508bcb02a6015c121900c807b1034018803381523c8a018c611014100ae5368a730a2e04446978a19274a204200cc62b0225001601581b9000a006407680a7054600ca002c02b000a165c05386f3098a00f401881b90612279c40f89f88063001401b803100560e1c36e80a7003900f60028597098a00ac2a686dd006e00c425d80a70de6284c0dc830913d6118c4ef402b800a153436e803700621a842cb8019005603b432e865b08ca12f4401803d000a00dc36e8471014e130c0c180fb01fa0fb44868413008a1b3c1a8833524e901162a6811308e21bcc064825e8057001401b80310b2e1b7405380190de600cc02284b90d260bdc15181390ef222045f6802b0455011600286dd006e00c43508803025a0c547e2403d803201a45584033800a1b7401b80310d42029c01990130d260bdc02b4037810622e2019c6a1003a404a006ce9102d63fda002c00506460064019837d001a03b43d884bd2a8a2ce44c68112801b00cc1be80050646029c379800d007a011407e85af006e12f42c39545131a47fc26781d51d8d00de019800d006d011617b8044807b003401982f7007a01161ce802e807b003401982f701fa00f43d88ade807b00cc2d7837d0abe158c0028323014e1bcc26180e308f20e5c4c6954702261a34250862b01a603d402d84cf03aa10b4755400d8066157c06b88b5000a029c035806f01fa01142d78073001a)))) (q (q (ReplayFast.packedGroup 6 0x3ec07e808b000a001c0778071002e003c3b7800904521a3c066800b09ae2f1401095b8801f000c07d80fd0116001400380ef00e20504114868f01660144006c1270331002e00180fb01fa022c002800704521da43158dc902b63cda004c00301f603f40458005000e08a498d8009072e12f4924810f288e434c359830310f5002600180fb01fa022c002800704521dac3cf800301f603f40458005000e08a498d876b00160cbc19280092b7603bc038801702821a3c07a8385085a0b840b180e309ae4afc8cf82af0a76049a005c00301f603f40458005000e08a498d800b0012521409680148017000c07d80fd011600140038229072e12f499680bb0ed5002600180fb01fa022c0028007045203bc15a8ab90022135c6a340078012001c1bf802701c6002c00180fb01ba00140a582770b1e007407e8853001a003c2e2846d12e21a544e192df0025003e003837f00160024071800301f60374002814b030a09dc0c9800d056a044c26b802707b6167c00d80d1001e03d4651401b800a25c40108cf10cbe1ac2005c00901c6009c003837f001a000c07d80dd04da006c3b58265002e00740f9800b01ea10b401182b51e02056c6d04023800e0dfc013800301f609b413281f300120374071801b003a003400b800b0bce195c07a80fd000a17142bb89710d2a004e869800e8017001497481130b8a00944b84009804e001c1bf800d000603ec06e80fd000a129c37a8023005a099401581f30b8a25c4005839f0aee434c2a880332606004c00480288027179c31c86990036004a019c003004e014a016c027000e000c07d805304d900ae013800d00060ad40084023894e009c003837f000603ec011826d04ca01ac2e78c1c804f003400180fb01ba0c5c2e2805a804b00243b7401d801a000c07d80dd00ee044c2e2800a80370dfc894912b04c60cdc437400b800a198c09f40078016003400180fb01ba001400d80150622171400e8a2f000a002c006800301f60374003801b002a0c442e289c3004a085c29e84c7029a177c09a86971de6135c2488a3d27ad00960068652803b001452789c3000603f404c80fb019615040d681b3137604c41ba819f0e5e1e2c00e86dd0c3e24a40148509104100760d981ad137604c400180fb0196001410b814d098e1ba477984d70921006e0028b4b0b8a0c2417c8a291469005600180050022038c0a685668023014c024400b800e003400180fb000a03d418a812d00b611dc30f8217029a24e43b58017085a002a003c00d000603ec06e80110cc6199c26280fb01fa022c002800709ae009c011802518c2046456140078bf6001c03b80fd13b603ec002830700fa038c26c8479018a085c93785752b2631ec38d8507094a11640818e6c8023003400180fd000a004427280e30dba187c297871907e6009c3b78029228a3fa2008c005029a000c00884a302b63bfa008c005029a003410b800301f6037435086f700220c442e28a4f003a1454019401180220c8c006800301f60374002876b002a23c40f28b4b041e148c2f14015800a293c04b83090a450036125800301fa026400284e7097a12e414a801f03d6003400a802b029a1a8400c801b06a253cc094402b81f603f404580e30dba009c063401b800603f404c8005029a1a8400c835102520a9400d80432bb61d848d3800080371a840a6803d15bd00660028d3f035a29cc0a2818f0055005600f80fb01ba11dc478916e801b07ac00f829509ce12e425e800301f6037407e8015005a507419b83292342003423b80ab05e2187c00c943c801b12f425c800301fa0014006801b0dba00dc1d286a1006a04a415295db10f6469c000840c806b318408583e1194d006e3c887610461005600f952701f5003603187048007000c00d800d0aaa03c400a801f0685005600183e7001a1c6427c800508ee187c00d857d25c602042aa83a306ba23c41f286f5021e005401784b929b61cac1ef801728c600d49248b030d4201143258139201900d6080838b06262fbc37e82e4801b000c1f283e70dea006c002810f002a00bc25c94db0e56020c96383df002e1be43c8800d0b960af4806803501f2026c16d80bb095a37fc7bf90650f923cda01ac01b000600140878015005e12e4a6d83e507ce1bd43958791001a172c80686f907be0af42e78017010603c419c8267095a183405d842f25523cda006c00307ce0f9400a801b22ae185c002810f0dea00bc25c94db0e5600d407c809b0d36003201ac00307ce0f9400a801b22ae185c002810f0dea00bc25c94db0e56020c07880c70ec202349b1800d8176003200dc0150006001400d8021011e25c2010c47f01660c7a00dc01500060f7c00b83e70dea0f940418081005e0014395876f0dee0274633401580060f9c1ef802f0102001425e801500ba17140234003810200bc002801b07ba00848948003098a12f400a803508ee14ec47889ff016600e201ac005036629aa001c01b010200848948005000600d401d846f00ea508c4b8403b806a000c00d8081004244a404180050642027452740358006006c1ee85428007006c0408021225215cc2b4912b07ba1bd41ec802f000a12e4001807306421cac5e5807f01e2026c01a807901760b6c0af86af1e79008600d83dd000a1b7430f852f079a00ec01f804b00420c8416c4021a682) (q (ReplayFast.packedGroup 5 0x508c66b80fd01f216e40d8812b005e312c092800b0e76349c348806f00ca0c5409684cf1f85002e08986188013001c004800b0166335c01c400b800e002432384770c3e144c00180870016196c32e800d010223c401c8317056a044c07884c7036d003600184770c3e021c07d83f107da0a2426b8113078617142b4856b01ba1912005c003000e11dc30f8087005e002c001802f01f60014253800708ee187c04385130cb2044c2e280dd00da127c943871f0026125443d400988ee187c0018005083a14d425e849f005e1adc8919287010a45ac1bc85c8800f000c00280070012016c20e84bd0f62127c01786b7010a043c1f080412be5002e03b86688013001c07e802f097a016a003c003000a001c07e800b01da43cc04d801f0dba0194876814d081a0022003c0070017001400190f3001600044b8400b8016000c002876f0052005c04386a501c616ca005c00321e603b4002897100ca1dbc01480170d4a3fa2003c0990006001407690f304961c3c14a837b003e07ac876800701e24f9410f8c490dba01940a68019001300c477e4007800603b400f90f321da07ac14a870f0496026400280070df2002427286dd0e0a12ca004c005029a00643dc4007800603b4387801f21e643b414a824b01320014071814d003221ea001c005000603ec07e808b000e03bc038800900ee198c00580bb0016000c07d80fd0116001400380ef00e200241f8807702260c8433180b3077e26b2005c00301f603f40458005000e03bc038800907e201dc08984d70642198c0a0822926361a3c3b5800f024e0a8429d80b32b720efc50483a919b5002600180fb000a001c0a080fd011608a498d80ef0d1e0024005800d019a003c07184d7261e049c2898d4726821a842528010801b0034005800301f603f40458005000e0504114868f017626b423b857d0c3e1de400a812b09ae08d200ac005000e002c00680bb08ee187c199800301f603f4045822926821a8409c8efc801b002c002810f000603ec07e808b000e03bc038801704524c6c07a84bd0b0e1bec057800d1636448c3c485130cd60de42528011085a3bba008cedf1ada3bac79e82030819003600180fd000a002c03080fb0116001c0a082290d1e0032007c09302b6055a005c05b0016000c07e8009001e0c5418b85e501ea03ec0458005000e03bc0388229263611dc30f821700220b3400a801b1df2056c24a8dce8037004c78c4015800603ec07e808b000a001c0778071002e08a42168eef0027056c6c74011a97e1a74310400f8a76016a005c00301f603f40458005000e03bc0388017001614ec05a876e80170014003879f0006) (ReplayFast.packedGroup 4 0x4400584c706ba004c1bc8395000a003c26c8ff6801f000c261821300160d74076837b21e243cc0088013001e45dc001800b0ac20e5434584d9126a000c000843b2365004e00184e50986138c0064011800613944b3400fa682002a006c00d094a000c4b3400d8d420632002c003000a002433684bd001a004438381290b22003c3468a968023001400484bd06f610da007c0052a1a0022006c0610011002e00184c30e4d002600180090e4d00160018005014e130c00586bb0d26156c39284bd072e0df426a947d022e129c21b898d02da04a4346800d067a24f44ae89470b22243c2b78932801b0f9c70c83890c69002e00280098006029c0a84007800611f2002c005097a0e5c003859306ba144c1ca837906d2129477f40078006084a002c7270007000c0038009001600142e2808101f60374076400b801600243d48002800b001c004800301da00142c2801f06250016089800b0012000c00384770c3e021c00283f10112150a002c0030012001c08990f1001a02ac00584770c3e021c00283c31dae0fa2002c081000e044c38c86f9094e003404f800b001211dc30f8513000600140e3837328421ca442887691ee2403418281be801b002c0048007220a15542f681130a85002e0048003000e11dc30f853b000a00dc9f380b30dc6))) (q (ReplayFast.packedGroup 3 0x34071855c8017000c002800712ba25b42fe879b12ca19e436887fb0f1a00244b08739013215544878357051d001e000863300020014001800b070e11c4007800701c6126437b85bf0d6a0e0411e80ed0d420762007c003124a06cc005c00312a61b74000800300161b344b7400b8006259c00789650016243c2be90b7021a0afc49e400f8002147a006c00304a20032005c3570f45000600184c30426000c008800b098e00144b6800f0afa15540218015047a24d42f0801709721364000907d09fe1d7420d843a8003000c0088013000a002c201851b05320004a6d843b03a641fa00bc0110016004c1bc9122802b) (q (ReplayFast.packedGroup 1 0xc0028009001612e44b7800712ba25b42fe89650cf21b443fc8709099a252468f89348017000c004800b12de0d7cabe800100060024005896f0e4a) (ReplayFast.packedGroup 0 0x10a3e000c004800b097225bc003800501864d040be890e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36754 : (runProg 6 (evenMask 217) (s36754,get4 s36754 0) p36754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h24 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R (R Z7674 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z991,(R Z5199 u84 84),Z991,Z991⟩,⟨Z1925,(R (R Z5907 u24 24) u88 88),Z1925,Z1925⟩,⟨Z2750,(R Z7030 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u100 Z174 100),(R Z4306 u84 84),(R Z7799 u104 104),(R u100 Z174 100)⟩,⟨Z1316,(R Z5316 u84 84),Z1316,Z1316⟩,⟨Z2184,Z6350,Z2184,Z2184⟩,⟨Z2979,Z7220,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4732 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),Z5479,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2324 109),(R Z6603 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5067,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),(R Z5681 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3642,Z7558,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4128 u84 84),(R Z7697 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R Z5227 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1972 u104 104),Z6012,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z7092,Z2779,Z2779⟩⟩,⟨⟨Z276,(R (R Z4366 u63 63) u127 127),Z7830,Z276⟩,⟨Z1347,(R Z5357 u84 84),Z1347,Z1347⟩,⟨Z2223,Z6440,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z7245,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z504,(R Z4780 u8 8),Z504,Z504⟩,⟨(R u29 Z1477 29),Z5526,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6648,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z7373 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z767,Z5093,Z767,Z767⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),Z6830,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,Z7583,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4174,Z7716,(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),(R Z5260 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2051 u36 36),Z6088,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7121,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z295,Z4518,Z295,Z295⟩,⟨Z1385,(R (R Z5391 u84 84) u103 103),Z1385,Z1385⟩,⟨(R u12 Z2246 12),(R (R Z6472 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7280,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4825 u8 8) u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1498 93),Z5577,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),(R Z6706 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3498,Z7395,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5139,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1758,(R (R Z5801 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u49 Z2588 49),Z6865,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3762,(R (R Z7639 u24 24) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4236,Z7754,(R u1 Z103 1)⟩,⟨Z1194,(R Z5290 u103 103),Z1194,Z1194⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨(R Z2888 u88 88),(R (R Z7176 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z340,(R Z4630 u103 103),Z340,Z340⟩,⟨Z1410,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6520,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3199,Z7317,Z3199,Z3199⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6767 u24 24) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3574,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R Z932 u84 84),Z5173,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1858 100),Z5839,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u60 Z2646 60),(R (R Z6978 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3854,(R (R Z7658 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3986 u8 8) u84 84),(R (R Z7678 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z998,(R Z5204 u84 84),Z998,Z998⟩,⟨Z1940,Z5966,Z1940,Z1940⟩,⟨Z2764,(R (R Z7056 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z195 1),Z4318,(R Z7808 u104 104),(R u1 Z195 1)⟩,⟨Z1328,(R Z5325 u84 84),Z1328,Z1328⟩,⟨Z2188,Z6374,Z2188,Z2188⟩,⟨(R Z2993 u124 124),(R (R (R Z7230 u24 24) u88 88) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4760 u8 8) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5489,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2329,(R Z6612 u104 104),Z2329,Z2329⟩,⟨Z3333,Z7349,Z3333,Z3333⟩⟩,⟨⟨Z671,(R (R Z5072 u63 63) u127 127),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5692 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2522,Z6814,Z2522,Z2522⟩,⟨Z3651,(R (R Z7568 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,Z7703,(R u1 Z36 1)⟩,⟨Z1112,(R Z5239 u103 103),Z1112,Z1112⟩,⟨(R Z1976 u104 104),(R Z6028 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2783,(R Z7099 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z283,Z4402,Z7840,Z283⟩,⟨Z1353,(R Z5366 u84 84),Z1353,Z1353⟩,⟨Z2231,(R Z6448 u64 64),Z2231,Z2231⟩,⟨(R u60 Z3054 60),(R Z7256 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4787 u8 8) u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z6660,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3456,Z7378,Z3456,Z3456⟩⟩,⟨⟨(R Z774 u80 80),Z5100,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6834,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3719,(R Z7608 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4186 u63 63) u127 127),Z7721,(R u65 Z69 65)⟩,⟨(R Z1147 u88 88),Z5264,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6114,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2841,Z7138,Z2841,Z2841⟩⟩,⟨⟨Z299,Z4534,Z299,Z299⟩,⟨Z1391,(R Z5398 u84 84),Z1391,Z1391⟩,⟨(R u60 Z2254 60),(R (R Z6480 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7288,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4837 u8 8) u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6720,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3530,Z7495,Z3530,Z3530⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5143,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5810 u63 63) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2602 113),Z6874,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3773,(R (R Z7643 u24 24) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4252 u63 63) u127 127),(R Z7769 u104 104),(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z5294,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2162,Z6212,Z2162,Z2162⟩,⟨(R (R Z2892 u88 88) u104 104),Z7183,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z349 u103 103),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1414,Z5439,Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z6548,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3208,Z7325,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1535 93),Z5643,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z6772,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3594,Z7517,Z3594,Z3594⟩⟩,⟨⟨Z941,Z5179,Z941,Z941⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5846 u63 63) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6991 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3861,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4016 u8 8),(R (R Z7682 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z1005,Z5211,Z1005,Z1005⟩,⟨Z1956,(R (R Z5984 u24 24) u88 88),Z1956,Z1956⟩,⟨Z2771,Z7066,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),(R Z4340 u103 103),(R Z7815 u104 104),(R u65 Z232 65)⟩,⟨Z1335,(R Z5340 u84 84),Z1335,Z1335⟩,⟨Z2199,(R (R Z6401 u24 24) u88 88),Z2199,Z2199⟩,⟨Z2997,(R (R Z7234 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4768 u8 8) u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5499,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),(R Z6620 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z7362 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z718 u80 80),(R Z5077 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5704 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2526 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,(R (R Z7572 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R Z7708 u104 104),(R u1 Z41 1)⟩,⟨Z1120,Z5245,Z1120,Z1120⟩,⟨Z1987,Z6046,Z1987,Z1987⟩,⟨Z2787,(R (R Z7111 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z287,Z4446,(R Z7850 u64 64),Z287⟩,⟨Z1357,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1357,Z1357⟩,⟨Z2237,(R (R Z6456 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u60 Z3061 60),(R Z7269 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4795 u8 8) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),(R Z5560 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6680,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,(R Z7382 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z781 16),Z5116,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1737,Z5745,Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z6838 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3735,Z7618,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4194,(R Z7731 u64 64),Z88⟩,⟨(R Z1170 u24 24),Z5280,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2116 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7153,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4552 u63 63) u127 127),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1395,(R Z5403 u84 84),Z1395,Z1395⟩,⟨Z2269,(R (R Z6488 u24 24) u88 88),Z2269,Z2269⟩,⟨(R Z3179 u64 64),(R Z7292 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4854 u8 8),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),Z5602,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2453 16),(R (R Z6752 u24 24) u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3538,(R (R Z7503 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z900,Z5158,Z900,Z900⟩,⟨(R u100 Z1801 100),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2612 113),(R Z6880 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3799,(R (R Z7648 u24 24) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4265 u84 84),Z7778,(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),Z5301,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z7187 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R (R Z4670 u63 63) u127 127),Z380,Z380⟩,⟨(R u12 Z1419 12),(R (R Z5453 u63 63) u127 127),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),(R Z6568 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R (R (R Z7335 u24 24) u88 88) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z5057 u84 84),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1556 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6777,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3618,Z7533,Z3618,Z3618⟩⟩,⟨⟨Z979,Z5185,Z979,Z979⟩,⟨(R (R u100 Z1869 100) u104 104),Z5853,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2714 113),(R Z7000 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3868,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4046 u8 8) u63 63) u127 127),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5217,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R Z6000 u104 104),Z1968,Z1968⟩,⟨Z2775,Z7086,Z2775,Z2775⟩⟩,⟨⟨Z247,Z4350,Z7821,Z247⟩,⟨Z1343,(R Z5350 u84 84),Z1343,Z1343⟩,⟨Z2212,Z6426,Z2212,Z2212⟩,⟨Z3041,(R Z7240 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z492,(R Z4775 u8 8),Z492,Z492⟩,⟨(R u29 Z1469 29),(R (R Z5508 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6630,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3359,Z7366,Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z5083 u84 84),Z722,Z722⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5727 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3689,(R (R Z7576 u24 24) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4164,Z7712,(R u1 Z45 1)⟩,⟨Z1138,(R Z5250 u103 103),Z1138,Z1138⟩,⟨Z2032,Z6060,Z2032,Z2032⟩,⟨Z2820,(R (R Z7115 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨Z291,(R (R Z4466 u63 63) u127 127),Z291,Z291⟩,⟨Z1380,(R Z5385 u84 84),Z1380,Z1380⟩,⟨Z2241,(R (R (R Z6464 u24 24) u88 88) u104 104),Z2241,Z2241⟩,⟨(R u60 Z3068 60),Z7274,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z531,(R Z4809 u8 8),Z531,Z531⟩,⟨(R u93 Z1494 93),(R (R Z5571 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),Z6696,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3489,Z7389,Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z5126 u63 63) u127 127),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u100 Z1752 100),(R (R Z5752 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2577 49),(R Z6856 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3758,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4224 u103 103),(R Z7746 u104 104),(R u1 Z92 1)⟩,⟨Z1190,(R Z5285 u103 103),Z1190,Z1190⟩,⟨Z2133,(R Z6140 u104 104),Z2133,Z2133⟩,⟨Z2867,Z7159,Z2867,Z2867⟩⟩,⟨⟨Z329,Z4608,Z329,Z329⟩,⟨Z1406,(R Z5410 u84 84),Z1406,Z1406⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6502 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3183,Z7313,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z569 12),(R Z4872 u8 8),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),Z5621,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),Z6759,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3564,(R (R Z7507 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z926,(R Z5166 u103 103),Z926,Z926⟩,⟨(R u100 Z1848 100),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2616 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3828,(R (R Z7653 u24 24) u88 88),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z139,(R Z4288 u84 84),(R Z7795 u64 64),Z139⟩,⟨(R u93 Z1293 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2177,Z6272,Z2177,Z2177⟩,⟨(R u60 Z2958 60),Z7212,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4704,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5463 u63 63) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2320 109),Z6588,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7339 u24 24) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z589 12),Z5061,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1580 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6800,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3633,(R Z7551 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5192 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1905 109),Z5864,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z7017,Z2731,Z2731⟩,⟨Z3876,(R (R Z7670 u24 24) u88 88),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u8 8),(R (R Z7675 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z992,(R (R Z5200 u84 84) u103 103),Z992,Z992⟩,⟨Z1930,Z5942,Z1930,Z1930⟩,⟨Z2754,(R Z7035 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u100 Z180 100),(R Z4308 u84 84),(R Z7801 u104 104),(R u100 Z180 100)⟩,⟨Z1321,(R Z5318 u84 84),Z1321,Z1321⟩,⟨Z2185,(R (R Z6354 u24 24) u88 88),Z2185,Z2185⟩,⟨Z2982,(R (R Z7227 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),(R Z4751 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5480 u63 63) u127 127),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2325 109),(R Z6604 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7345 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5068,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z5682 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6807,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,Z7561,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,Z7698,(R u65 Z32 65)⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨(R Z1973 u104 104),Z6016,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2780,Z7093,Z2780,Z2780⟩⟩,⟨⟨Z277,(R (R Z4368 u63 63) u127 127),(R Z7831 u64 64),Z277⟩,⟨Z1348,(R Z5358 u84 84),Z1348,Z1348⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z7246,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z505,(R Z4782 u8 8),Z505,Z505⟩,⟨(R u29 Z1483 29),Z5527,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z6650 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3433,(R Z7375 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z771 u80 80),Z5096,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5734,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6831 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3715,(R Z7587 u64 64),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R Z7717 u64 64),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5261,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6092,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7124,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z296,(R Z4524 u103 103),Z296,Z296⟩,⟨Z1388,(R (R Z5392 u84 84) u103 103),Z1388,Z1388⟩,⟨(R u60 Z2248 60),(R (R Z6474 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7282 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z556,(R Z4827 u8 8),Z556,Z556⟩,⟨(R u93 Z1499 93),Z5579,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z6708 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,(R Z7397 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5140 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,(R (R Z5806 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2589 49),Z6867,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3763,(R (R Z7640 u24 24) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R Z7758 u64 64),(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2157,(R (R Z6186 u24 24) u88 88),Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),Z7177,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z343,(R Z4633 u103 103),Z343,Z343⟩,⟨Z1411,(R (R Z5430 u63 63) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z6532 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3204,(R Z7319 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u12 Z574 12),(R Z4887 u8 8),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1532 93),Z5636,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6768,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3578,Z7513,Z3578,Z3578⟩⟩,⟨⟨(R Z933 u84 84),Z5174,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2651 u36 36),(R (R Z6979 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3858,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3992 u8 8),(R (R Z7679 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z999,(R Z5206 u84 84),Z999,Z999⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨Z2768,Z7059,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z4326,(R (R Z7811 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1329,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1329,Z1329⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨(R Z2994 u124 124),(R (R Z7231 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,(R Z4761 u8 8),Z455,Z455⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5493 u63 63) u127 127),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2330 45),(R Z6614 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z7351,Z3335,Z3335⟩⟩,⟨⟨(R u16 Z682 16),(R Z5074 u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1639,Z5693,Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R (R Z6818 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3672,(R (R Z7569 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4140,(R Z7704 u64 64),(R u1 Z37 1)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z1980,Z6030,Z1980,Z1980⟩,⟨Z2784,Z7103,Z2784,Z2784⟩⟩,⟨⟨Z284,Z4416,(R Z7841 u64 64),Z284⟩,⟨Z1354,(R Z5367 u84 84),Z1354,Z1354⟩,⟨Z2233,(R (R Z6450 u24 24) u88 88),Z2233,Z2233⟩,⟨(R u60 Z3055 60),Z7262,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4791 u8 8) u84 84) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5551 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z6664,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3458,Z7379,Z3458,Z3458⟩⟩,⟨⟨Z776,(R (R Z5101 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1733 u36 36),Z5739,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2555 113),Z6835,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4188 u63 63) u127 127),(R Z7722 u64 64),(R u65 Z70 65)⟩,⟨Z1148,Z5266,Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z6116,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,Z7143,Z2843,Z2843⟩⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨Z1392,(R Z5399 u84 84),Z1392,Z1392⟩,⟨(R u12 Z2255 12),(R (R Z6482 u24 24) u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7289 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4838 u8 8),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),Z5587,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R (R Z6736 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3531,Z7496,Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5144,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5813 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2603 113),Z6875,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3793,(R (R (R Z7644 u24 24) u88 88) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4254 u84 84),(R Z7774 u104 104),(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z5296,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2164,Z6216,Z2164,Z2164⟩,⟨(R u49 Z2895 49),Z7184,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4656,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u12 Z1416 12),Z5441,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),Z6560,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,Z7328,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4899 u8 8),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1536 93),Z5645,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),Z6774,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7519,Z3613,Z3613⟩⟩,⟨⟨Z959,Z5181,Z959,Z959⟩,⟨(R (R u100 Z1866 100) u104 104),Z5848,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2682 49),Z6994,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3863,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4020 u8 8) u103 103),(R (R Z7683 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z1009,Z5213,Z1009,Z1009⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨Z2772,(R (R Z7083 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z233 65),Z4342,(R (R Z7816 u64 64) u104 104),(R u65 Z233 65)⟩,⟨Z1336,(R Z5341 u84 84),Z1336,Z1336⟩,⟨Z2205,(R (R Z6402 u24 24) u88 88),Z2205,Z2205⟩,⟨(R Z2998 u124 124),(R (R Z7235 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4769 u8 8),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5501,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2334 45),(R Z6622 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,Z7363,Z3352,Z3352⟩⟩,⟨⟨(R Z719 u80 80),(R Z5079 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5707 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3684,(R (R Z7573 u24 24) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4156,(R Z7709 u104 104),(R u1 Z42 1)⟩,⟨Z1127,(R (R Z5246 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1996,Z6052,Z1996,Z1996⟩,⟨Z2797,(R (R Z7112 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z288,Z4450,(R Z7851 u64 64),Z288⟩,⟨Z1358,(R (R Z5382 u84 84) u103 103),Z1358,Z1358⟩,⟨Z2238,(R (R Z6458 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u60 Z3062 60),(R (R Z7271 u64 64) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4797 u8 8) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),(R Z5561 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2381,Z6690,Z2381,Z2381⟩,⟨Z3464,Z7384,Z3464,Z3464⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5120,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u100 Z1749 100),(R (R Z5746 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2574,Z6844,Z2574,Z2574⟩,⟨Z3737,(R Z7632 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4210,(R Z7732 u64 64),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),Z5281,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7154,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4592 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1396,(R Z5404 u84 84),Z1396,Z1396⟩,⟨(R u100 Z2270 100),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3180 u64 64),(R (R Z7308 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z564,(R (R (R Z4858 u8 8) u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1508 29),Z5603,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),Z6753,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3540,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z906,Z5161,Z906,Z906⟩,⟨(R Z1817 u103 103),(R Z5824 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6916 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3800,(R (R Z7650 u24 24) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4278 u84 84),Z7780,(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2174,(R (R Z6246 u24 24) u88 88),Z2174,Z2174⟩,⟨(R u113 Z2933 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4672 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1420 60),Z5455,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),(R Z6572 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,(R (R Z7336 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z5058,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6793,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3619,Z7535,Z3619,Z3619⟩⟩,⟨⟨Z980,(R (R Z5186 u63 63) u127 127),Z980,Z980⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z5856 u63 63) u127 127),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2719 113),(R Z7009 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3873,(R (R Z7667 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4048 u8 8) u63 63) u127 127),Z7690,(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6004,Z1969,Z1969⟩,⟨Z2776,Z7088,Z2776,Z2776⟩⟩,⟨⟨Z267,Z4352,Z7823,Z267⟩,⟨Z1344,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1344,Z1344⟩,⟨Z2214,Z6432,Z2214,Z2214⟩,⟨Z3045,Z7241,Z3045,Z3045⟩⟩,⟨⟨Z495,(R (R Z4776 u8 8) u103 103),Z495,Z495⟩,⟨(R u29 Z1471 29),Z5516,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6632,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,Z7368,Z3373,Z3373⟩⟩,⟨⟨Z724,(R Z5084 u84 84),Z724,Z724⟩,⟨Z1659,(R Z5728 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2531 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3690,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4168,Z7713,(R u65 Z62 65)⟩,⟨Z1139,Z5254,Z1139,Z1139⟩,⟨Z2033,(R Z6070 u104 104),Z2033,Z2033⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z292,(R (R Z4468 u63 63) u127 127),Z292,Z292⟩,⟨Z1381,(R Z5386 u84 84),Z1381,Z1381⟩,⟨Z2242,(R (R Z6466 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u60 Z3072 60),Z7275,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z550,(R Z4811 u8 8),Z550,Z550⟩,⟨(R u93 Z1495 93),Z5573,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6698 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R Z7391 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5127,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u100 Z1753 100),(R Z5792 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2578 49),(R Z6858 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3759,(R (R Z7636 u24 24) u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4228,(R (R Z7747 u64 64) u104 104),(R u1 Z99 1)⟩,⟨Z1191,(R Z5286 u103 103),Z1191,Z1191⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨Z2868,Z7164,Z2868,Z2868⟩⟩,⟨⟨Z331,Z4616,Z331,Z331⟩,⟨Z1407,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z6504 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,Z7314,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4874 u8 8),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1528 93),Z5623,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6760,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3566,(R (R Z7508 u24 24) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z927,(R Z5168 u103 103),Z927,Z927⟩,⟨(R u100 Z1852 100),(R Z5833 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2617 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3829,(R (R Z7654 u24 24) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,(R Z4290 u84 84),(R Z7796 u64 64),Z141⟩,⟨(R u93 Z1299 93),Z5308,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2178,Z6284,Z2178,Z2178⟩,⟨(R u60 Z2959 60),(R Z7214 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4708 u63 63) u127 127),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1425 12),Z5474,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3314 u127 127),(R (R Z7340 u24 24) u88 88),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z618,Z5062,Z618,Z618⟩,⟨(R u93 Z1581 93),Z5674,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3635,Z7552,Z3635,Z3635⟩⟩,⟨⟨(R Z985 u84 84),(R Z5193 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5865 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z7022,Z2734,Z2734⟩,⟨Z3877,(R (R Z7671 u24 24) u88 88),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3982 u8 8),(R (R Z7676 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z993,(R Z5202 u84 84),Z993,Z993⟩,⟨Z1936,Z5956,Z1936,Z1936⟩,⟨Z2762,Z7039,Z2762,Z2762⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7803 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1322,(R Z5322 u84 84),Z1322,Z1322⟩,⟨Z2186,(R (R Z6356 u24 24) u88 88),Z2186,Z2186⟩,⟨Z2990,(R (R Z7228 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R Z4755 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1430 12),(R Z5484 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2326 109),(R Z6608 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7346,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5069,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1604 u127 127),(R (R (R Z5686 u63 63) u103 103) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2520 113),Z6812,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3645,(R Z7565 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,Z7700,(R u65 Z34 65)⟩,⟨Z1095,(R (R Z5234 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1974 u104 104),Z6020,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2781,(R Z7094 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z281,Z4378,Z7837,Z281⟩,⟨Z1349,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1349,Z1349⟩,⟨Z2225,Z6444,Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7247 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R Z6652 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3434,(R (R Z7376 u64 64) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z772 u80 80),Z5097,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3716,(R Z7596 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4182,Z7719,(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5262,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6096,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7126,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z297,Z4526,Z297,Z297⟩,⟨Z1389,(R (R Z5393 u84 84) u103 103),Z1389,Z1389⟩,⟨(R u12 Z2249 12),(R (R Z6476 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3105,(R Z7286 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z557,(R Z4831 u8 8),Z557,Z557⟩,⟨Z1500,(R (R Z5580 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z6710 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3506,(R (R Z7489 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5141,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z6868 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3764,(R (R Z7641 u24 24) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4246,Z7759,(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z5292,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2159,(R (R Z6188 u24 24) u88 88),Z2159,Z2159⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7180 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z347,(R Z4636 u103 103),Z347,Z347⟩,⟨Z1412,Z5434,Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6536,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,(R (R Z7320 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z575 12),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1533 93),(R (R Z5637 u63 63) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6770,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3579,Z7515,Z3579,Z3579⟩⟩,⟨⟨Z934,Z5176,Z934,Z934⟩,⟨(R u100 Z1860 100),Z5843,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2660 100),(R (R Z6980 u24 24) u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3859,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u8 8),(R (R Z7680 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z1003,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1003,Z1003⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨Z2769,Z7061,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z4334,(R Z7813 u104 104),(R u65 Z226 65)⟩,⟨Z1330,(R (R Z5332 u84 84) u103 103),Z1330,Z1330⟩,⟨Z2197,Z6390,Z2197,Z2197⟩,⟨(R Z2995 u124 124),(R (R Z7232 u24 24) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z459,(R Z4763 u8 8),Z459,Z459⟩,⟨Z1440,Z5495,Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R Z6616 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7352 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z696,(R Z5075 u84 84),Z696,Z696⟩,⟨Z1645,(R (R Z5697 u63 63) u127 127),Z1645,Z1645⟩,⟨(R u49 Z2524 49),(R (R Z6819 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4144,(R Z7705 u104 104),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),Z5242,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1983,Z6036,Z1983,Z1983⟩,⟨Z2785,(R (R Z7107 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z285,(R (R Z4418 u63 63) u127 127),(R Z7845 u64 64),Z285⟩,⟨Z1355,(R Z5368 u84 84),Z1355,Z1355⟩,⟨Z2235,(R (R Z6452 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u60 Z3056 60),(R Z7264 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4792 u8 8) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1488 93),Z5554,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R Z6672 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3460,Z7380,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5110,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R Z1735 u36 36),(R (R Z5742 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),Z6836,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3724,Z7616,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4190 u84 84),Z7728,(R u65 Z71 65)⟩,⟨Z1167,(R (R Z5267 u63 63) u127 127),Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z6118,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2846,(R Z7145 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z320,Z4546,Z320,Z320⟩,⟨Z1393,(R Z5401 u84 84),Z1393,Z1393⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6484 u24 24) u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7290,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),Z5593,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2448 16),Z6746,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3533,(R (R Z7501 u24 24) u88 88),Z3533,Z3533⟩⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨(R u100 Z1799 100),(R (R Z5816 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2604 113),(R Z6877 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3794,(R (R Z7646 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4256 u84 84),Z7776,(R u65 Z125 65)⟩,⟨Z1254,(R (R Z5297 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2165,Z6224,Z2165,Z2165⟩,⟨(R u113 Z2921 113),Z7185,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4666,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u60 Z1417 60),(R (R Z5442 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),Z6564,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3304,(R (R Z7332 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1554 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6775,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩,⟨⟨Z960,(R (R Z5182 u63 63) u127 127),Z960,Z960⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5849 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2708 113),Z6995,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3864,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u8 8),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u65 Z25 65)⟩,⟨Z1042,(R Z5214 u103 103),Z1042,Z1042⟩,⟨Z1960,Z5996,Z1960,Z1960⟩,⟨Z2773,Z7084,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z239 65),Z4344,Z7818,(R u65 Z239 65)⟩,⟨Z1337,(R Z5345 u84 84),Z1337,Z1337⟩,⟨Z2209,(R (R Z6404 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2999,(R (R Z7236 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z478,(R Z4772 u8 8),Z478,Z478⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5502 u63 63) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2335 45),(R Z6624 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩,⟨⟨(R Z720 u80 80),(R Z5081 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5723,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z6823 u24 24) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3686,(R (R Z7574 u24 24) u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4160 u103 103),(R Z7710 u104 104),(R u1 Z43 1)⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨Z2001,(R (R Z6054 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2803,(R (R Z7113 u24 24) u88 88),Z2803,Z2803⟩⟩,⟨⟨Z289,Z4454,Z289,Z289⟩,⟨Z1359,(R Z5383 u84 84),Z1359,Z1359⟩,⟨Z2239,(R (R Z6460 u24 24) u88 88),Z2239,Z2239⟩,⟨(R u60 Z3066 60),Z7272,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6692,Z2382,Z2382⟩,⟨Z3465,Z7386,Z3465,Z3465⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5122,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u100 Z1750 100),Z5748,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2575,Z6849,Z2575,Z2575⟩,⟨Z3739,(R (R Z7633 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4212,(R Z7741 u104 104),(R u1 Z90 1)⟩,⟨Z1186,Z5283,Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z6136,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7155,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z325 u8 8),Z4596,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1400,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1400,Z1400⟩,⟨(R u100 Z2273 100),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3181 u64 64),Z7309,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R Z4868 u8 8) u103 103),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1509 29),Z5606,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,(R Z6756 u104 104),Z2467,Z2467⟩,⟨Z3542,(R (R Z7505 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z907,Z5163,Z907,Z907⟩,⟨(R u100 Z1846 100),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2614 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3826,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4280 u84 84),Z7785,(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),Z5303,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R Z6262 u104 104),Z2175,Z2175⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4692 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1421 12),Z5458,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z6584,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7337 u24 24) u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5059,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1565 29),Z5657,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3620,Z7536,Z3620,Z3620⟩⟩,⟨⟨Z981,Z5188,Z981,Z981⟩,⟨Z1871,(R (R Z5859 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2720 113),(R Z7010 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3874,(R (R Z7668 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4124,Z7694,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5220,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1970,Z6006,Z1970,Z1970⟩,⟨Z2777,Z7089,Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z4356,Z7824,(R Z270 u8 8)⟩,⟨Z1345,(R Z5352 u84 84),Z1345,Z1345⟩,⟨Z2219,Z6434,Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),Z7242,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z502,(R Z4777 u8 8),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),Z6636,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3375,(R Z7370 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z729 16),(R Z5086 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3691,Z7581,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4170,Z7714,(R u65 Z63 65)⟩,⟨Z1140,(R (R Z5257 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2038,Z6080,Z2038,Z2038⟩,⟨(R Z2835 u127 127),Z7119,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z293,(R (R Z4510 u63 63) u127 127),Z293,Z293⟩,⟨Z1383,(R Z5388 u84 84),Z1383,Z1383⟩,⟨Z2243,(R (R Z6468 u24 24) u88 88),Z2243,Z2243⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7277 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z551,(R (R (R Z4812 u8 8) u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1496 93),Z5575,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R Z6700 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,Z7393,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z793 16),Z5133,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u100 Z1754 100),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2579 49),(R Z6859 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3760,(R (R Z7637 u24 24) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4232,Z7749,(R u1 Z101 1)⟩,⟨Z1192,(R Z5287 u103 103),Z1192,Z1192⟩,⟨Z2150,Z6156,Z2150,Z2150⟩,⟨Z2871,(R Z7169 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z332,(R (R Z4618 u63 63) u127 127),Z332,Z332⟩,⟨Z1408,(R Z5413 u84 84),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3196,Z7315,Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1529 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2484 u80 80),Z6761,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3570,(R (R Z7509 u24 24) u88 88),Z3570,Z3570⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5171 u63 63) u103 103) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1853 100),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2626,(R (R Z6976 u24 24) u88 88),Z2626,Z2626⟩,⟨Z3830,(R (R Z7655 u24 24) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4294 u84 84),(R Z7797 u104 104),(R u12 Z149 12)⟩,⟨Z1304,(R (R Z5309 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2182,Z6287,Z2182,Z2182⟩,⟨(R u60 Z2962 60),(R (R Z7215 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4714,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z5475,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7341 u24 24) u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5064,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5675,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),Z6802,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3639,Z7555,Z3639,Z3639⟩⟩,⟨⟨(R Z986 u84 84),(R Z5194 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z5868 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R Z7026 u64 64),Z2748,Z2748⟩,⟨Z3878,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u8 8),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z997,(R Z5203 u84 84),Z997,Z997⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨Z2763,Z7054,Z2763,Z2763⟩⟩,⟨⟨Z194,(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7804 u104 104),Z194⟩,⟨Z1327,(R Z5323 u84 84),Z1327,Z1327⟩,⟨Z2187,Z6362,Z2187,Z2187⟩,⟨Z2991,(R (R Z7229 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),(R Z4757 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1431 60),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2328 109),(R Z6609 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,Z7348,Z3328,Z3328⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5071,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z5688,Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6813,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3649,(R (R Z7567 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4136,Z7701,Z35⟩,⟨Z1101,Z5236,Z1101,Z1101⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨Z2782,(R (R Z7095 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z282,Z4388,Z7838,Z282⟩,⟨Z1352,(R Z5364 u84 84),Z1352,Z1352⟩,⟨Z2230,(R Z6446 u64 64),Z2230,Z2230⟩,⟨(R Z3051 u127 127),Z7254,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4785 u8 8) u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3439,Z7377,Z3439,Z3439⟩⟩,⟨⟨(R Z773 u80 80),Z5098,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5737 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3718,Z7599,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4184,Z7720,(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z5263,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6100 u64 64),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2840,(R Z7127 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z298,Z4528,Z298,Z298⟩,⟨Z1390,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1390,Z1390⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6478 u24 24) u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7287,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z558,(R Z4836 u8 8),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),(R Z6712 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,Z7490,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5142,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u36 36),Z5809,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3767,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4250 u63 63) u127 127),(R Z7762 u64 64),(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z5293,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2160,(R Z6204 u104 104),Z2160,Z2160⟩,⟨(R (R Z2891 u88 88) u104 104),Z7181,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4644 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R u45 Z2307 45),(R Z6538 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3207,Z7321,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2505 49),(R Z6771 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩,⟨⟨Z936,(R (R Z5177 u63 63) u127 127),Z936,Z936⟩,⟨(R u100 Z1864 100),Z5845,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2666 100),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3860,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4006 u8 8),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨Z1949,(R (R Z5982 u24 24) u88 88),Z1949,Z1949⟩,⟨Z2770,Z7063,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),Z4336,(R (R Z7814 u64 64) u104 104),(R u65 Z227 65)⟩,⟨Z1333,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1333,Z1333⟩,⟨Z2198,(R Z6400 u64 64),Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R (R Z7233 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4767 u8 8) u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5498 u63 63) u127 127),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2332 45),(R Z6618 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3339,Z7360,Z3339,Z3339⟩⟩,⟨⟨Z714,(R Z5076 u84 84),Z714,Z714⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5701 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3677,(R (R Z7571 u24 24) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R Z7706 u104 104),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z5243,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1984,Z6038,Z1984,Z1984⟩,⟨Z2786,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z286,Z4442,(R Z7847 u64 64),Z286⟩,⟨Z1356,(R Z5369 u84 84),Z1356,Z1356⟩,⟨Z2236,(R (R Z6454 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u60 Z3060 60),(R Z7266 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z512,(R (R Z4793 u8 8) u84 84),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6676,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3462,Z7381,Z3462,Z3462⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5114 u63 63) u127 127),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1736 u36 36),Z5743,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2557 113),Z6837,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3733,(R Z7617 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z87,(R Z4192 u84 84),Z7730,Z87⟩,⟨(R Z1169 u24 24),Z5279,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2115 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,(R Z7150 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4550 u63 63) u127 127),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1394,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1394,Z1394⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z6486 u24 24) u88 88),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3158,(R Z7291 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z562 u76 76),(R Z4852 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z5601,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2450 16),Z6748,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3536,(R (R Z7502 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z894,(R (R Z5147 u63 63) u127 127),Z894,Z894⟩,⟨(R u100 Z1800 100),(R Z5819 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2605 113),Z6879,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3795,(R (R Z7647 u24 24) u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4262 u84 84),Z7777,(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),Z5299,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,(R Z6230 u64 64),Z2166,Z2166⟩,⟨(R u113 Z2927 113),Z7186,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4668,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R Z6566 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3305,(R (R Z7334 u24 24) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4903 u8 8) u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z5648,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z6776,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3617,Z7532,Z3617,Z3617⟩⟩,⟨⟨Z962,Z5183,Z962,Z962⟩,⟨(R u100 Z1868 100),(R (R Z5852 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2713 113),Z6999,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3866,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4044 u8 8),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R Z5998 u104 104),Z1967,Z1967⟩,⟨Z2774,Z7085,Z2774,Z2774⟩⟩,⟨⟨Z244,Z4346,Z7820,Z244⟩,⟨Z1342,(R Z5347 u84 84),Z1342,Z1342⟩,⟨Z2211,Z6422,Z2211,Z2211⟩,⟨(R u60 Z3009 60),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z491,(R Z4773 u8 8),Z491,Z491⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5505 u63 63) u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z7365,Z3357,Z3357⟩⟩,⟨⟨(R Z721 u80 80),(R Z5082 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5724 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3688,(R (R Z7575 u24 24) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4162,(R (R Z7711 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1131,Z5249,Z1131,Z1131⟩,⟨Z2003,(R (R Z6056 u24 24) u88 88),Z2003,Z2003⟩,⟨Z2817,(R (R Z7114 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z290,Z4462,Z290,Z290⟩,⟨Z1360,(R Z5384 u84 84),Z1360,Z1360⟩,⟨Z2240,(R (R (R Z6462 u24 24) u88 88) u104 104),Z2240,Z2240⟩,⟨(R u60 Z3067 60),Z7273,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z525,(R Z4804 u8 8),Z525,Z525⟩,⟨(R u93 Z1493 93),Z5567,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6694,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z7388,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z787 16),Z5125,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u100 Z1751 100),(R (R Z5749 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2576 49),Z6854,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3756,(R (R Z7634 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R Z7742 u104 104),(R u1 Z91 1)⟩,⟨Z1187,(R (R Z5284 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u109 Z2128 109),(R Z6138 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7156,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z328,Z4604,Z328,Z328⟩,⟨Z1403,(R Z5408 u84 84),Z1403,Z1403⟩,⟨(R u100 Z2279 100),Z6496,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3182 u64 64),Z7311,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4869 u8 8),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2473,Z6757,Z2473,Z2473⟩,⟨Z3543,(R (R Z7506 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z908,(R (R Z5164 u63 63) u127 127),Z908,Z908⟩,⟨(R u100 Z1847 100),(R Z5828 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2615 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3827,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4284 u84 84) u103 103),(R Z7790 u64 64),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),Z5305,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2176,Z6266,Z2176,Z2176⟩,⟨Z2946,Z7208,Z2946,Z2946⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4702,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1422 60),Z5460,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7338 u24 24) u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z585 12),Z5060,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1567 29),Z5658,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6795,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3632,Z7549,Z3632,Z3632⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5189 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u45 Z1873 45),(R (R Z5862 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2726 113),(R Z7011 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3875,(R (R Z7669 u24 24) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4126 u84 84),(R Z7696 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1971 u104 104),Z6008,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,Z7091,Z2778,Z2778⟩⟩,⟨⟨Z275,Z4362,Z7828,Z275⟩,⟨Z1346,(R Z5354 u84 84),Z1346,Z1346⟩,⟨Z2222,Z6436,Z2222,Z2222⟩,⟨(R (R Z3047 u124 124) u127 127),Z7243,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z503,(R Z4779 u8 8),Z503,Z503⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z6644,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R Z7371 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z750,(R (R (R Z5087 u63 63) u84 84) u127 127),Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5732,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,Z7582,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4172,Z7715,(R u65 Z64 65)⟩,⟨Z1141,Z5259,Z1141,Z1141⟩,⟨Z2044,Z6084,Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R Z7120 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z294,(R (R Z4512 u63 63) u127 127),Z294,Z294⟩,⟨Z1384,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1384,Z1384⟩,⟨(R u60 Z2245 60),(R (R Z6470 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7279,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4818 u8 8) u103 103),Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R Z5576 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6704,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,(R Z7394 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5137 u63 63) u127 127),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3761,(R (R Z7638 u24 24) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4234,Z7752,(R u1 Z102 1)⟩,⟨Z1193,(R Z5288 u103 103),Z1193,Z1193⟩,⟨Z2151,Z6170,Z2151,Z2151⟩,⟨Z2877,(R Z7172 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z334,(R (R Z4620 u63 63) u127 127),Z334,Z334⟩,⟨Z1409,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6518,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3198,Z7316,Z3198,Z3198⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4879 u8 8) u103 103),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6762,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3572,(R (R Z7510 u24 24) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z931 u84 84),Z5172,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1854 100),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2628,(R (R Z6977 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3831,(R (R Z7656 u24 24) u88 88),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4296 u84 84),(R Z7798 u104 104),(R (R Z164 u8 8) u36 36)⟩,⟨Z1307,(R (R Z5312 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2183,(R Z6292 u64 64),Z2183,Z2183⟩,⟨Z2965,Z7216,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4730 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1427 12),Z5476,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2323 109),(R Z6601 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3316 u124 124),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5065 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6803,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3641,Z7557,Z3641,Z3641⟩⟩,⟨⟨Z988,(R Z5197 u84 84),Z988,Z988⟩,⟨Z1924,(R (R Z5871 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2749,Z7027,Z2749,Z2749⟩,⟨Z3879,(R (R Z7673 u24 24) u88 88),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36754 ok36754)
