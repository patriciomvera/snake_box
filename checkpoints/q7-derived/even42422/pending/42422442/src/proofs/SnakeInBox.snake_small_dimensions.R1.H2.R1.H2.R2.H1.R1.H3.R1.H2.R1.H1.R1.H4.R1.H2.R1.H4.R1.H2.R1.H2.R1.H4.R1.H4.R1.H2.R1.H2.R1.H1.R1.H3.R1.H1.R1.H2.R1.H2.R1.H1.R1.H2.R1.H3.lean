import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28879 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 9371864809538799108124) (lf 7046750245) (lf 7046750245)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798663) (lf 130851816718356) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 117658348077086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1053954476615417994) (lf 8781289765007005958152) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735727) (lf 108863462883376) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 6420169582758764707864) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 8855401020266358947884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 101164197019656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365782) (lf 7305793448880598712356) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 123157382692916) (lf 499765) (lf 499765)) (node (lf 15101305045) (lf 118756651761676) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 135251742343216) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 7046897673) (lf 7084324430306089467934) (lf 7046897673) (lf 7046897673)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 8707754996888236507156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049477) (lf 900818892459933748) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 7084333445201925619756) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 9002686722688942260232) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107217) (lf 1507384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 9371657641756916432920) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8855301942174068244526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 9076734907762302648328) (lf 135804116164807) (lf 135804116164807)) (node (lf 134155989614776) (lf 6789194543922755797030) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 103364630315148) (lf 86871887822876) (lf 103364630315148) (lf 103364630315148)) (node (lf 4228309039) (lf 1144019866924613686) (lf 4228309039) (lf 4228309039)) (node (lf 123709890961617) (lf 114358739402766) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 118759604551736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 10201096216) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 7379508364282998194206) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 139652204838996) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194667) (lf 90170020102166) (lf 7584194667) (lf 7584194667))) (node (node (lf 86871016292486) (lf 954873083104755784) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362477613) (lf 963864884029079596) (lf 4362477613) (lf 4362477613)) (node (lf 7583965257) (lf 6493992579054663139336) (lf 7583965257) (lf 7583965257)) (node (lf 7986913395) (lf 129756331606096) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301511) (lf 7822203197156533583896) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 8265096203806836424750) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332377) (lf 7305550241306580729868) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 108862791794726) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 8264925057125391384604) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 1008922871206674486) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 6789194530728616263694) (lf 1990891) (lf 1990891)) (node (lf 3342661) (lf 9076843027138708570180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 7896071241543333707806) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 76974940848136) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152652) (lf 101166076067876) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10035389090457404407816) (lf 16107462768) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8707610875103090622472) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7231871364596804927524) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945346057) (lf 1143997876691976216) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 8855301945472603127860) (lf 516139) (lf 516139)) (node (lf 14564384921) (lf 8707601870102859120652) (lf 14564384921) (lf 14564384921)) (node (lf 3473693) (lf 101166881374256) (lf 3473693) (lf 3473693))) (node (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 1335429) (lf 1335429)) (node (lf 3825524745) (lf 131951865233436) (lf 3825524745) (lf 3825524745)) (node (lf 8412670172895966150788) (lf 117661166649416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 7305658332095684329492) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 7896161313535881281566) (lf 97318524477583) (lf 97318524477583)) (node (lf 1495254455284244548) (lf 6789068426640514777096) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 9372026984762366017710) (lf 129754184122416) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516071190675) (lf 85772107743256) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 8264952088618760306734) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798361) (lf 9002902910864219226148) (lf 16577798361) (lf 16577798361))) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 8265096207105371308084) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 81373390077966) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 8707746009480191049784) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786848186376) (lf 7822194193255813709854) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 40136939708425) (lf 7896161338824648720460) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 9003074038853966594068) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907278172292) (lf 548918) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 8264925065921484406828) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 96766150443016) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 127556503011396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 7084324427007554584600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 8265042160611307880494) (lf 31339772796967) (lf 31339772796967)) (node (lf 972895731106496662) (lf 9076770936559321677832) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089087) (lf 96768163708966) (lf 2089087) (lf 2089087))) (node (node (lf 990895282651824268) (lf 8855148809891132719132) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8523341871) (lf 1080973869248479286) (lf 8523341871) (lf 8523341871)) (node (lf 15101296848) (lf 130851414065166) (lf 15101296848) (lf 15101296848)) (node (lf 3350935) (lf 130854232637496) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 1144003925751349272) (lf 4765048839) (lf 4765048839)) (node (lf 90671650296583557193433100) (lf 9371756724247253647390) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 131956428636256) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584194605) (lf 7674674279463350894614) (lf 7584194605) (lf 7584194605))) (node (node (lf 783713206178758790) (lf 13690830915) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583834161) (lf 7527136367765052981292) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579145) (lf 7969732104954111623176) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880275) (lf 134154915053656) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532423) (lf 7379508360984463310872) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 8855446057362144362542) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691760790363645214744) (lf 8707538819708075819020) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293455) (lf 118758396592166) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 7527082315773431414812) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 1144031961552699446) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 7969786151448175050766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457353) (lf 8560226107782356140102) (lf 3457353) (lf 3457353)))) (node (node (node (lf 598025) (lf 963857187447791646) (lf 598025) (lf 598025)) (node (lf 8707709976289488486540) (lf 7527172388865490616350) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595131529) (lf 7674476113383164837896) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 127554355527716) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 7231916385199915925512) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975260727) (lf 8707610890496253411364) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48932092846101) (lf 8265006119719660945432) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 7896107282434980642868) (lf 1548467) (lf 1548467)) (node (lf 14564368585) (lf 6789194529629104635916) (lf 14564368585) (lf 14564368585)) (node (lf 3440927) (lf 8560172052492199690288) (lf 3440927) (lf 3440927))) (node (node (lf 3691307015) (lf 9371810766343270563868) (lf 3691307015) (lf 3691307015)) (node (lf 97926681079912863791333380) (lf 117660629778496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 8781623034677966864398) (lf 15906676901) (lf 15906676901)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 3288637449) (lf 8265105201110486532124) (lf 3288637449) (lf 3288637449)) (node (lf 127008023060679) (lf 8855392028460266979400) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 7231952420594004721684) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946263557) (lf 864786796906020910) (lf 1946263557) (lf 1946263557)) (node (lf 96218744414351) (lf 8265105202209998159902) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 9002677715489687502856) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 107764488110136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 9371648634557661675544) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 963865983540707374) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 7969885227341442498568) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443580601) (lf 118758262374436) (lf 16443580601) (lf 16443580601))) (node (node (lf 972878684850651272) (lf 8265105198911463276568) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 8855401024664405458996) (lf 12685058205) (lf 12685058205)) (node (lf 1040481) (lf 8781325797102559870990) (lf 1040481) (lf 1040481)) (node (lf 3375413) (lf 8560181064089500958776) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 711652308504789016) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 9371720695450234617886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745223) (lf 8265105227498765598796) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 107762206408726) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707908) (lf 123158389325878) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477615) (lf 7527082324569524437036) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 114358336749576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789224625) (lf 114362497499206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957885309060) (lf 7822194189957278826520) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 30239992635415) (lf 7896125293534955274286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 127552476479496) (lf 1777753) (lf 1777753)) (node (lf 17114775742) (lf 8560118003799113007142) (lf 17114775742) (lf 17114775742))) (node (node (lf 10671538318) (lf 7379472334386467536924) (lf 10671538318) (lf 10671538318)) (node (lf 17114341567) (lf 1008918473160097846) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 7305649321597894688782) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 8560181070686570725444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 963856087935901724) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 10603642910) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 8855446078252865290324) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 8560172038198548529174) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288457225) (lf 1144026466477916236) (lf 3288457225) (lf 3288457225)) (node (lf 132503030849709) (lf 8855301941074556616748) (lf 132503030849709) (lf 132503030849709)) (node (lf 131955422757064) (lf 90169080578056) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 130857722298476) (lf 2007157) (lf 2007157))) (node (node (lf 963853893275631750) (lf 8855247886883911794712) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526453) (lf 900818886352879668) (lf 12953526453) (lf 12953526453)) (node (lf 119311441764553) (lf 101164465455116) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490065) (lf 9003074048749571244070) (lf 3490065) (lf 3490065))) (node (node (lf 99517413499013) (lf 864776894657511452) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115624304816) (lf 109964048269376) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047258181) (lf 8560117990604973473806) (lf 7047258181) (lf 7047258181)) (node (lf 3244369) (lf 118760544075846) (lf 3244369) (lf 3244369)))) (node (node (node (lf 83572078723204) (lf 1008893184392585246) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060967) (lf 8265042151815214858270) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 6051171642093026263048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324271) (lf 101166210285606) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 1080981569252753494) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579237) (lf 123156845821996) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886656020) (lf 96766150443016) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 13798732086116386390102) (lf 8560081973902582349860) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10330573028832560988180) (lf 7822320290746845429784) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 112162266251316) (lf 1466539) (lf 1466539)) (node (lf 123709622395033) (lf 9002839847275296391180) (lf 123709622395033) (lf 123709622395033)) (node (lf 3162407) (lf 8560181059691454447664) (lf 3162407) (lf 3162407))) (node (node (lf 95668720124038) (lf 7896107269240841109532) (lf 95668720124038) (lf 95668720124038)) (node (lf 125907840344261) (lf 8265096213702441074752) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 7674521155976508391444) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3228003)))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 7046733833) (lf 9371954881531346681884) (lf 7046733833) (lf 7046733833)) (node (lf 963880284776317062) (lf 8855446071655795523656) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9076870068535266164902) (lf 8560117993903508357140) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217805837) (lf 1008901984982138926) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458745999) (lf 9371954882630858309662) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 7305586267904576503816) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 127555697705016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 7084261376612771282968) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 7527136368864564609070) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 108860778528776) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306679992) (lf 9003074047650059616292) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 156134677913620) (lf 6346391615862070296604) (lf 156134677913620) (lf 156134677913620)) (node (lf 4362592311) (lf 918839882200645686) (lf 4362592311) (lf 4362592311)) (node (lf 1040415) (lf 96766553096206) (lf 1040415) (lf 1040415)) (node (lf 3359031) (lf 9002947957855609290808) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 89620398653464) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 9371954907919625748556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 127553416003606) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961448981879698046982) (lf 1080969474624847936) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7583703087) (lf 8855247897879028072492) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 130851011411976) (lf 6510223437) (lf 6510223437)) (node (lf 1085498367919390896) (lf 135253218738246) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 6641611576436974796824) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 5460875833932270125068) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 9002893904764476096550) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 6641611578635998052380) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 14362001462) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 6494001589552452780046) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 9076734940747651481668) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 89620801306654) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 1144001175226859550) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 9371954913417183887446) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823949) (lf 8560226081394077073430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435924489) (lf 14362894422) (lf 5435924489) (lf 5435924489)) (node (lf 131953275027628) (lf 7896107278036934131756) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 1998964) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13745439023113) (lf 10200989720) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 1144013269854765108) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 127552744914956) (lf 15101272279) (lf 15101272279)) (node (lf 3490073) (lf 7305739412282139934768) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631049378) (lf 1008892084880850972) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 9371846814931498893376) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 7969876223440722624526) (lf 7852564517) (lf 7852564517)) (node (lf 3408215) (lf 8707836094666878156880) (lf 3408215) (lf 3408215)))) (node (node (node (lf 109961364447366) (lf 783720904101576748) (lf 109961364447366) (lf 109961364447366)) (node (lf 91276186993368266130636814) (lf 7896125284738862252062) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443753096) (lf 7231763262812585050120) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735787) (lf 127554489745446) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 15944596496403) (lf 1080987068958376032) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864357) (lf 8265096202707324796972) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 7969822176946659196936) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 8560118002699601379364) (lf 17114783959) (lf 17114783959))) (node (node (lf 101715094462613) (lf 112160387203096) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 8855355988668131672116) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 8560172032700990390284) (lf 1810643) (lf 1810643)) (node (lf 3457321) (lf 114361021104176) (lf 3457321) (lf 3457321))) (node (node (lf 1035923583015338118) (lf 112160655638556) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 8855446067257749012544) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567)) (lf 3228009))))) (node (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 3825606695) (lf 116558702215196) (lf 3825606695) (lf 3825606695)) (node (lf 7822338331541218279556) (lf 8855355999663247949896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 134150351650836) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 11543273516) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 123155906297886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (node (lf 140203773485231) (lf 114361021104176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465157) (lf 702645108377616408) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 8855446056262632734764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 7305793433487435923464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 9002893903664964468772) (lf 16577896681) (lf 16577896681))) (node (node (lf 119307280490633) (lf 117657945423896) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 131953475846196) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 8707908114877520871436) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 7305793459875714990136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606016802824) (lf 7379472335485979164702) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 44535120453701) (lf 123158993305676) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145191) (lf 8781541973183208931348) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093893) (lf 12080144436) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715618958) (lf 7527055302971760164908) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 82472499068936) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192107185) (lf 108864805060676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 6420241640352802766872) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 9371810776238875213870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 114358336749576) (lf 135804116164759) (lf 135804116164759)) (node (lf 25502318652) (lf 7969786164642314584102) (lf 25502318652) (lf 25502318652))) (node (node (lf 120956816359564) (lf 7822131141761518780444) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228309023) (lf 13422362678) (lf 4228309023) (lf 4228309023)) (node (lf 123709823844560) (lf 118756785979406) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391803) (lf 8707908139066776682552) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617368583) (lf 1008895936929988632) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 98966650126366) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333810761) (lf 123159664394326) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742765) (lf 6789149499130388987926) (lf 7315742765) (lf 7315742765))) (node (node (lf 95667109314694) (lf 1008916274136809539) (lf 95667109314694) (lf 95667109314694)) (node (lf 62126769446957) (lf 1008900880973873196) (lf 62126769446957) (lf 62126769446957)) (node (lf 7584096337) (lf 6789140484234552836104) (lf 7584096337) (lf 7584096337)) (node (lf 16577896691) (lf 1704016) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171548823) (lf 8264925054926368129048) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 8265105211006091182126) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 7969633027961332547596) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 114360350015526) (lf 3482023) (lf 3482023))) (node (node (lf 1368227) (lf 9371729701549977747484) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 1080980466318344246) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 7231916388498450808846) (lf 1925315) (lf 1925315)) (node (lf 3162439) (lf 127556503011396) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 10940039198) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 8265006123018195828766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455598217) (lf 6789032397843495747592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 108862657576996) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023082331226124) (lf 16107044931) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3691421747) (lf 7822338316140471222316) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 9002758780282980319240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 7305658340891777351716) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846103) (lf 7379562404179991855128) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 9371810779537410097204) (lf 417835) (lf 417835)) (node (lf 123709622493385) (lf 90169349013516) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490077) (lf 7305793455477668479024) (lf 3490077) (lf 3490077))) (node (node (lf 3691372583) (lf 7822284264148849655836) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 8855355995265201438784) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 7969930266636251168782) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 134154378182736) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 139648446742556) (lf 7046897703) (lf 7046897703)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 6789194534027151147028) (lf 15638257831) (lf 15638257831))) (node (node (lf 909820592747806859) (lf 1008913530458210348) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403519221927) (lf 8265096195010743402526) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495239061920055308) (lf 7305577260705321746440) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317913796782) (lf 130853695766576) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235091) (lf 7822122132363240767512) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 9371756733043346669614) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 9076680864566774104072) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577798329) (lf 108862657576996) (lf 16577798329) (lf 16577798329))) (node (node (lf 972878684850667668) (lf 8265096191712208519192) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 8855392017465150701620) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 8781316789903305113614) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 9002893914660080746552) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 7895981169550786134046) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 8265096220299510841420) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388489) (lf 90170020102166) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918820095354028164) (lf 117658683621430) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416622125) (lf 8855220876281263800364) (lf 35737416622125) (lf 35737416622125)) (node (lf 8117504253868195217548) (lf 101164197019656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 129755526299716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309074) (lf 7379472332187444281368) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772698647) (lf 8855337970971087274030) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270019068054) (lf 118756383326216) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1720444884563640382) (lf 7231952430489609371686) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 1144024264971190326) (lf 8523341855) (lf 8523341855)) (node (lf 15101264080) (lf 135249460641806) (lf 15101264080) (lf 15101264080)) (node (lf 3375425) (lf 134152767569976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 89620667088924) (lf 9597689991) (lf 9597689991)) (node (lf 90673421238059478307651620) (lf 864777994169139230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 99135164195684672269221896) (lf 139653010145376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722466349) (lf 8781478923887937257494) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1006739465) (lf 13691805772) (lf 1006739465) (lf 1006739465)) (node (lf 925745) (lf 105564659515436) (lf 925745) (lf 925745)) (node (lf 132506252353741) (lf 8560027915313891016712) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577880243) (lf 135254426697816) (lf 16577880243) (lf 16577880243))) (node (node (lf 711652314142883974) (lf 98966247473176) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825639449) (lf 9371954891426951331886) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210438467608) (lf 90169349013516) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3375377) (lf 8707908129171172032550) (lf 3375377) (lf 3375377))) (node (node (lf 3557138469) (lf 7896017197248293535772) (lf 3557138469) (lf 3557138469)) (node (lf 869299194305118384) (lf 1080987063388209206) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 8560081961807954444302) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 9076734941847163109446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899151881) (lf 963877533244899358) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 7969624018563054534664) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826572574823) (lf 129753378816036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 9371864818334892130348) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 7305703361494888349704) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826975162423) (lf 9002758795676143108132) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 48932092846089) (lf 8855301930079440338968) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 8265042163909842763828) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 7969786150348663422988) (lf 119311307448473) (lf 119311307448473)) (node (lf 3473695) (lf 107763951239216) (lf 3473695) (lf 3473695))) (node (node (lf 6912663591) (lf 7527172387765978988572) (lf 6912663591) (lf 6912663591)) (node (lf 97926681115941660810297348) (lf 123158187999296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 118756785979406) (lf 16443547845) (lf 16443547845)) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 7046832165) (lf 8855401011470265925660) (lf 7046832165) (lf 7046832165)) (node (lf 118210990497927) (lf 9371900862525073948744) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 7305739396888977145876) (lf 16577781959) (lf 16577781959))) (node (node (lf 3020136461) (lf 11678277678) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971431) (lf 8855401012569777553438) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 81372987424776) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 108863999754296) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657349) (lf 6346391613663047041048) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973625493) (lf 1008901980485500974) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 8560181037701221892104) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443449529) (lf 8707908128071660404772) (lf 16443449529) (lf 16443449529))) (node (node (lf 1286173) (lf 8855401009271242670104) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 9371909858729212428340) (lf 12684992669) (lf 12684992669)) (node (lf 794655) (lf 82472901722126) (lf 794655) (lf 794655)) (node (lf 3391797) (lf 9002902921859335503928) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 878288798956634136) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 783713200205316126) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 8855401037858544992332) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 108861718052886) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 139648916504630) (lf 1171471) (lf 1171471)) (node (lf 401455) (lf 98967589650476) (lf 401455) (lf 401455)) (node (lf 8707854109071898083468) (lf 118756383326216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919587536) (lf 118760544075846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 8264916047727113371672) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 8265060175009817395246) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 129751499767816) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114710206) (lf 8707691956389057855526) (lf 17114710206) (lf 17114710206))) (node (node (lf 12751986838) (lf 94568469331996) (lf 12751986838) (lf 12751986838)) (node (lf 12819226783) (lf 1080976068271767606) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 7969732108252646506510) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 108864805060676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 1008895937198424092) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 963857187447685150) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 9371954912317672259668) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873101) (lf 7674737329858134196246) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940873) (lf 14228414548) (lf 5435940873) (lf 5435940873)) (node (lf 132504104607919) (lf 7527172396562072010796) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430988) (lf 6494001586253917896712) (lf 131956429430988) (lf 131956429430988)) (node (lf 7852679253) (lf 135255768875116) (lf 7852679253) (lf 7852679253))) (node (node (lf 963857191877664902) (lf 9371756720948718764056) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622745) (lf 963869282075590708) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 108861046964236) (lf 14564384981) (lf 14564384981)) (node (lf 3408153) (lf 129753513033766) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 918820090991263772) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624272048) (lf 7822320312737077985344) (lf 106115624272048) (lf 106115624272048)) (node (lf 7047258149) (lf 101164599672846) (lf 7047258149) (lf 7047258149)) (node (lf 3391829) (lf 9076843028238220197958) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900803497552822404) (lf 1008913529518686238) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049810471) (lf 8855337962174994251806) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560226109437932765320) (lf 6124958618387998687240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438291503) (lf 108862791794726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 1144031964036055126) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 131952938975276) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530437) (lf 7231952413996934955016) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783987) (lf 96768029491236) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 8265042148516679974936) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 104466222563498) (lf 7822338320538517733428) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101272217) (lf 101164465455116) (lf 15101272217) (lf 15101272217)) (node (lf 3375401) (lf 108863462883376) (lf 3375401) (lf 3375401))) (node (node (lf 126455515504802) (lf 8265042150715703230492) (lf 126455515504802) (lf 126455515504802)) (node (lf 112713432342661) (lf 8855392024062220468288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 82473304375316) (lf 1892455) (lf 1892455)) (lf 3342691)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 3825606665) (lf 9372026939125384740892) (lf 3825606665) (lf 3825606665)) (node (lf 1035937878814244998) (lf 9371954905720602493000) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 8707691946493453205524) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 1008901980485607470) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 7674521149379438624776) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 129754720993336) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 7526983234382605828120) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 7969930263337716285448) (lf 135804250415315) (lf 135804250415315)) (node (lf 135256306548920) (lf 129753378816036) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 156134677913612) (lf 711654506655629340) (lf 156134677913612) (lf 156134677913612)) (node (lf 4362592303) (lf 12885426230) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 101164599672846) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 114361557975096) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 900809545872900120) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 7895990176750040891422) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 117661971955796) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 130851950936086) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 13423108168) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362477613) (lf 9371756731943835041836) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 134149546344456) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367650955440) (lf 1622086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47832447049751) (lf 783709901670432792) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 123156980039726) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 5534662810227242549260) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 7527055294175667142684) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 15033172022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 6789149494732342476814) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 107212987351070) (lf 13355901063) (lf 13355901063)) (node (lf 97318390243469) (lf 7379562407478526738462) (lf 97318390243469) (lf 97318390243469)) (node (lf 119310502125705) (lf 9372026971011221946454) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 129752439291926) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219405) (lf 15033172003) (lf 5436219405) (lf 5436219405)) (node (lf 1080969475564880044) (lf 8265042159511796252716) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309199059) (lf 7674593206973476683784) (lf 16309199059) (lf 16309199059)) (node (lf 16443662549) (lf 2015350) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 954846689523843096) (lf 31337759301653) (lf 31337759301653)) (node (lf 499763) (lf 7379562419573154644020) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 129751768203276) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 7674674293757002055728) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 1144000075715231772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 112163071557696) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8560172033800502018062) (lf 6778560549) (lf 6778560549)) (node (lf 3211609) (lf 118761215164496) (lf 3211609) (lf 3211609)))) (node (node (node (lf 109961364447364) (lf 94568939175980) (lf 109961364447364) (lf 109961364447364)) (node (lf 91277957943850287122169894) (lf 8265060166213724373022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 7305550239107557474312) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090799) (lf 1359910) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004465171) (lf 1144037459110920227) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 8855392013067104190508) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 8560117987306438590472) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 8707691955289546227748) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462601) (lf 8265060162915189489688) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 9371864822732938641460) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 7969885229540465754124) (lf 1810635) (lf 1810635)) (node (lf 3244331) (lf 8560262124484747264048) (lf 3244331) (lf 3244331))) (node (node (lf 3288653861) (lf 7822338307344378200092) (lf 3288653861) (lf 3288653861)) (node (lf 125908377247941) (lf 9371954901322555981888) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 114359142055956) (lf 7047274535) (lf 7047274535)) (lf 3309929))))) (node (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 3288653833) (lf 117658213859356) (lf 3288653833) (lf 3288653833)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1212436) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 954857689941966892) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 131951999451166) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 81372987424776) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 118759067680816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 7379400274593406222360) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 9371954890327439704108) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896665) (lf 107763145932836) (lf 16577896665) (lf 16577896665))) (node (node (lf 119309428007049) (lf 123155503644696) (lf 119309428007049) (lf 119309428007049)) (node (lf 499757) (lf 139650057355316) (lf 499757) (lf 499757)) (node (lf 15101304989) (lf 127552744914956) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 7674728341350577111096) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 10920940896786848202788) (lf 7527046288075924013086) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166964805) (lf 131955086458956) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789404873) (lf 7969930269934786052116) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 954862087988478004) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 7822203208151649861676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 90169080578056) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192074449) (lf 114362363281476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 6641602569237720039448) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 8560262102494514708488) (lf 135804116066455) (lf 135804116066455)) (node (lf 25502253116) (lf 8560081975002093977638) (lf 25502253116) (lf 25502253116))) (node (node (lf 120958896808084) (lf 7895918118056491204636) (lf 120958896808084) (lf 120958896808084)) (node (lf 8523341879) (lf 963880277192015926) (lf 8523341879) (lf 8523341879)) (node (lf 123709823844560) (lf 127552879132686) (lf 123709823844560) (lf 123709823844560)) (node (lf 3440955) (lf 9003074058645175894072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 7896017198347805163550) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852041) (lf 131955757547606) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194661) (lf 7969786155846221561878) (lf 7584194661) (lf 7584194661))) (node (node (lf 95668115988618) (lf 1008916280780783688) (lf 95668115988618) (lf 95668115988618)) (node (lf 7583703085) (lf 1080958476085542956) (lf 7583703085) (lf 7583703085)) (node (lf 12396716473473078755400) (lf 7231862342004387381256) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662547) (lf 127557845188696) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879239) (lf 9371729699350954491928) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 8855401021365870575662) (lf 3825655833) (lf 3825655833)) (node (lf 53332287234073) (lf 81373255860236) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 8560262118987189125158) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 7084360458003596869660) (lf 1400995) (lf 1400995)) (node (lf 1441187618913452080) (lf 1008923970718318646) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 7305703364793423233038) (lf 1925283) (lf 1925283)) (node (lf 3211591) (lf 9003074065242245660740) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204809) (lf 10603749406) (lf 204809) (lf 204809)) (node (lf 8707709976289488486564) (lf 8855301933377975222302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107668906181) (lf 7231754255613330292744) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994218401956012) (lf 114360215797796) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1225023082331226120) (lf 16107724912) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 7717953587) (lf 7896125292435443646508) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 91268592222216) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 7969741127546529169444) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371881738282) (lf 109963242962996) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101272277) (lf 6789149493632830849036) (lf 15101272277) (lf 15101272277)) (node (lf 3522845) (lf 7674728336952530599984) (lf 3522845) (lf 3522845))) (node (node (lf 3154436103) (lf 7896071240443822080028) (lf 3154436103) (lf 3154436103)) (node (lf 46734412161093) (lf 9371864829330008408128) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 8560226076996030562318) (lf 16443613413) (lf 16443613413)) (node (lf 3473761) (lf 127557845188696) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 8265096193911231774748) (lf 7046750217) (lf 7046750217)) (node (lf 12027736542807803314182) (lf 131954818023496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 7305703368091958116372) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1080958479508570156) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 8855392005370522796062) (lf 131404458762415) (lf 131404458762415)) (node (lf 1495254455284244492) (lf 7674512142180183867400) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 1144046262788374702) (lf 135251742343216) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 99516339626131) (lf 8264843990133075312664) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 900815587817996334) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 107761266884616) (lf 1761367) (lf 1761367)) (node (lf 16577667257) (lf 8560262117887677497380) (lf 16577667257) (lf 16577667257))) (node (node (lf 7969822186296669536392) (lf 8855392002071987912728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 9371900851529957670964) (lf 12953559197) (lf 12953559197)) (node (lf 1008927826794610844) (lf 82472901722126) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3408175) (lf 107764488110136) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8855392030659290234956) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 96767089967126) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 123151745204259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 107761266884616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856689) (lf 134153572876356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230218758660702340) (lf 7527046284777389129752) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424767508519) (lf 9371846805035894243374) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270018969750) (lf 9003056017858387312648) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17114775790) (lf 7674674288259443916838) (lf 17114775790) (lf 17114775790))) (node (node (lf 1288063580368977934) (lf 6420241642551826022428) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 13690830902) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1163278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 7674737355146901635140) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 90673421184014633310388236) (lf 900806791724974110) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 99135754491495030974873608) (lf 139654083887216) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7315693613) (lf 101165136543766) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288457229) (lf 954875282128011340) (lf 3288457229) (lf 3288457229)) (node (lf 7583834161) (lf 7822284272944942678060) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 8707601867903835865096) (lf 132506252353737) (lf 132506252353737)) (node (lf 16309182643) (lf 1769560) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 7822230218754297856024) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 9372026949020989390894) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210304249880) (lf 91268860657676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3408145) (lf 9003056034351061729318) (lf 3408145) (lf 3408145))) (node (node (lf 3557072901) (lf 8264952078723155656732) (lf 3557072901) (lf 3557072901)) (node (lf 869299194305118384) (lf 1144037459110920246) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315726437) (lf 8707655914397899292686) (lf 7315726437) (lf 7315726437)) (node (lf 3457357) (lf 114362497499206) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187370119) (lf 1008893184392323102) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 7822320294045380313118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 76974940848136) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856897071) (lf 1343524) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 1080980469741125716) (lf 12013707411) (lf 12013707411)) (node (lf 1089970077883973778) (lf 116559775957036) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 7969786148149640167432) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10330428896601853558792) (lf 9371810764144247308312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 8855337974269622157364) (lf 1564851) (lf 1564851)) (node (lf 14564368537) (lf 8707655913298387664908) (lf 14564368537) (lf 14564368537)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 109961632350236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 131954281152576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 127552879132686) (lf 16443547813) (lf 16443547813)) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 3825508361) (lf 9371909845535072895004) (lf 3825508361) (lf 3825508361)) (node (lf 127008023044231) (lf 8265105225299742343240) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781927) (lf 7674674278363839266836) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167620109) (lf 11677491246) (lf 5167620109) (lf 5167620109)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 82472499068936) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 114361557975096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025317) (lf 1144009971319881774) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 9002902895471056437256) (lf 65426780905495) (lf 65426780905495)) (node (lf 15638143161) (lf 9003056033251550101540) (lf 15638143161) (lf 15638143161))) (node (node (lf 1279055281468375052) (lf 8855446045267516456984) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 864795044384964764) (lf 8855446060660679245876) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1040471) (lf 90169483231246) (lf 1040471) (lf 1040471)) (node (lf 3424565) (lf 108863999754296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 774708756306296856) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 9371909871923351961676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 114359276273686) (lf 7315742763) (lf 7315742763))) (node (node (lf 3154239499) (lf 12886237248) (lf 3154239499) (lf 3154239499)) (node (lf 4362477615) (lf 7822230229749414133804) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 127556637229126) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 30238650343447) (lf 8855211858086892765208) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 9371864819434403758126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 130851011411976) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204243271870) (lf 9002839861568947552294) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12751986830) (lf 7895981168451274506268) (lf 12751986830) (lf 12751986830)) (node (lf 17114325167) (lf 1144026463994478646) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 8560027918612425900046) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 7969930296323065118788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 1008913529384468508) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 1008893184392478750) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311039013063) (lf 9372026969911710318676) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507057873069) (lf 8560181045397803286550) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5436219407) (lf 14227767363) (lf 5436219407) (lf 5436219407)) (node (lf 132504104607917) (lf 109962706092076) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430984) (lf 6789149491433807593480) (lf 131956429430984) (lf 131956429430984)) (node (lf 7852679221) (lf 1933420) (lf 7852679221) (lf 7852679221))) (node (node (lf 963857191810515078) (lf 864774695634255896) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526425) (lf 1008905279020384308) (lf 12953526425) (lf 12953526425)) (node (lf 119311441764505) (lf 114358605185036) (lf 119311441764505) (lf 119311441764505)) (node (lf 3424537) (lf 134151559610406) (lf 3424537) (lf 3424537))) (node (node (lf 125905692565637) (lf 10469425180) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115490054320) (lf 8265042170506912530496) (lf 106115490054320) (lf 106115490054320)) (node (lf 7852630117) (lf 7305793436785970806798) (lf 7852630117) (lf 7852630117)) (node (lf 3424597) (lf 127556637229126) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 1080953531370700830) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810447) (lf 9371846796239801221150) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262138234951729288) (lf 6493893499862860808200) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584177088541573222) (lf 114360350015526) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 945853788350218387) (lf 1080987066810892384) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64324987412501) (lf 139649520484396) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307530389) (lf 7305739390291907379208) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 7231952429390097743908) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028832560971784) (lf 8855337958876459368472) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575925) (lf 7896125296833490157620) (lf 4362575925) (lf 4362575925)) (node (lf 14564270233) (lf 7305793435686459179020) (lf 14564270233) (lf 14564270233)) (node (lf 3408169) (lf 7969930285327948841008) (lf 3408169) (lf 3408169))) (node (node (lf 1035923583015338118) (lf 8855337961075482624028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 96766955749396) (lf 7449944167) (lf 7449944167)) (lf 3178857)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 7046897713) (lf 6420241643651337650206) (lf 7046897713) (lf 7046897713)) (node (lf 8486466154191170060422) (lf 9372026963314640552008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584161895) (lf 7674737328758622568468) (lf 7584161895) (lf 7584161895))) (node (node (lf 112710479093899) (lf 1008913530592428078) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 6641611587432091074604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 130854232637496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 86871619387416) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 7822284274044454305838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 8560226073697495678984) (lf 119311441748119) (lf 119311441748119)) (node (lf 1108019664322756792) (lf 130852890460196) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1279055281468375052) (lf 7379409283991684235292) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592287) (lf 1008911876090232886) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 107761669537806) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 8707836081472738623544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 900803493190197272) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 123159530176596) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071986469458493610) (lf 135249997512726) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 96217938911367) (lf 13422362691) (lf 96217938911367) (lf 96217938911367)) (node (lf 401453) (lf 900814488306368556) (lf 401453) (lf 401453)) (node (lf 62128917192777) (lf 1114120) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085497268139327664) (lf 118761215164496) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 87421443301523) (lf 7084333434206809341976) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825655861) (lf 131953073193006) (lf 3825655861) (lf 3825655861)) (node (lf 48934106505241) (lf 78074720927756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3219847) (lf 8560181054193896308774) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 95667980976156) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 16107044918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 8560036925811680657422) (lf 1892547) (lf 1892547)) (node (lf 3260741) (lf 8560262135479863541828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 105563719991326) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 9372026976508780085344) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 91270471270436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5436219401) (lf 15033172035) (lf 5436219401) (lf 5436219401)) (node (lf 131954281685166) (lf 8855337969871575646252) (lf 131954281685166) (lf 131954281685166)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (node (lf 16443662517) (lf 6494001601647080685604) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 1008889885857595416) (lf 48929945346069) (lf 48929945346069)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 1146892) (lf 14564384969) (lf 14564384969)) (node (lf 3391773) (lf 7969822198936891752496) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682161262724) (lf 7379562406379015110684) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 7822338327135587500096) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 7674737325460087685134) (lf 15906709733) (lf 15906709733)) (node (lf 3277145) (lf 9076843033735778336848) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 91277957880799342247591950) (lf 9371864810638310735902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13758980235) (lf 7969633025762309292040) (lf 13758980235) (lf 13758980235)) (node (lf 140203907735783) (lf 101166881374256) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 29139004497941) (lf 1144046257687216240) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 9371900847131911159852) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 8707691939896383438856) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 9002839860469435924516) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119307280507017) (lf 8855355973274968883224) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 8707754992490189996044) (lf 1728715) (lf 1728715)) (node (lf 3309867) (lf 118759067680816) (lf 3309867) (lf 3309867))) (node (node (lf 3825524773) (lf 7896125283639350624284) (lf 3825524773) (lf 3825524773)) (node (lf 117111747289221) (lf 112163608428616) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 118757188632596) (lf 7449927751) (lf 7449927751)) (lf 3342697))))) (node (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 7046832167) (lf 123155772080156) (lf 7046832167) (lf 7046832167)) (node (lf 8412670170696942895236) (lf 116561655005256) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 7305649324896429572116) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 963864889196724268) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 139648580960286) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 6493920521460625080328) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144046262788374758) (lf 127555160834096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 86321931657363) (lf 7526974227183351070744) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740181) (lf 98967723868206) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 7969876220142187741192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896633) (lf 8560181053094384680996) (lf 16577896633) (lf 16577896633))) (node (node (lf 828746454143238280) (lf 131951596797976) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 7896161325630509187124) (lf 499741) (lf 499741)) (node (lf 14832804045) (lf 129751768203276) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 8560172056890246201400) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786848202760) (lf 94568603549726) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259987013) (lf 139651667968076) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 8560226080294565445652) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 1335350) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 7895990184446622285868) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 91268592222216) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 118760409858116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6641530511650192507012) (lf 774702702415675416) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 7896107279136445759534) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 8707836055084459556872) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 208914994790460) (lf 8707655927592038826022) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 120958896808076) (lf 8264852999531353325596) (lf 120958896808076) (lf 120958896808076)) (node (lf 4228243487) (lf 1008916274136809526) (lf 4228243487) (lf 4228243487)) (node (lf 15101296856) (lf 129751902421006) (lf 15101296856) (lf 15101296856)) (node (lf 3473723) (lf 129754720993336) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 1080953530968047640) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 8264952079822667284510) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 139652339056726) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194637) (lf 7305739397988488773654) (lf 7584194637) (lf 7584194637))) (node (node (lf 95668115988614) (lf 1144024264971190339) (lf 95668115988614) (lf 95668115988614)) (node (lf 532529) (lf 1144008871808253996) (lf 532529) (lf 532529)) (node (lf 123709085556937) (lf 7305649318299359805448) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 129756868477016) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 9371909855430677545006) (lf 4362543157) (lf 4362543157)) (node (lf 12691792317210438565960) (lf 82472767504396) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3547567) (lf 8707836071577133973542) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 7379508363183486566428) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 1080981565829988406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 7674638246268285353998) (lf 1990819) (lf 1990819)) (node (lf 3260743) (lf 7969930297422576746566) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151881) (lf 13087522846) (lf 4899151881) (lf 4899151881)) (node (lf 8707655931444491223180) (lf 9371810767442782191646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 7305541231908302716936) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994217999302828) (lf 118758262374436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1225023082331209736) (lf 17046986878) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 7717969971) (lf 8265060173910305767468) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610181) (lf 6789194527430081380360) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 7822284261949826400280) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 7822320306140008218676) (lf 1564861) (lf 1564861)) (node (lf 123709622493337) (lf 8707610877302113878028) (lf 123709622493337) (lf 123709622493337)) (node (lf 3359007) (lf 7969876242132420296752) (lf 3359007) (lf 3359007))) (node (node (lf 6912598055) (lf 8265006121918684200988) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115943860034904130) (lf 116561118134336) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 8560262105793049591822) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 9003074076237361938520) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 3825606693) (lf 8855392004271011168284) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821732469624815622) (lf 139651399532616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 7674638249566820237332) (lf 16040911047) (lf 16040911047))) (node (node (lf 1946263563) (lf 1144008874291871788) (lf 1946263563) (lf 1946263563)) (node (lf 131403519221903) (lf 9371900839435329765406) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 8559955857719852957704) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788341934) (lf 1441840) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108525670547) (lf 8855139800492854706200) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 11677384750) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 7674737322161552801800) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580633) (lf 8707836070477622345764) (lf 16443580633) (lf 16443580633))) (node (node (lf 972878684850667656) (lf 9371900836136794882072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 794711) (lf 6493929531958414721038) (lf 794711) (lf 794711)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 8855211861385427648542) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 9371900864724097204300) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145161) (lf 101165136543766) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828892453707914) (lf 123156241842230) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695688749) (lf 7084360466799689891884) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 108860778528776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 1605700) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 94568200896536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 112161863598126) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108003719927611542) (lf 9076842994153359736840) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204243271870) (lf 7969822193439333613606) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 104464276177038) (lf 774704901438930972) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 963882476215304246) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 6789140487533087719438) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 7969885260326791331908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 918821190502891550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 8855401042256591503444) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 7674728322658879438870) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435940877) (lf 1008918479804039244) (lf 5435940877) (lf 5435940877)) (node (lf 106114751783085) (lf 8265006130714777223212) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159329734856) (lf 9002749773083725561864) (lf 123159329734856) (lf 123159329734856)) (node (lf 1108019665060905138) (lf 1900648) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 963857191877664914) (lf 8264952076524132401176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115288703129) (lf 864790088797044788) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 96766418878476) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457297) (lf 127554489745446) (lf 3457297) (lf 3457297))) (node (node (lf 88255274414894044026257412) (lf 9371756723147742019612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115624304824) (lf 7527172407557188288576) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349)) (node (lf 3539277) (lf 8560262136579375169606) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110511187370117) (lf 1008895937332641822) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 78074452492296) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 96768163708966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 1144030864524427348) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 117659287601196) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 8560081958509419560968) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 65427854778423) (lf 6789194542823244169252) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10330573011789929414664) (lf 109961363914776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1564843) (lf 9371846808334429126708) (lf 1564843) (lf 1564843)) (node (lf 15101272265) (lf 7674674273965792755724) (lf 15101272265) (lf 15101272265)) (node (lf 3309861) (lf 7969885249331675054128) (lf 3309861) (lf 3309861))) (node (node (lf 127005338427527) (lf 7822320292945868685340) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 82473304375316) (lf 15369543845) (lf 15369543845)) (lf 3195235)))) (node (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (node (lf 7046897701) (lf 8855446047466539712540) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575462789314) (lf 8855401035659521736776) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15503777959) (lf 7969822183543728963604) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167751181) (lf 1008901980485435427) (lf 5167751181) (lf 5167751181)) (node (lf 131403384938639) (lf 8855446048566051340318) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7231799291609604079624) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 118759604551736) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108525703317) (lf 711652307632373784) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025301) (lf 7379562416274619760686) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713690646) (lf 9076689871766028861448) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 135256306680024) (lf 127554355527716) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 156132597465100) (lf 9371954879332323426328) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 712735) (lf 91268994875406) (lf 712735) (lf 712735)) (node (lf 3522869) (lf 8560226100085774745656) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 7379481342685233922078) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852101) (lf 8855446073854818779212) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960235) (lf 118757322850326) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154370575) (lf 12885450816) (lf 3154370575) (lf 3154370575)) (node (lf 62126769446959) (lf 8264952087519248678956) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (node (lf 8892402629997261095088) (lf 129755660517446) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47830836387863) (lf 9371720692151699734552) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 116559910174766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 134149546344456) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371))) (node (node (lf 104464276177038) (lf 9371720694350722990108) (lf 104464276177038) (lf 104464276177038)) (node (lf 17114325151) (lf 14227767350) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 90169483231246) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 774708756708950046) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 1080950779504148510) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 8855446079352376918102) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307900154029) (lf 7969930271034297679894) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288440841) (lf 14362001475) (lf 3288440841) (lf 3288440841)) (node (lf 105564995961004) (lf 7822320301741961707564) (lf 105564995961004) (lf 105564995961004)) (node (lf 1080987069898653896) (lf 7231871349203642138632) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7852433461) (lf 1949806) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 900803493190090776) (lf 1253401) (lf 1253401)) (node (lf 105565532881048) (lf 1080962874132054068) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509769) (lf 118756651761676) (lf 123709622509769) (lf 123709622509769)) (node (lf 3473689) (lf 7231952435987167510576) (lf 3473689) (lf 3473689))) (node (node (lf 810742502000967812) (lf 963856087936057372) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 8855337980866691924032) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 7674728318260832927758) (lf 7852564549) (lf 7852564549)) (node (lf 3539285) (lf 8560262142076933308496) (lf 3539285) (lf 3539285)))) (node (node (node (lf 900803497552822404) (lf 1080971123556745246) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 112160789856286) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 6789041405042750504968) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503521126143666995246) (lf 118758396592166) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 1080987063388209219) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 7896161321232462676012) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 7674674271766769500168) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 7969822192339821985828) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122774184073) (lf 9371846792941266337816) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 8265060178308352278580) (lf 4362575917) (lf 4362575917)) (node (lf 8265118743802991411352) (lf 7969876222341210996748) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3424553) (lf 8560226095687728234544) (lf 3424553) (lf 3424553))) (node (node (lf 126455045701766) (lf 9371846795140289593372) (lf 126455045701766) (lf 126455045701766)) (node (lf 117111478853765) (lf 8855401031261475225664) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 101165002326036) (lf 7986815079) (lf 7986815079)) (lf 3211625)))) (node (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 774706000950558750) (lf 7046832137) (lf 7046832137)) (node (lf 1035945575395639430) (lf 116561923440716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161865) (lf 8560181044298291658772) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835723) (lf 1080959579020197934) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 783720896786710572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 8559964864919107715080) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192107241) (lf 135252279214136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 8264852997332330070040) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 8265006131814288850990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 8707800026287440527368) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255501242552) (lf 134151425392676) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 103914386137229) (lf 7526983236581629083676) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 1080969471201902646) (lf 8523358271) (lf 8523358271)) (node (lf 193520556769360) (lf 108861181181966) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473719) (lf 9002983986652628320312) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855220868584682405918) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 131955623329876) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 1228822) (lf 1941613) (lf 1941613))) (node (node (lf 783713206178758790) (lf 13423370312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703085) (lf 918828887084285996) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 6125057697579801018376) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 127557308317776) (lf 1990771) (lf 1990771))) (node (node (lf 118207768879251) (lf 95667712540696) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 139649654702126) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 7231763265011608305676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 9002902911963730853926) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 7895990175650529263644) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 17046683702) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 91268994875406) (lf 1892515) (lf 1892515)) (node (lf 3293509) (lf 118760409858116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 900806791725080606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 7822284265248361283614) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 5239505895649074839560) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307497500845) (lf 96768029491236) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225005487863463944) (lf 15033983072) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 131954281685164) (lf 9371846803936382615596) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309215443) (lf 8560036922513145774088) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 6789149506826970382372) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759301641) (lf 1080947480969265176) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 8265006135112823734324) (lf 516147) (lf 516147)) (node (lf 119311441666201) (lf 6789140486433576091660) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440925) (lf 8560118009296671146032) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113556504708) (lf 7527136358968959959068) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7896125303430559924288) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 7969885230639977381902) (lf 16443580645) (lf 16443580645)) (node (lf 3293529) (lf 127557308317776) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2885787659) (lf 918828892922937388) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 116558836432926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772246155) (lf 8559928836122088685576) (lf 15772246155) (lf 15772246155)) (node (lf 132507192058031) (lf 107763951239216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 6346382606463792283672) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 8265105209906579554348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 9002839845076273135624) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 101166076067876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119309428007063) (lf 9371864807339775852568) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 14765670602) (lf 8560262104693537964044) (lf 14765670602) (lf 14765670602)) (node (lf 3326251) (lf 129754184122416) (lf 3326251) (lf 3326251))) (node (node (lf 2617548809) (lf 8265060165114212745244) (lf 2617548809) (lf 2617548809)) (node (lf 125907840311429) (lf 7896125307828606435400) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 129752305074196) (lf 7449927719) (lf 7449927719)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p28879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40941dd50b9a17215fc07984e2a0bb017482e44fd89fa43921f5c3d707d507e602c81c303f144e6042857e903f015c82f44f589ea15fa404c3dd00b6149420e47ef8b5a202440f87eea26f161c28251358c12106e1ee8051083544662f084fb22311e8641787a106c944ce1d883d0a2630e3c192512f8b821a2a896c3dd0c12117420d50578386415a895c17700ed142e01680708a0f141c2bc850aa25300b403b440787b6101a893c589034544962d8868a8fb715f429344a787b600dc25347bb861e0c1c1b9454d8f7613a440f87db0a99129e2538404894b129424b857e8a4314842bf440d8bfa1032891c6f30b9144860208600a23f1144318511d8c6e1a2a848c17921211a7e34f86050d1544661ed803b2231446e30581f6a2331194203460187b21804287840ea22f061403c425f876e06ca12ac25f04aa0dca28ec51d0afd44563e187f4a2270f5c2eb84e707d541de02e9076a2231554887c4d90a55443627483ea8d1f0f6c34750bb82fa42ea885c7310d21442600380030295441e001814c882f0f7420b510580ae106a193c6f9029d0c8e19383690645440e2c085a4a0af017482b5101828614aa40bc1170b121412378c5ad0de21fbc40f8816a1ff00ac038800d0159054e0a98df702ce3a5a0a9c16502d637f20a7c153001e053a87ed0fd21fe39a410a8e98a1ff08641108e60a1fb32d46558217194943ee76c8e6d05fa381287ccc8519760bf465250f7838200d40eb495586960cf41a38954a1eb43d46fe8e9702b638da87ad0f51bee058c6f750f582d2057471750f381d6049a878c4cd21df15bc2d54667802a027480346658cce16c433250ed8b4e11ac2d450eb812e42ac327824f21d3209c3c3c8130f0d439e116827e83bf17bc0ef50e589ee15fa871c081015143861b381b4a1bf130c25d8c22a1bb03ac09650db8102030a86cc08101594086810857e83f318540fc50a7875a429a86bc0c3046a020413550d587b616042c184088f3b206c3ce50d387b617ac204858909fe0692868c0810155433e04080c0a19b071411a801ea1970eb41e550c98022172240ac603081b0f64206480b90162052863c03b02514316079851d09c5430e007801501811f5640d87d4a1830f6c2338031080d413e0dc904f039d42fe1cd83bc87d30f5c1f447c3903a1f0a85ed0bd217e39e40fd8e68a17f084c1038e5ca17b397c74382011cdd42ee0268072a1731b142bf50b7a16e036c0668da0a16f34f406a8d54a16b03ac09450b3828606da058c3b70e6502be0578005016142c62c383ef095542be31784c90d7942b61d8909ca1270e6c84950ab870a193c39250a98fce1fa43d950a784660b3c15050a58c8e3ffa1eac3b10e6504c62758198825704ac003813087a7070401785ed062a077203dc3d506ce0f4a03cc07b000601e2851c03b08051cf6270801d001e14ac294861308351cee000873d0e75428631c8480a13f021424980ac883f016c20f509d8de61cc2819c2cf20651d5640d8754883f0f742928613083d426e1da8734a133178420050978bc618c20fbc1c303ed07d60e1860b03e9425601d812ca1270dec1e0509181d605420f8c1c303e110661ee8418a11f13642bf508d88a2421a403c81d100d422e2f7803d08091efe3f087be8edb1ac416e4455903e1db220cc51f08aa1062844c457210f182483f508589d225c2841c0ed06e50a1e143828306e51f7640587dca1030f7420c507f87ba106a83ec60f0c2e0a7283bc3dd20ed41ee2c98af0a0f307e430886150e6941de30b841aa0eb18540fb5073838607e2838c0eb029541be26385a4a0db16147fa506b87260f12834c121021e007a833c10b0236007a832c23305410f162c483c4a0c7161c28150618c26417e1ee841ea0bb0f7430b841ea0b7070c30b81f8a0b30e2c1e7480189b214223cbc81910011d1e3a38796a0af185c0fb50558eba1f8a3c1c8230f05414e2c59051871a069a827c7bf0fc21dba826c38b2059412e2a490498f76207c3ed4ff78b163fda823c79510361d7a822c143031d3fe62d68ff90ffd410e3ca881b10494106119829ca07f16ec2e08686a07b16bc2d88686a0771d8c4145039811a18fc816503780ca32a2408c12507fa142a3a1c743102140d61c19012a0670e2c1e550318146069a817c1c5038e0dca816c23304d11dc63b8881d0f7140ae16682c115b940a60258075000a03023f6c3990fd9409e80783bea04b1eb43aec8230eb91d4680783bc8e8b1d143a85023817a06d2810c0f303651e4e4118792a03f0f7c1f0857ea03b02940e8826aa0370c148085019859a0f0280bc0f70da2141280ac3dd0c1e016c20d50138c921c92808c233071e0dca807c8210f5940361c881150349402e1c7900985ba09a2803c1a703460e440964b0d87360e64586500584fe0d8c19b47ed85c60cda347c5eb080d1a3634685b90d1d031e05b8d98818b031400680c68f6b1d1c3da47398e721fb42d6478f90261e3a406c27f101a1e2e417878aa00703ac00f500189b214127ffc6990e4a203c410c82310413ff63d58767905e1d9a416c82f10593fee1c782649ff320743f64ff7814e3fd61c981a69fe70e6c1bc82ab0782024c3d9819b0ec71d143b14ff18126066c7f7c0e31fdb1d74411874c878b045c0d243c3878a0d641e14feb86f206627f4c47b0951) (ReplayFast.packedGroup 6 0x1c7a936c0f7243947ce1c191f30dae1d944159250a4d703bc934c6c909c5499e02c9070a4cb1b2c8e3526387120f3a930c351079d497e02c81f0a4bb0df4171833d03960bfc92782509eff3bcc7bf925b8bd2076292cc79d06c9495e0f182789047132c41151e98b0247a292ac38d079d494e1d682d307a11e463d08790a4a3193c393524f8f2a1e12926c6d72085492e1af8302a49315cc2d547d58faa13c2923c65b0caa1722922c347217d490e1c086d70e45203e34c848d101d490633790a4a47f0b54899523d868e0b241de523ba01e1c8a91cc5e7080d48de8078724a46b047428250438702410c39152338bd61012918c61103e548be34083b5053a0154150522d89ba03d2915c1ff1e4948a63b287d6a44b4894131522786aa0f3a912c5e903b9488e31f8724a443045419051f987160b3c8fc521f89b214a290ec6d10641486e0f18334a4330b5490952178ab6169a90ac0f7064547662d991d8a4270d5403d52118ae6483e26885aaa41b12ec852520b8f1e1e7a904c313007207723d3c05b20e112363d3848ca07f183481f520787520eac51b52058c26105a901c0fd0331410e8218302a4030f2c1b78264a3ff048c0d251fd8c9e2bca8fdc5590b4d47e61d683d0a3ef16148b251f585c61e828f1d1e3091547ce1be809923e304140ce51ef8aca47aa8f6c56723d716042d351e98a9e169a81ed03d2375479e30581f2a3cb1d4c0b651e38f961d828f0c6130835477e240857ea3bb209c3e5848c8ea71d743a951db8a0a140401d8ff0a3b3170433051d78072075a6c3c64f1b0d47562f181d8a3a7161482851d183b2075c2d7800320e5473e2c281a6a39b016c84051cb8e9e1daa8e4c5e320f300bc0ed445d88ba41e2801c0532005471e07682eca38b015427c51c380ae45121f5c4ed07d544be2dd912ea3831a9431851bf806a076a8dec5ed03b146ee3028630a23f178488f51ab8bde46aa8d2c039234946e601c85ed063607728dbc037080546d62f7803d081146ce2d8823d847a0dca8d8c63b047946be14482d8a35b0c540ee51ab807a101a28cc5190afd46a627d90a2a34f178423087f0a1d700ec87547f1806e1fc2228c5e108a146962f1831303b9423602e908ca347016c84351a18bb60fa28ccc6092331467e35884610c61467623d863ca3371824318519988ae4312228c4510809094e1298372a32f17b40ee5173a2e601d28cac38f2059464e09f80f4a323178c0ed518f809a01c28c6c6e30a0d462e0bb8070a31317bc0ee518786de09a28c2c46d0d6218c28c1c03108c601d28c0c5ef03b545fe026817b00e145f601781d6a2f7013c038517980a2117403a512d80a244b28bbc03108d201d28bac1150722162c0d244b3851e030a256c4ad0af612ca40dc65d0d6d13e614b881a89eb13e427a477f8f0e1dfa11dc23b0b9145ce2ba807089ff13fc204517189863112041c63b010608f28b7c3af07a145b637185008f8f04d45dc46018c02143c3e3503fa07e1c022a6c54d0f6d45ae2c08502902b1ee43e18814a2d30edc0da5049a0920f9a2ebc11101e90fae2eb83ea974b293453781351749293609c81371499459e01885e1080945961c681a4a2c70ebc0d747c78f8e1f742a5516185d203d28afc04f00e9207640e8ef91dbe081c777515d8b16068a255c5030afa12aa3fec7410ff945463fa86209ccf398c73385111c5544362888c14a1d713fc34750b980a2420283cc051103140c623e808a892f021424b83dea047013403a46c38e421b0c38f4ff18bce1012417c5850345208e2c185a8903b207477882031dcd2076105821d1db9206e30890728c2f185c20e48198c121072409d01f217119de1c18ff08bfb17f433b4811870a43aa3f9c1c320f11fc61ed91508fdb00ac03847e9809601c23f3c58710211f862c59030839f06e40e743e787ae0f9a1f6c3d707d91f7e19d87ec83db06ec0f6440f87b2103a3e8c3b320451ede21e910c8ecb1edc3b247a98fd21f9a3acc7e90eb11cfe3d4873e8e831ea43a047cd8fc21f7a3a4c7e10e911f2e40987cc8f93204c3e4477990261de23a7c8130e9d1e5640d87948eef206c3bb477d90461df23d3c8230f951e6641787988ef720643bd47a590321f4239bc81d0e6d16b63f985ac8f471fc42d643658f4a0d923bfc7a706c91df63d1836484631df4118477b8ef608c239fc77f0461000639f80008e6f1cdc00047418e8200028adc5c10cc510363078416808b011420651598b0a1692890c54f220544162199120a18b0f7488241df8382077a850c3e121892056024881487bf0f7c85050a387b6428a819c3ad2065106602d8418a1330f6c84c423d838a08f20f9c1c303e512061ef848083bb07040ee41d9838207620edc1c103b5100e1ed840288130f6c204441d87ba1072176c1c705d9138e1f084e283af07040eb5157870e1c8a202c3db080910061ed8400a2ab016483a48098c2620228a9c0592235416e02e905aa1170f6c8455151893a10128a7c4d90a4d453609e801ea2971624096426d8d861c02133c26706d609b28a4c05120bd451e34a8620a21b009c88651458c1e41fa8a1c6370cc1129e2f384a6a2830b7480882dea27f054400a80c2a27b0224061513b80e200140614615838618540f946678b16199a83ac1c320e91f4e41187d2a21b0f5c2e8910ca1cb)) (q (ReplayFast.packedGroup 6 0x4edc45853bf84660e3c2c580a7202209ac18581a8a77b237c9d953bb858e3a3a9dcc3411ec14d8e269936318914ede1a08ea0a76b3b3c10b8e6ca7670e3c808902f05d617229d8c8df0b9119d633a8beaa67b161c1f7933d0a014ebe0f18db8a6af09e419881aca6830e14957903b0e4919d66258b8126ae19d494c82d726814eb62c581a8a75702340d45341a5324e749a052c786f64e7c96353a98da20c928ffc58b072247fc3f081a50fa2199c9d3c10d003d4e963a287b2a7470a749cd82a0a743365c6ca82011b494e660d29399034d08ee817823b06e54e7e1ce839914a94e7615a82c11551464601a9190a71b0e6c9c6534186a64d029cdc05503ed4e6601980aca72f069c0d2803321b14e5681283c2a7270b044085391963e0acc6cc8b1f173a20940f182b31cdd4e0e0f18d968ceb2fac33a93830d46097435682d101620314403938f9b2a369410c820118de4dcc6cb538d87322c4a9c2c0d91a9d4e0e9c283530162406c9c1938b876a419280dc0c5076a08cc80d922f219d4e261db81b50fea40bc00c80870b924e1e1758372a70b1a041a99383858e4d0689f9340a65b4cb4192538186e640bc9bfc2370b914d060628d99100f2cec05b8a828feb06cc0da8053018519d634984210c5e0b1c74793411daa3b3c76b85f5228e18cc3fa88070ce94d06317934106a61aa49188ec31d9e39ec89f92e1040236b473680cf04b63572129c38f060a094a89fc3b725fe06cc0da86f900a644fa9bec01502a14dee36485c8a6f3134c761537780964bd29abd35717d54dd63238ed4a29311e48a4846ea6e7013c0f853718e9e1de40738229011a07241355357a6e24d5a80dc233071e406c13153718c7e0dec163833926df48dc1e1536d85b63a3a9b5c3ef09514da616f8e8ea6cf0b341608b02a6cb4bfc97480b0a6c7437c7615361860a0dca9abd35726c11cd61db8734a6c30b1c16f8c4915e21924744535f824606a29abc2c706f60ce41e187ad0eba20849ab934aa6bb265499d897aa6af0ed49ac8c2326ae08cc1da838f20220c14135808d25e6281a9adc6850b914d6699d8c48a6af08cc1c780a720220c141355355856a424a98bc589262d4cae327932aa6a708dc8ce53518e421c6c3169122a69f0e6481352978ad64a5a9a6c393014e09a29a5c2dd1d1d4d2605981b4a68f02dc9a2c13503594d0e341919ca6831a0416886b490230dec855881110560d843da83c0a67f0e448ff533d8afa12a299dc6470e494ce608e8506a66f1f4400f533587e217c2999d03520764aba998c34d07854cbe3248ed4a65b0dc4135532b812e093a994c39103494c9e1c782d103a608cc13253258cf619fc2e45085887e4212991c37b258d13e602c84f88a9b10f42a64667800a199a984c5892611451e2fa9146a5631364958522187224882901c37f2405467e2f0919ea64303c40a84231837a08c239fc1bd0e7d1dee0de877aa5930e0c96452f3870e066a8d0c05125e5447e01491a087d7182488f4027804e0faa933c17924cd49461c29250a3ff16248ff531f875e06d298ec38d078913fe2f584fea30300f48c0516788d2459a30bc05d0c2d077e01e81dea6370ebc95b5319877e409496444a7a116129c1315317834a069c0409068a62b04840d4526d870e1d74410819924da455a989c0ff26230e1c0cc530f8afa023428480f703294c362c184cb0b454c2e1bb82c107754c2609186e30a094c1e34080b0a60b0d041e153038a76167a980c2c50ced4bfe1db8730a46b1b8c91a52fd8df21c6a97dc09503354be61da86810e5d448e37b9122a5ef0edc05887310cfa448a97ac3b7036d128e1b1839907760ca413c4495892a128c2bf52f388b24b8a27fc03b09fd451e2e69146a26b11a489a4dbda5e636f410f820d1b7136f66e582051b794bce6398c75040e31fa978c00320fd4b462ee92d0a5df015486750c98026432296ac46125a942160b39084a5db126c845519b8d5a17748cd52eb82520c92974c60d0d154b9e2dc8662a4e3097493851ad8bda46b2972c6b109a14b8e0158074a5c30a3c06252df8ad211da96ec3870e494b6e37c8526a5a7179c018846325a54b66016818a8d3f18dc34f52d7807643ca96ac5e725a7126c20252d18d5618c21f4d04f07d126c64d8809515a54b3e36e8320a59b0e741df52cb8246045c1ab52c98132066a32cc6530cb21722963d0270e494b163ce87aea58718e42bf52c18b1202242bf518d824a463295fc1470292007a95ec4d90aa2140a95dc2bd00ca039a95cc14303614ade0a181b2a56b1894208846ea567028c0d442518afa14aa126c25106ba0932958c555252d4abe1c1809303354ab62c8859314cd4aae26a84aca5533edc68e84291f914a9e7c38cf3088e3e1228dc51b0afd4a9629b84f0a54715840c852a1822a0c8a94fc61b0e394a761da82a38df21cc214fc2a306de0a7a94dc117224d49ce1c89272a5331a049495297822e140a94ac145031d4a4e1da8732a5231614806528f876249da946c78b04f14a2e11682ad10214a2636b8302a50f0ec41e540f5820e138407a5285875a0b62941c5a70b56160c2685281805a01d293fc3ad24fb0d5492a527b854e484a93cc1cb05fd49de1c4834f079d209602a81f08fab1f5441243018f2a0c0293ac3b1079d49ce08a81a0a4e317a40ed526f8e02) (ReplayFast.packedGroup 6 0xdb4a124b4984e64e349ce93ac91332c149578a1884eb4e940724273845609cc13a8871969621b62cc8a3c866303dc0cc427584e64e34115837b056a424c3d587ad0f621e64410877904ea0cc405b8a9914aa16541a081e315221c8c368922125420b840e4921b044a1584373929e86630dec15a90930f5a208413a827304561c8c36892a1189622740e486d1056a424c3d887790f564e34a0786e710da0cc42b0871a90db18bc9e54275856a424c3d688210eba1eac4168273071e08fc9c6869304560dec44c80b7169221b44388a9914aa509c97d91570e4a08bc13a85d50e56194437486eb1ff1226615a90930f5a1d741bd889901ee066450c914d8b32269a44cc2b521261eb4410837b0f561c8c368941f0f621de41918c4b0392226444ec59914a9226615a88990662158481148998c5e15d49f4871c84e74a3405982731132227490e9273013602840d881418282453290ed38d0d260dec9f54273a51a02cc1c7837b056a424c3d6882104e604540da872306da4872139c2b521261eb43ae928d016608ac1bd827301ee066450c859525722842946d38d04564a3408a9273011a4fb45a582c706f60f043d8874f0b2a037c5a1806125454fb693980a10136023408a837b056a424c3d687b110421d3c39180df0da2018491092a1030e071c174825b028239f49e1801ea51b4e34349837b251a4fae4e0807f100b0b1c1e0407f871e08fc3d694270eba208497992fb22ae1c9403f85d510094a369c6822b06f60ad484987ab0f5a1d74410827301ee066450c89d90b2a4f245088561281e1b9c38d4273856a424c3d887790f5a20841c7822b06f609cc9e4941f06420c8c1b681c9251a4fac5dd8331856a16540f18330a7d742cc0a18561031a30560258074866330541a08330a51b0ad45e68c1b0682078c198c069044509ce15a90930f5a20843d5882d071e4e341bd82ef08ce18bc2ba93c906421c7417086e70e561e841398bbb0f324f8c19a4329835a08b4198928c84574e34115832927ca0dec1e087ad10424fac8ba93ed27814fae194822b271a4f949d6c37b269350ac1e052cf814e4eb2804c08d0c7e40225a4c9a7016e270247ac38f28724b3c47a422b84560ca4062880727ca0b746cc422b876e4d2419493e5271a0bbc394846706f608ac5a48b2909820f043d8874f00d203929f0d405033108ae19493e50162424c1db93f10cd24e349f287ab0f5a1e2c3ae882104fe08ac9f053e98dce503a9f0c38f27ca0dec16e93e126764fa491193ea86530ca4444c0c5100e36b2194d38d11124e74a178669076e50645dd8b3b06f650cc578875b0eba08b43c587a10f5a09ec19483baa8571eb43ae943291132224a1552cf85d64b3a444c889285d50e60e986e1064550de2cb8c4286630cc43d05435945a4abc4d35415a82a2b0a916c13d245950ce5789431a55e281aa17c0b12857201ca15540f8f321e2c0f18341281d50b67fe83baa85750ac5dd50238322408c0c5542b818a0d046cd54298aaa136440b48058c6a1cfc4028650a84f1eb43d5926d05c21e82a12c1b5006a4362a11c2e92021214e1c388530331508631686e10e394f5e05e93d6a83f074408c8322a567047c959541b88ce2faaa00c1e31ce1214e81d915688cf19d45c08c4b08ce5004a098853283550763c38760a837201ca0d862f0aea1c7c37b81f3018a365c1058da4a83703144038d9aa83350449395415a55e2762a07d21b06c609e2a05c4c910354e260e890d0a13b02c4444c3b72816503a429c3b706f618bc2ba909d01621c8433c867d27e21b443709389071e0e449ce888910a64abc3b2882b24a21c9c31f82d7215e4fa2429c0b10cf2215442992f6a71302c433e86e10cf24e22a09d401189619d42339413100e03143178da51b3650546d5871f0aba053c6c6832f282f0d344ae54158dee07cc1058d96a827312ca00913ea82306d404087f4a81f19f433c838f076e06d43fa9389010250361c7865b03a609aa946c39b212608b494687aaa81706d4a04c0870fe9501e086811f003d16f616885bc9ffb3ff40d65405a04a0f02a01c3ef0959500623393ffa532312a9fed2f90dee1a041da823327454fee0a881b2a7f311f43fa47f38fe601540da53f786f64f2491093f5a77227629f9d34b27cb0ad41668b48a24b16bc892446788ce4f929f8d1c50fe64fbe02c81b6a7db4cec8098ae6a7d709a404692f3269a27649ef89c0a7d32ec49ef8b32a7cf016483953e585ba4eea9f1c34117754f865a48bcb27bf078c1a08f20a7bb3b5c76786951da9119e6258b810cea119a9edd26d140d08ee1b8836b04754f661b8836b063d4f5e05d801ea7ab06cc8108150a7a725745e2813714a9119e233936726d14f4617586cea79f0c7c190888b8072076a444c889111617223acc7590f6523d647a88f90b914f363248ae6a7834d9c61b88111605119e9e0846726c54f2e2ba871ca7931b443914467871e0ed4397902f11be119c32b865f2245119e46f838f076a40bc39782332686119c89153c7a676308a9a8c6f9213530c662b933b1861119e0e985b10b6e16d431686e126a217c423390fc952f2a5c99d8a7a8b7b08cc1c790410542465413281c3010201540e881f7202216f49e2c2e9003d4f0e1a088b0a7834d8c9e0865f03a618b43709334a7831a0c34283b52766))) (q (q (ReplayFast.packedGroup 6 0x2d2c5e68c1b1872314c0f183e5194e32b40f985af080101f666882011a6100861638020807f0e641a183be8043010c03f807d0b9e3a3c1988ea1073e4ec43d887790f5a20843ae837b27923b644c28065197a17ec963914d0c7e3a3c0328cbd00f210847508233071e4bcc0cc80f9011a0084047826b039207441298223045201c414681bb0c3600fc76b93dd228e23dc3fe45fb80f2108411f82ef0766404412983071cda38142ec8025039e1dbc3df80271d5e00c48bf87e9035d173e9a5807d980201f2074c0f7275101f627c807f06721a4c1cf804306f60eec74787ad10424f2476c899100ca32f403c84210c5e3b3c2e793731cf606ec10085fb1cda188418981d104b61fdc70287e922fe01c46ae8dad1c7e00fc028802100fa3aec07483d90e7526464a1895d0b3216540f1891f132239ec0f88825029206c227cc0431d420cc61a6834112b908ae032806912e501fe6258e8f274a0ed4a11804306620ce41e187ad0eba01fc3d88233071e0bbc1159413258e18fc27c890d13e6285c26080670c3e4dc227cc3b504660e3c979808d04a609aa115c3b50fa206cc0da8151051e4d4203fc22b14320dec03f433198964e941da94232772010c17784f9273e4ec43d69413066224344f993ad00ce01e4655433186f620843ae833111e923160328caa86630de402182ef28260cc446244f9876a1f440d981b502a24d4437c84f9051e3a347378e7d065a505a9dcd3a505a24ff462553a5a74a4d2a9d8c3c307820de49d6c90d068627629d5c2e9063d4e96625909d1111401605892ff036606d433486e7026602cc802538f86f61c8a9c5c0791979373e0658dcea6b315849a4535786ba0eea9a4c14303154d0e371811d06454cde3068700a5ef197413352a3816219e497b529fa80a4bea946c0931a9d48be046826aa4472d040f18bc08fe70edc3f9521d812a3fba80dd38f23ce365a804c36f04d53fe61bc92fa80870d4c0214c318af214a2600c2d11d1d2f2e5998b41096e16249d580e684570b4411545bd876e5062233c04b00a60622115c6810456406c9c5422b87660b441198681245e1cd483a9040808716f4021822b26ce0dec233839f1801119e17784670b7a010c11582df09aa2f2a600c3c10f5a208457890ab22ea308a5e5d36722ea4f0486f8e828b7b010c115936706f62f2c2de839926912f2e0218af08b7b2f2c99989d88457010c2de822b073e0dec16383c10f5a20847fc921c91f30514209852c90ab209c928422ba7fe08aa2dec0430b7a0b1c42a489da35615e42be84b090ab0e7c9d647498eba0b043a445bd808616f411547498f5a0f022dec2c70b7a2f3444c9025260916f6163837b260e4e7c9a44231838e4f1205cc39921c901fe16892f325f6023461c865d2329010e42a807f00860b1c1cf837b07820e3c08a92cf0f5a20841bd93591845010e16388550456010c75083411139010e1bd839f07821eb41c793db06f60e7c1e087ad10424f24a0f87b10ef21d74119838f047e09bc0e382e9140e509c97987250c6a0234047863f04d608c40e4874911be06ac13793d727c6374c06580b90086088a03fc2c704561a4c42a839f04de01fc1bd839f07821eb441088f9022a0b44a1c8c0127ee0db41c79011205e0bac2de93250b3221ca2ded2230b7930061c783b324e639f404d80a12786508c817933691f30b449fa48558456402442a8c5d059a0bbc2338c1b098208cc1c78bcd0c3e01a41bd930506821eb43d893711042488a42ac2c705de119c804838f10aa045496784d704560dec94688f9273e0f043d687b110421d3ca1c8c3126762ec4600834109823d6a47cc38f022a4b3c1da902f284649cc0da8e830142437c47c93d6a51b08ac1bd88b1251a4e7c1e0528da01221541c78115259e0bbc233837b0f5a1ec4410874f28724f1c618c4d706f630645e58c3727920d0403484b7283e039c3928405090e3e12458c3b5186202c242ac2c710a922be81d92f290ab40241778467045621541cc83b504660e3c1bd939f179622bc4588ba70162130480886690d0a1a0c1758fff0b9218fc0e9826518630a3c0da485586f60f043d6822b10aa4fd447ac8210eba4bcc392808d0c7e465242ac37b07821eb4410875d0f6240241778467045608cc1c78855118a03dc0cc8a1713e6276430f84c100d20d04392863f26e123161bd93c9071e50e41908323038e0bac12e88c50d0a1a0c9d848c5871e0dec9e48321038e4d444628a970b2e30c2462d43904664d0c84d86f7224618c447a88c52786187c74c485590421d7411583b528460e3c1bd902f2792507c94680f7036a066442a93d6a51b08ac1da943901621a1434193bca0134024625407f86f601fc1e05009845609ce16893fc845709cc9f2936d04e64f941bd822b073e0f043d68821201249cc747825b27924a82804c22b073e09cc9f2837b07821eb4804838f24da276416e93b8a0130dec1cf83c10f5a20843ae838f06e2281c97990090e4908ae1158c4aa47748ec1e05221846e0dca5a4c38f03a61b8418f43298ece1e2c9ab87a084e709cc9ce938d06f60f043d6875d06522aa440892af166645d44e04329a71a09cc9ce837b07821eb4410822b16923fe4403938d273a0ca490ec59915050ca61bd83c10f561d9c5e68b0506522a627fcd17524e61c8c36892212542) (ReplayFast.packedGroup 6 0x49da86fd0df18914d9e9b38e8ea897193c61b48cf87660e4414288cf06e5512611c809d206148563689214a88f1d3c95d54458bc6177c191542595e250945035367a6ce2b3c1628bf8a8870b1ca20c2bd159d50fe09c81351521472e8e581aca87b1d543b4543b8aa21364a19c3ef20c5233e17481c709064acc46793d6a85f07140e1829ca8570c7427c81daa84f13642a8858707de1402a12d3331891507ea098059053550662c393c6a82f0af41658b02a8270a8414d940f8c2207da847c587211d50161db9410a7ff000c06153b18cea08aa4a1c065128546c604391b0865f0cbc01093b105ae3a3a9fec7ed0056003405453f780ca25729fac89b009a1fb2197c351065d4fce8c78072a567162c1c892b2a7e313842bf53ef86ee0f029f6c75502e14e9e99f83910b1645d43f08667274e4ca2467d01f0b16233a9edc6e30b124fb28dfc4f9237e0c7227cc31d0bda0c82197c32f09f20cbc5f5539da73a4f6c58f53ed82464f1a126c0970c9e0932393c787104e1c9a9f5c06501bd4fa62cc8c4aa7cb08b487453e3805a04a29edc2b5055a2b3a9e8d41d049d4f2e1cf83c0a79308b412453c78aa640029e1c5750c5e1c829e0d00f22ad1216242911e8953161c25452518982039a874c38524a243a499553bf87420ea45e653bd80422bc29dcd41d04914e0e2b0871ea29b085c79248718eca4532197c38906160e2493a832e8dd7335465f821719bd0cbe062880710e227cc9c181f10c2a366c19786ea91ef23dc6558e71041a3a629d8c2b3057a2aa29d6d025077d203e25d82b90cde203a915cfed01cd1d4e3a981749de30de40cd4edd858e0b2c5fc407f8fda00ac03f486d90da3bc49158cee90db21b410682191db94ea60218beaa74b1e5c3fc539186f24e3607f8198a6ef0804738537183de0a929afc04b009e0a6a9aec2c705662c7a660ccf11e5207fc779486d99820804669422f871e0744117469d871e074434e430b875e0f3a0cbc095032d0086010830b10da0eb45f55347870e4bea993c21b043e081479853098406335a436c021061621b41d88bea90db00845f5835110d94b1e26f86f50dba4f426d5c77b000121b618583af10da07cc41293730c1636aa436c30b075e27cc18583af1cf621b40f18b4a90db39ec0f1886c865b39ec1968ea0861700841858beaa3cb01941a28cf69bdb158429648f5884e343a185c3510615112e6728cf1040e34c21e5c38711e90c2e819802106160f2c1a891e5089637b2953c0651929479658f8a63016e4e428c7c04d26ed1cee046873aa2a30acc0f18cd2a29b20ac39351418366014c0da513b871e047c05081a0a13b01c43f6802d03410f2e010830b071e0f2c5f5501b805601ca185c30b1bda00841a88b1f03c207c44128059035e298c05b8253203501f603e8ce49bdb0c2c0108351163e2e740f1835312d201946538ded14c635ac05b8d969bdb226c8bf80050fe931fe6388c77042e31fa6d5c8071bd90cbe1978daa9bdb320c6f682211ba535ae0258d6b00e13a3602580751ad7001405f4c89a212463a5e5c91f132f16644cb4ba789c615fa54bd2f31fda037a4f9ca550b322f324cac995042a082472e4995994e26460fe8ca491ef23dc1058209196923de73c8221194d1ba61c391e503310c2e18586e8918b1e643ad48c3a23a435a44dc1af112f012c89d47fd8ac203e23fbcf3719ca085477647ef842e397239dc76325e51bae02a80591b191ba60108bea8da701340a8469d8056098a339d2310c2a1cba338c00702a117f602781f6889707c441293ee86170e3c1e741bb9ad633b40658dc880ff00340554021877206ec1cf837b09f20ce41df87ad104201fc225802118924cec1858ff70b322a5a185c38f07660c2a114c4e71f1906ee0dd833900860bbca09844b06f601fc01082c700f20f0c3d687b110421d0c624822900ca32f2185d011060e4b3c61141bb80860b1c0dd882b0f6a0cc41e141bb80860cc4021802100fe0bbca098079058e112c1bd83c30f621ebc3bc87430eaa06ec4628229932e4d744b983b5277e187c260863f0d3906ee03c899518ba4f2460c8065076a33fc673914103760c8c07b812302ea150c62841bb99ce30641c781c904b60974185822903764efc644861b236a314426b84ed254d17ee59981e31761173e03281e319e24dcc794444b80fe4fca173c3b320210a3632d932680ff0b1c600807e845f028413141bb8b124d7a03fc2c706f61a4c010838f00864e3419883bb0f561eb43d887af105a1e2c3cc88210e9e1de43e4875500fe261403282e700f208bc44b889b16262ca42ca8b43051a07ac0dd817502e603dc19992cf17961cac59983e5096e1c94391844b0baa18cc36987ef0bf906ee298854303762d02117c065045e2eea146c5cf044d08be349859503c6089c111822f0372174c62185cf11860a322e7cce520b607cc0f880f91a3216bc0018553084e101c68642e780ca2cec5dd84210d26078c11382230372174c11788dd051b173c395921b0ce60b9c14645cf8dd21bac146c73922a108be117867104f506ee26c930881f3185482d81f100b214b203fd38d058e0dec021833107761ebc3aa87ab0ece0084177941300f23fdc99f898500ca01fc84e80f903762c4c5a08a3d0a8604d40b941bb97764d1c54140f9974e2ca49a38a7080ff)) (q (ReplayFast.packedGroup 6 0x191432082f5011e02443d0873f0f820fb499a8eae844f250c4f9826f0bf63b747bf823f0042411c5dd936717d60e94171837507821eac3d687b1140e236c46e88210ef2066497987250e461e8407d8103011e191432086d50ef6089a4a1c5fb1dba2fe450b8943073e0dd41e094630f5a31443ae88210b0e066439180f70da24f1c62b49f38bf63b749a5494397f2285c61b839f06ea4a7a44dc20d1e5121162c4839301424c522fdcf7f071617ec1aa83cf1d420ebc19e89f28bf73dfc8fc85fb18923dfc1c5889b108a32f484e937313e6013473d8bcb1c7e078c09a8a3c908b1664422489b8716226ca0b45fb9efe47e462485fb11362cec4f98cbd03c64dcc73d45fb98923dfc1c583af079e226c65e937327ea39ec6ae9401012a17ea44dc94327ee19bc0f18ed7246239ea2fdc07926e6226c73d804d22fe17ec00383f3005a518c0a892230b0e4af2a0bc3af197a4274026889aa80327040f189d8941b03f45065369867a50027bfcf7f282e0ee49b44b0383962c0a0efd1bd24b643dc0ef91d7132d3dfe7bf92baa79b072c7365285a50a0f3a7bfd417004252749e682df17f22b3c0e586491efd4f3657880210396526c046905327995276578949d03960084736925b265d52760108a171606024c0e5949b9aba43dc73654998396397a181c2e30605525e05181a2a92b0dd41bb8ab6a6c73fdc9b1549386f61c92a45c6f52915524637a84df0a4d523e6768cef086233aaa46c6f50df6491aa45c6fb0cb1522625b80e6a54b04049525487845a0df43be5485871a45ba9a6c65d2699512e002801502594f363328ed52896191c9e6544ba8962c0aa1fc349272a480a962d43f13090cd6171839927624b1419a548386ea0de44e65481859a3a3aa3dd1370afa51eaa18d431033151fe23d92e8a8870ceca21547b8b0e12c4a3d84ae86070dfc181861ca8fb005400780c2a8bf1be4a2f547b87de1352a3cc33f066d51de31f8266a3eb0e848fa547586fe03f49859202a6ef0e1c9bb54738066049aa38c0a504c51b3636684e105d951be19d8bbaa8db354474a80db1cf909b638f826d0e4151ae26a8ec28d0f16fc2e28686a8d3005400380aaa8cf005405550438dae0404821546586f24a7aa2ec19922ae03dca2e4a0d82022832a31c61d2076490aa30c349275a480a181c10506051a262d78688a8bf154c8874c5d87160f4262bcc5d0b2a315a1b2c399073e2f32180c30106c91dfe0828d4485ef031469e42f385ee0bcc3bf824885e30df4178545d8da24f1a9f6d3ed0ebd514e19d8bcca3630e1ca294295852a46c2178c75b0ec21e843c3836305e209223a0c0fb02061d02a2dc5e303b90a0601781dc84fb0a041b0827ca8b30fec4cb54038992500a6dac2151b69515ea19857d21615156368871aa8a71d74410819905f6455aa21d4430fbd4a260829288a8a31b7c36d8898a89f182c9cd5443a58a0eeaa18c2fd22ad506e36f8720a82b1a9c058461d86fe04140cc42278f46000430e81eb00c6089a9dec10524994ec61cc83bea0730e1c3ae882120714ea60168126a6ef4d1c81d933aa0734bcc81c8724a6cf1d743d683c317d54d6e07882eca66b00f48c4530b8ebe1e5417f52ef85a6432a95dc0211701411e8238b55068e2e72823c33d06822d7a181d04706054436003800f00e1418e36f85c890e30e1c43892f2983709a41328035232d29c600b8009015525ee9bb8e988a3b147474248cf81a632a244cc68326b519c61978671015921be1bb824e908b019448f4843800604a2408d0b5285519d615092ef05390cbe00680030159010e015915e8043008443783510ce900861978043260e008205cc3fd024a418a010c843113202e460d93bd004229c4a21881100ca010c19783b3036a0e44115802114e2510c65488cf1845210e44c80b9004229c4a218c1b277a010c1978845108620448ff897a913329c45f540b9804229c44379443277a0e1419c8beb221a2f3405c8898a21b00845389443277a0e149e587ad0eba50c260dc35310dd29c61a8886e84570ecc11549978b0e12c42be850892e70d34750486f90de513ca284873806212b2437d44f275108ae84e80bd009a06ba021c043045619d601082df26cd010e5dd8973282a4cfc1158043065e0bbc43787290d024ec433a935125f201e40a785770e16481465a8caf192a32cc218910c90df010c19c822b12e65054010944328360e1499f8391065e265c439886f1532298c48f8a8b2796019440887ad0f621ebc53d88210e9e1d542c585950e4a1c8c0d381a5152218fc368808d01ee0c4c96392bb02ea12d42a18a710c5e4cd499286b2932f4cfc19c82ef0746514c98587af0eaa265c09a8599276219d462981730a86306aa29c59917f5506e19780212532506aa0ac353008525ce1158043067200844b98ac3173a50549cf9435a04a4c2a4b9c04304564ea4197802105de510ca1a8729076a1a049d8867505461cbc03c814f0e1a1c2c9028c95196632d4657943f086225caa1ac02128360e149f48a9914c650d481293caa837514c516422b86a2010ea2b945500861ca4177941b066201e41158caaa8af4ea4a2ac32f00860ed493154538b322c12021d44f00865146750833186622e741a28968a89f0cbc1c483ad079d51361a28e2e808751340218bfb0b32298aa26c32f075a) (ReplayFast.packedGroup 6 0x178c38587091f423c4410a81fd1a563d24021c5e10bba18a43168709008612b4a5a84d4a97b178c38587091f423c440fe8f49297252ee10a8d2aa97318b438594b78e124b668aa92d922bd210e0078842a96b160c2d35201871648021e6c38b07620f541e682cf0d1552cea59816b087e3e32a59cd0d1a0210940b18d191012328aa58c0791a5552be2c385010afa13542545425871250941e754ada84a49daa55d1fb0e0152a678584251e09529e2c281a8a00316042a79000a94b0d549e154a385864fbaa50c3b322d206cc09e93d6a93f0dec1618649246e4fba854d0a90b3d527619d83bca937182420b47d5a4861b5c3ea49a786fe0662444c9a71111525e3da83c2a52f162494b522d871a0c2a085c10b2459259e1c8940704620c924b1c96717a615044b149678a8a14fc4b3543d86f250f258ac39f07360e6458a54839a0e10e46925477870a1c8aa23c38303354d0e1a99342a87b4eb40cd51938212464a984d3091e560814679530984364c229bdc203194d40ee81d90aaa4db09a41b8926c9e8b003400180a89b9f373c7a28c6f01ae34f20ddc1bb18fb50f463e80d71a8536868aa8526919f233c9bd8c6f01ba3682a21c6e103a617c29fbcfbd1a0e4fdc692543d819a034463554378afa15ec282542586da0d9c18f54178b3e42a41e15401802a001c05653ff81de04a29c4c38f04ca4e2413453f588e60f6c1f885c8a1970e2486545d789ba175a44dcca911363a1a669d40703492e9e5d38cd29f7b4fd47de84291f9d4fde2138d10a7eb10d42208faea7a70dec9e5519389c2464a2efc5df0bc60c7a792cf2508054cb62f08406a64f0e7c90d4c63807a4cb206dcc6319ce036c67b531987064c62792c391023e00dc0d04cd5a62a3c925d3d327174e081c10e8cd4974f4c9c66f820319f50ba617482eb174d0c861c8823106420c7c0e09406a78b4f1466e81fb19914f1610882051dc9266604a8998a73f101400485c8a70b0b0415a88788baf0ba42eb53818bd241e28c9c2e923254df68c08508a5630c4c958537b919e034406a8cb092f725ec73040bf800a000c05f4bcf89722f3a58bc2c705662c5a9b3c38f27014d8e7e38fd7086a346a9b0c5e708013d1606880cd18c13b7e6cd8e95019e3542069cedf01a635540658cb081a7033c0698c609df30144773c02f00e93b7e6d08d3d01b231ba467cd99119e3a0a375c0970126267a186c30d26c1088677382211dbe080410c86ea84433b9c110820b0dd53b7e661820d1dbd3b9e7738ef903fa08543754ef99e6207fc67d4ee79df23b9c1048cca9e1b3c347a28201043233727a2ccc9041a3b92786cf0d1a4a07fc7a2532d871e00dc01d932c946b287451a5315a62a355406b8cb0a62b036c06e8c60a59f0dc41b583249e4b3a0c9c28ca899a74b3c7908f250442334a967d2cf19de082c67352cf841a08247af52c58b76138a550c2c715414ac684583150a0d4a7e81793c506e5496e80783c295430acc15e8aa09e5b078c796523b80a6012c0c6521b86f648ea51aca35055228828f8c3a12435287615882bb1439437e3d4859e84eb09d41e15063801a4df27bfc00f000604ba36dc6db20c538ae1cf839d1531285e1b3873092870aa44a149f393e606da4a1c22d04f5201e8c0925b21ee12b2392c3870eba20849798725011a51da12ac2552909094e8f88f7e844f072c5af40918122089c1c683b124c2089c1d88091071a0f44048825312860b3c4034943844e0244129838d0762285c92783550546053c86f89431c55493e87b91d70341488e92782fea3e34d8c04850dfa58a4f4a85fc58925613b762c481a6942f089c048838d24e927ce4f98372900f03144038ff7142d094e0488253290a3b72848c01511b5094e11382530e5d36ee05081130341236e1db82a302a1230ea3e86ca852b0e64a214253844e4bfc058860d076e02441c6830b22d24504458825511b6094c4614255a5fe0e3418583b7036645048b480b113e60dcc14a825503420a8c8484c918dae041464840919b76024476ecedd1d1d373e6a78dcf1951374600293fe9b770244a12822718bb0ec462e4db5800a000c0604c7f83ba003c2d982ec8da744343694c51805e01c2624c015001e02fa61bd01f26f615fa50bc4d321be36824d3cc7f044236d2444cdaf1ba2086463f472f91620b7212ccdbb1b5e08046e84091854e0084a12823f044e222416e826f076a0a8c50b833911620964048872e84b3285c11386f311120b744588339076a0a8ca12823304de0a9c010823f18a2096485f8c37054a02463348beb29064e7c1dd87ab0f5a1d7441092bb189250dc4d3920d012142fe1da837318af430c1764c51942e089c44482dd11620ce41da82a3054e00845f59483273e0eec3d6875d10424aeca1b89a7286239b261bc889044e0b74145929297f307f473a4a17911200848238ea0911350941678a1711112f2e1769220942f089ca1282cf142e0d5489f4a17844e50941c592749287250c57849f381e21b2a4a1c1cb17011b2e36582ec91b722c416c47c1a88e1d823bdc37f23e1061e0f8937300b2061a39fc58b0226525a322c37b0676490c80790be85e70514025818e85e30bc4179819c8bf70e4c967416d82da50f40d64227989600845c08f7f26c6089a1d2d2431879024630e94310e4a1c8c97981991cda)))) (q (q (q (ReplayFast.packedGroup 6 0x109421f858709523e4c67f91a109613156384870b0c5a17841a38bb39f42181c5d98f8c983b178438587031f161c243858fa1084a10fc60e4ae98e121c0c385862d0c521784021860715d231545f986d715723e84212843f1f26106c1f34c558e121c0c38586290bc2010c3168ae90c0e0d1c616cfa11767109421f8bb2983b1c0c385862d0c0e3e4c20d8cfe9767340420d8f9495d32ba45f983471f192e562438d011f363e548d08d7296073e947cf8f8b086e109421f84871f323e4c67f91a11ae12ba636b8f8b068e2ae619e8b9e89af2c0c5ca43e799e6139c67f43cd9e82109479d411b99d21094675409181ee141a021cc1d0e1218a408d8043297e14fca5a80908087046c60e87090e061c2c31685e30c5217841f383cd00862ae41f284d6957301e47818f8b03fa4b6479c44d780861c0c38585e30e12181c2d985b10c5a18a42f083e702360f3403c8c1d09ae3e8478881fd29723d2226bc079295a2de429f809119222ba45d981cb067a3bf2021c7030e16178c38486070b6616c431686290bc20f9c021811b079a01e4a568c1d0dae30b45bc864f07ca12dc55c8fbb1922135a616c11b297e139ca614c1d8e121c0c385862d0bc618a42f083e702360f3403c8c1d295a1b5c5b64c1d8e121c0c385862d0bc618a42f083e702360f3403c94ad16da3eac19e8ba8879b52ec4a884e7079a307478f82151f5530766688cff03fa338c8aa8ca102c6063c4ba43cd89ce109421f8d1519a233fc0fe907719c5046e02183e70bc218a42f1862d0b6216cc38587030c0e1c2408d83cc92a3413c68643cda9760f348f5809112a216442c78993983a1be460b4951932647ac048818f1012455462a8c2d19a21364280858709ae254466d81fd19ed315621f84331f0608547804c2d985a33440fe8d00985b1fdc6868617084a34624c9cc2d19c252cc4c9853918a933864ba8c170a7631568f58090985b136428085810b0e024426b8951125625d48f28ba8925701a469143cd982201a46958c11079a024429c8c4f0df224aa1e6cc2d079a483a08dc04307ce18a431685b10b661c2c30387090236024464891eb185b52d44874bf9871a3b72546c57d0af61402487cafb0c9e30b208dc3e70bba18a42f1862d0e161c0c03c94ad121e0eb493e811b17162a341679200951b283c57d8ccd0396024c6b1411b8c5a01e41d6927d0b360f9c2f085dd0c52178c38587030e12141c08d8c55182a01d48af838b25563d1426a89511cca2fe476f490f8c521c2c6018a8d121e3152601c30b121f01ec1c582d880870f9c314862d0b6216cc3858607121e0e2c601830b18aa324404880431519324603c83cd2421315631680790bc216cc38587030c0e1c24283811b02ee45e490f8c548087300c38487030e1618b42f185dd0bc2010c7f38f191c523f12546c593151931561e783b10e01010e381870b0bc6300c3168079295a1b5c0214c038e16178c2ee807b121e0b3c30a8548921f243c381870b0bc650924a8c4bf0972300a495c59118a9243e38487030e1618b42f186290bba17841f389511a3e243c0488f1b19c1243e03d82d9075a49544878f0f00f1243e495812b19fa0d2c4ba890f131a01a46484cfd9f12386c7ce908519f9347e38491eb0e12178438186290bba178c3168f47012252bc26b8d1f1e37072c78d4d1f95d22b7425c80691a3d3d1e38485e10e06141c2ee85e30c5a1c2c7ec49518c521c24381870b0c5a178c2ee85e107ce2db403489510a0e47ac7a38fd9805a457c7a94f4796da2e5425f84d51a3d2546384862d0c520f9c5b680691716010c787807912a2150c6954f0fa96a4842021c7090e1618b42f186290bba0f9c5b68069172a12fc29f8f0f1f3a3f6469581fd09ae010c7a34ce195ba2bec29f86d71fcd33367a292e29257063c8aa85498a92333467e81fd19c115262a4821504123ba22a4cefb03fe3cca1f3c70b0bc617741f394c11a663f8c0218f52897b00a40fe90491eaa1dbc27387bf07d90f9e38486070e1616cc2d886291fc61c0c2e5862d0bc617742f094bd07ce192449583cd090602442a484bd298d41260e781fd05f23d5256fd4a91e8207f47ca43cd8b060f34a5545498e1618b438185cb0bc618a42ee85e1297a3f8c1f3815709062b7ca61854909ce3b622a4d0490a91530e2f085e30e163c147c681fd042a3cec0218d0c95bf163c048492b8c9252d4048892b15be163c56c4adf8df2164456f492b8c92024424185390a7e24ac9558af70df2164457e52ab8a0e4c7408d92ab1e8a01d2a5bc5870a010f9e2418079296e0f9c495c64900d234346688d011a6e00a427382f929850f9e03c864907ce24aaa5bc0790c924804a5b94c4a98f13547a854c5890625bc1f3c06507cd52de1678079298a10fc827cf05042a3e327f1d4bd0bc218a42f1862d0b961c2c38187091fc652da1f3cd0d19a2340469b802909ce0f9c1a5904ea98b34346688d01084a07f468c905b19c93f8e3248647241e135c04884c31ea339947dd8fe31ea200a427394c3a09e0fb27a8ce651fc60be47cd4e2989ce13a47a88e29005a457a7a8cfa503fa3d42a5bc70b0bc618b42ee94c31ea61c2c2f185dd0c5a5304a5b8d329ea73e9c78d81fd1ea5530ea6080791a65530678d82151f4d52f62f1862d0e161c24a5e807929773e84a5d8f10a97f) (ReplayFast.packedGroup 6 0x194228fc51f2399180e37d85268bb346ac26391b489cb132c35280af1ab2139426580af18c2180c26580af0bb2132c05782071a99180e26684cb015e17642ff82131a9517fe0278ee68bb31aa46a745cb8bd64002272c4cb0d521a940578d85043e353a25ed0630fe912a60949277025d0fa61a892ee879b0e340d042f980fa08641068e5c845303fc9f6938c83db0e2c16a83d08087010c3038630839f0ec4398411d875e06ca012c0250bb2073a067c04d005a44aa02ec607019e000c0fb81b9019e0174018870b007a1fdc104899080bb033c001860708421c2408e907f00ba3f347d984371fa1047606780230c0e108431881b90e121ac408e802f03da415c1e6820f045107b6067811d0046181c21086310d6200bc3848003037207b417c83cc84533df47b984251ed507b6303907e823b181c21080cf00061c2408e84a920fe12f2067c0230c0e10843188709019e07b411486b10e0606e41f4870b095212f482b84e526123daa272c43f1e9208147be44bd9f6610fc7e844a98046181c31886b103723464678907726f508a61148d0d1a5610dc69142298452111421f8fba84533efc21d8fda83db1c243038703004606e406783e903da34ac7e8908d04123d220f6c42100461c2430387030372033c1f481ed088a08a40118407080a161c0dc84a9091e12f410d8f72897b148490244a984363de2114c6070372467c7e6908d04123d0a0f6c023080e10142c38607037234648468ce50952467c8cd822903da2642254d08d19ca06e41018cf087d310843188693023a0f6c203840509ca120c1f4842b086634dc69191a725aa467c3528c6d1a6633c469a82450baa18cc32888031016083c66881c128b6076c177838f0db209a435f937e87d30474695842f1fb6467c10d8f7c823b047469584291f7d047621284331a19033e38480cf023a3b342128eae80bb01747df84231fb50176205842b00b90f36a548f1085f307f410783cd1e450476303842108363aea067c421019e04740118405080e181c31881b922f2457c03c8f4105f247240fe83e885f306e42c386070e1219740fe820307d23dcca2d919f05f104760678421023a06e21f4d1351e1504768bc915f1e8207f41018f0b03da3dca067c0cf023a10ac8d38ec2823b1c2476640cf8842181c384811d1b0230546f580cd019e3df48cf8fda823b10840118405080e181c318870b0e061c24215915f22ee01e460a80111d86461496986a5091e0a7c1f4811d03ba01ec13383ed95423a3a1f4c587226e4f1c26d8c37233a0dbc399870085f312bc2be92348453008c30384af240a421c23d86f5219107b612d9180839b096c8c841b98e163a8202ecfbb084a3f32011c0430bc2178c38586070e1208a40118951297610fc2128cd103fa1fdc68c805d03ed008e38480230452178c30387bd1e21008e11485e10bc6181c0118f0503fa17f479d4023839a0be432486470452010c2f085e30c5a172c38587030c0e1c2421b84251ea217f456f84bd1dda202402891a1233245140dc8d631b6e39040238f1d00460cac13b85ff07da1dc40f642f98bba178c38586070bfa3d4a114c4a9008507ae4ca8e611ce207fc65540298052073a0dccf051e3e139c78840459dfa3bd42738ef68087073402185e10bba178c31685cb0e161c0c384822917a201141f4834116a10116381870b0c5a178c2ee85e1008607345e8837b0b961b9c1a380451f1a3eac7d38eff073e0f5c36a86470c8206e491e911f0f561ee441687390cd61caa022c1cd0c0e1c0c385862d0bc617742f0804317a2172c16483471ec23e347d58fa71dfe0f5c36a86470c8206e488f87b90f861ce40228f3703d60be43014045a736415c30a8dd31f2a0a2c0228fa88c0707fc3018d0108ba3e52114cbd105de172c11483e906820d344ab43e99f1a3e9c77f86470c9200a41f4422985920c8c07b92a126862e8c1cc822906f64f82114c9ef068208a47d042f98df22eaa0e6c0430c5218b417c81cd17ae0d045d445478eba4c420e6c5e11d5e0be438585e30e060734191862d0a8e1f74212843f09ce264c68a8ccf03fa415c6714993a502013c0288f3f03fa3c224afc58323f51f7638585e30e12181c17c8f1129761ef60fe85fd1e91151e2f186290086073417c85470f7a4d0c1a08bc28f7b178c3148043039a0be42a38341069a257a2a3cbf3268625ac1a28b9e85f312a4381870b0bc21c24316862900863e845eb82f9182208a61148faa89531c2c31685e10e122eca17cc7090bc207348c687030e16178c1918123268618b43148fa11f1a0dec19180f705f227d45d493b1204a4c4217cc425087e3e54680805100ed07363148043039a2d8425487090e06178417c8a8d0c5218b40e68b6d0e1617747d08f8d086e109421f8fa71f363e545ca8d0123422de42c384b085f318a40e6804316c21c2438585e117160be425482291f410be631481cd00862d8417c84a986822d5a17cc6290c5a073460e8b6c839b1c24381870b0c5a178c31485e1008612a45eb8347039a304436b8faa839b0d1c7d584e5068e3e8417c8eff039a444c3de87dd1572264c2c885469573163c8f58c1889531c24381870b0c5217742f0804315d23154254870b0bc61784384862d05f2181c616862900862ae217ccf8d05f23c12254cab9151a3e845818f8b17c6)) (q (ReplayFast.packedGroup 6 0x39a68898009002201c47344e798e62419c3964e698386070417cc2f900fa39e40ff8e68a22715cc883c5ab219b16fc2db81c3038239b473d820103f607fc7678e8f230a32f2864c2c1059a2232854c8210eba0e048d894311dfd42362df8011099a41fa834c2e32779403e1cf900ea0cf0ed4345500fa486403c6b94ecb8b0215942d147c38f863acc76585151c6d4156004801b038e070418f831d0dc604a2827d07f0a5941360e181c11a9635340fe8d509cd7164c9f44da7819632f2123cd95048e369a0b1c163196509061228e6b04823a22122c247048a397a824c2e328f1392626189869c2b385464d8e4902ca37c270ad049191a057c70a504982b6056467b503b89862a12813c8151a054096150942f1e35408600680030155407e04a943ca03347bc3725017876606d2809c4bf0b3d400e3278fbc9ffb0ecc7d24fed816e3ff27f3c57316ad3f161c68585239e3f140d24fe3836a45047854fdb8972167a7ecc4e1028e14aa7e8c6ff0dfa17227e2c11d1f2a4c7a7dec37b246e0f023a4c37901261d24a234fab86a6062a0ccc3790332264a3acc75d104251722a3c0f70a8d141628292d70a0105d60ba8759077d3ea61cf8fa786ea51827d2c1b5001606ca7cfc58523f513c63ae88212622405c3914261820a13c212bc25704c20dca7cec06f00da007a7ccc5f90ba2109c3104f95810200cc0054f93836a0d9c0d34f8da3024e042564997a302265a7c5c2c1272a4aba7c4c05721013de631b860f0b91066e06f8fed03353d461db90208c23184414581f28017002c8014f47801652827a1c00b273d334e0058cd28643002c19049678016259a7a0c00b26cd08c600582309e7f002c94f4f3b8016501a36dc00b0db5050600581409e73002ca454f318016523244cc00b11313c8e00594509e3f002c9d34f1d801647fa78dc00b27ad3c6600593b28477002c11d4f0f80164a8a785c00b262d3c2600591229e0b002c9234f0380164c92780c00b257d3bf600590668cb3002c32c4ef5801641a2777c00b2199172600585c8803f002c00f4ee78df21cb276fcedf195e10946564edf887e10cc7514eb9a47212bc2014ead8062100a609c33b27612dbe4fb8b6f28c6304a738c60b0bf918063248a568083010421986009c83311c59c866f18891afe35f8b249c7b03bc8108e3386ce0692714c4d90a9e140270dc03d230246548c44e038c0e008c3184df99c5e32ac6f5c1591bed374e0039106994f226c10f8cb5040a39e210fc21f040e329a6dbc34705760f0a1edc2c127dd002e00583da90d7130c16694168017002c4354d85807e12e48544d818986167a6b9c37506920efa4c9c379132535c61d781ec8f83024c3e048eb87064e3246fc8df1cd9207640e88eb041e084c0fd8f3091d723ac0fe914c9a6f18bc38f4d35a50a01ea699cd2303fe3d0a66fc42d088e340a650c1010fa92c0e10881fb0426337a475cf2104023d7a46cc1011941232e5e1920290ef166c267485b9a1a216c68c486b8b2223aa430c0ff1a8921761ce94a290b7109c698483387360f021f0c36d282500761ce83792031004e16680e48017002c1db82a300160edc46c801d00264fea00cc1371c7d002e2c9801910ee130c005885d059a2364419801d00263b0c581886107c214c42ae846b0b3e053465e87eb1c7e057ca4b43e191b20f84435400b91b2007400983b105460534419800b10b6232c03892a69a3f0ec493e4d15886a341267ec70925fd236667e88d890d720cc435853b1d9933fe9c680ff0ea533f62b083e098db236c12f4c37876a31b2433c3b70545006600c8866818f0acc0634019803230da433c59310cd339638586bc99c30d140e582e328e9336e371856d267133460e582bb1ddd13c630e922909e1328636b8e0299230f9475247918f7a37f217fc79105fd31b634082a098ab0edc95b4c37a60e30b61db87f48ea30e043a89242833340940cc403f86f600fa60ec3af24c130661a89262978741542cf48df997a07fc73d43db87b6237a5d9c6a901612eae7668eaf09d238125d4c38906a249d25cfc2c707852e561a093b097170b1c9e94b79859e41325b6c6e50e412d5e2c285a696a30ecc95b420384063a5a4a8c38b247d23967b384291edd232e09a813910d522fe7de8433089210fc7d84815884a10c468445c3887a344a2dacea71d6610a465943dd826e37ba1edc3dd07b616ac2b788be87bb0f741ed88be87bb131c46584c70b8616d426686611daa191c47243db902a0f7475d83db084a25447664b0387ba3aec40a84210026002c214807519790f6e1ee83db1d5e108c75d48f5888223d2574d03b25912b7e3e5934695730b448ca43e987120fa24fac2b7212525464a88ec287c30f741f092da8f9702548f1448b8f96122a4cac38907a1264e1cf83be91b3163c46c49918da203dc42949518b42407a457c08d115e4b72416c4e709d2214a40ac3db1d5d202e6928cc9042633b2401c38d24a51fde7428cb301a2368a3eec38520251ee63dc8ec51d7a10b475947c38f8638cc2898eb88f8714442878e3c8f7b1ef46fc84e71c051ef627584e91d591ee63dc8ebf08623ac23dcc44308563ad2242c423102a1212344c6370d1219823b8d3a5228d1ce61c3902725b91cae026918a8db3443409646bf981e19bc606466b8c0a4702319c6330d2a) (ReplayFast.packedGroup 6 0xc4028845300e921e6011941a90eb000c8404863810a124c1ef48598e36017439044f385a240b224cc405080e126424784f30afd215e003800302a10b0e1c282c326dd0cd61ba8334909b161c450481587123072319c433102917362e686328e5710e447a45e3805a1caa2a7c54f229d176e2c08e288053176c014402585fa009211dc36f04750a062f182809097195c9a9484987424012178c38305e10ca61d08328908f45049ea44a3a2ea3c721adc35b09450cd619d8334907f0dfca184671a0c619c241cc39119a50a561ba8294906f0e1c9444835870a4caa382d33f1e491a1e7e887308cef0e741ed45bf87620a8a13bc233269903269a1918119b5005e34986770356070c73d826f0b8a16fc00880170d16032476b82771b5919de349826f0b8a16fc3458ed70cde218c05888e68037006c44945c783fa39b200dc1c31cf60704736801b1db608040fe81b91d9d006e1d981c11cda070c73d801100361b9c453832d066638fc0a5817b03fe32f20fdc1c11cda070c73d81fb1d1d151e05b8dac86570dfc97d431989c6477a188d21d1ff10abe2ad934884871a84357829e83d30ccc6cb40e981d222d20e3ccd90402344a0e2c1c31cf506660f181e91b5503a61218559109a066441b80e9055e41541c783670486070415181c5111e0d3442541c5909a090c07482af106e41541b3838f106e070415181c50576151a0e2c1c5261a4ccc47e4199855e20fa074c319055e090c426883706720de4004801b033204a407486d1062222e41cb902e81d320dc0e381c1064a0d9c15180e9106d066641b83790022160426c86e3278e1d6429580f720e21eb40cc8867276222ca18fc6d111210c661578243109a20dc37c870701d30ce41bc85b70012006c074930d063e10240948319038a0e7c0cc88b9065613b42758fbe865723345748884838b2344574888e81d30ce40e281c1065603a447e88b30b8e0b241cc888f1f7a50f41c7863f245d03a619c839f01d2264c452838f061e1eb4800882111da40d4442432b907221241cc80e9071e0caa2e3d0350586496a18fc5c50b7e16dc2e385811c52227c2668f42855f090c1578143220d0abe121883706a607042ad884d038a0abc2d5930d14e20c7c1c7866b84d61abc131431f94e24134049809510fd0abe41b866b10b20ee418f8367071e0abc0e08547118119ae37c8e788b6b0e74a4f4319838e070489842438cd62134004801b038e070441b86770b6a1c14398824306320ce438391ef02520c941c7885906f20cac41a949f111a215a18cc01b002219ac33b8155048620dc3438318906b21d42cb88f0865720d4a4f88468633002400d91ef025243d441f42438cd6213433b85b50e0a0ee441b8687003600440aa902f071e21e441b838f06a616fc2db81c30b56063c0c583190e42461473e8e2d1cde0cac1214705906e0d9c3828353063d1c161b388370012006c0e381c120aa39e4383832523de04a2343c5730d0e285c38245b5906e221c1b385b50ae61c122dac67721e216d400d801102aa20dc004835311a5221e335801b002219dc0aa88370e621a1c44383530012004487888d380ea063a443c66b106e1cc42da86878012006c0e085730aca04a43434705a0aa002400d81c70382159438992ea8d0f1c3438283228cef19ac33b9299076e005c3fa46778cd60edc2e383b9106e16dc2df81c71e8221342e28009002e198c0548879016216dc0048011002e31b48b485730166169c2d5858321aa12d425986771cfe3a246a7848710fd19ae4698837110e0ce43359055071e21340e08547069a0aec41a42af8386071415382af0d0e0a722a3d32727a61b443d685470645234e443866b069a2122335c66b11cd230647e949f11a60c7a335c84d110e0ce41dc883703820c7c1c788c10da20c8c07b93110eba1eb49e988d90cd621e246cc5bf0b8e1c02460c3b9106e0c7c1c785bf0b8e4c9c43c87010cd70a9c41b838f06ce15cc2db81c3038a4e1438f85ab21e219ac14e431f838e070418f89910639221e42688c1110d234e1c7888e918320dc1a985730b7e171c3808e9f1d2e20dc00881c1109623cc287905f1d25212e1cf83791095221e41b884d110e0e3c41b80e91092230447940e9873e03a2460c8b30272230403286e89183071c0e080f701fe0c9437188ee910f213444385951166223c455c399286a4aba074c379038e070445c80e90331221e42688ab110e21ee1cc8748909722e490a8198865b0cb476d42458aae16aa121c009002e02a4425928d10f509061208d5b048a352c1218d4e91770b8c82148b9a7820efa452c379275a4e4242cc39d0732216244fc54f0b45224607b9000911b4b343d6875d2722234a43ec70d25fd21e686488b9058a21f2157c2af10f22244161889e855f0abc43e82b711190abe15582af11712286264936a90df081c665483b87160dca1dec82710561e1c3da886f06c20ef241bce6921e216dc00491130b6a1594203801b025a171c372801100e6070441d88a100ce43ec41b48a1838232b464290f9197613b4452483b8012006c09685b70b8e1b9441d88a111b223022dac009002243c403985c50b7e16dc2e385ab099642347a188bb1dbe16d2883c011002e06c4833c1b30766030a73cc5c50b7e39e2734c5bf0b6e39a4318856f220d31b6008801b18d9))) (q (q (ReplayFast.packedGroup 6 0x1f049574f3985c6480c462c8c523e13cc616a89949e4336dc6214ef78732294a76fd0390fc53a7e2c88a949b6f164c5404d378eba4abc5024cd39526130c51583850c920f543348ffe95bf19748574a8d904a07c402c9162906347dc8e9858507aa073c2d48b5710c620c4935857e942f0ecc476d017036604f447848e9a27649cc040814091c7078c1a082b11e4123763ae92f3011a0e3c1a982dd24d9235e1a9943891ab437c41448c98aca4c32078c0f100b20542463c0c51b5922860eb91bd114122f69278e5e916f043ca194895859e0d4486546138c262252454c4df0af917ae2f5840091471b8ca13462b8c561af244ad05f083e015c97a48838df61bd42be483d87363bda1adc3af107a4c7a0cfc19f02420d6c6d588ed00ae487a0dbc8d3036d21a6317871f142e42ba051c09d0146007a432c3c506ce4ada42fc5890292234c2e48a8c85871924161485d806e434a427d24310561ed46db44ab899212aa420c33b1cf10d6e26c858903623e4c89c88d2803b0d6c2c8801c907b36ac0d9435b86b623a400e88d70df24bfc2c988648fb30b54a4247c98286158408a8faa8a2f13840a3810d22c1122633e8ee688cf15d469b410b822e0f1439f929b06d202740858141003e0d9c2b68467035d11361d98e9e86b7163c00e433786b60cda1ecc5c9224d0f5e1c683af19a5095640a8254803b237443488e9003a073c1d8844d07ae1c3492a43d7909e1f242cb8869003a217424483d9118e217c1ea83d70a6214dc2d585a7107a160c90986a909a10f6642e853510ca0f5e43488e9003a21741ec811d02660f5c0e786e70a2e1f643e984ef01fe0414420928f114521a62ca87c890bb47bc46a48318b0a45948e983d510c613d23e4c8d70ab211323b2c3a1026a02dc798401d803a22da226cb571dbe113442783d715bd113622685a682eb019c0ba431f90421d74988831f22ad11362c188c8803b1d9446488230912238c79d82cd1e7220c439488bd1082019c00e88a9068609d40599017112a1a3433780791971007624488bd00ce1d944648f3b10ca113400e885d109e3fdc441444d87ae0f643d887c90c3e1132418c4891e723d0494185591152053c45e88310b2e235a418c83110d2019c1a18139192a445c7174f418912238c1668f3907b223a443383b722d2097c058914120c647342598f729e733ce4471401d803a219279dc4c111793ce62b987651192160c24483d707b216ac8fd8ebb1d5e105c24d860f0c124f72798d1cb01c93c9620b90810b5e000c2024875880a176a3b2c4890eca21d45ab4f23a14646dca534765917a1d944274f1f872641b404d81a50142336a78ed2b91e37050c88085290df643123b2c4b70ec90f7e1db825f108e418c1ef48758aca1564241848907ae0f6475d8eaf10ea100a787c379069243949014f0b82720a52784c585072641b46d581a49e0b15bc2d34a8d87ee4af2157c353055d1cee1f7873b0da24cf4546863f115e42c23e7c5850b511f2e2b185a68ecb0f5c3e58ff8891343bc26388c921de133425a856f07ae238c32384890f9e1d949a38b57109d3c0e09190009e030b3477ec6471f793bde15a94649deb160c83748d188fa234276fc4b50b553b7659e80b715093a7e47881b690a7214c7e184291fa9214e22084351f65136e90188c5209106569d6819489570fbc2b58587022e4a5c0fd84ab09ba136c32c809d1b4e189423c473b8b0e214c8ab80f710521cec2554e898c5e132423c47d58a821f5273cc37b269e4e3a737c49b26c139a62c88e3d8b262a3a714ce3d0afd2f0e9898541178533e667882091e512dae0108b6a9993332467c81ff1ded33260fe82091991049e00f8127025a026c76e4b678072516a4f7c2e32499271e35f8ed6929315cc2d3489391262524482810512e1252607e810113dd224e4e3894901fe2d9a303c60700464612004c00911251a1e00486869b5700247ca4da780123e726d0c0091ef134ce0048fd099b700247fe4cd980123e92669c0091fc532ee0048fc4801700240054c6d80123d1a41cc0091071259e0048966983b00249fa4a7180123cea36dc0090db505060048140942f002479c48fd80123cc244cc009113123d60048f2291e7002478f44a38012128a478c0091e3523be0048f0e91db002478548e780123c22470c0091e0923660048f0291a7002478048d180123bf232cc0090cb117260048ef48afb00242e4401f8012007a12bc25703b507ee426857d2865002600481fa919b13342d548c18df21cd245cc6ab04c922d66998e6491671eb441087dc9103072c9dc4663868e4c622e2d14b0341121676782011cf5070e0fe8f4e838315649864017826a0d0ca16401185c61df2004c017038239b40e18e7b0012004446f90cd04023b0c76786ad22f245dc76a8ebb090a3aba2dbd2990fe9005e00b88e0838b131c87740e9a14215fa00dc647073e3ef200bc1c5002e03a412984c3219a3b0a00bc5b70726005c00d902e8b6f0b7c0e2c1c507160f242e285b70cc6070c0e08f530c9222020e2d02f078e07140e085c71d41229e26585a8914b36b46d38d5c902f1c1c26c855327b6205c1ab48a1a30200e4283489f9d1e32f41028e7a9127162477a93c69123415c6d0488fa4621854396488d8d7618dc35e48878aae1692442c1d1046121fe2f7920888a7) (ReplayFast.packedGroup 6 0x1941a6807d1a02074c1ab43cb80be0f2c00b887915b20b449dd4ad995b20b1c5534ad9873e0e7454a4879a53221e2553c37b07821eb44108c452676308250ac39d1ded21e6622869918410f2e00b805f014e21e445882c705a24a64502943f079627c61cf839917910f2e1bd946507822dd41e587ac90f3029c00b88b100be21e4163801b8036364c1cf88c9a8ca3082458c5851e3d21e60cc82cd18662f1c1a18399203e284c2c287cf0f473c14268448d93fa1a64509419991623a3a00dc9fd1426006c50a401780be029c00b81990f462ce49aa87ad0eba132c46487cf091a28123d1cb390332017c15a83b926d9066600b80a710460662277c6510f2e1e8a0ccc01700be029c59c819926aa1eac3d687670eba21e49c891ef09de2a2243ccff71409066659c81991c821a3443c48958982302243cc2b5077218ee16e8e8a83333fdc50280b125fe4ba432b863b07724d543d6875d1de202348058f4282eb160c0e285a525fe1f3c38689d7142627c41a184c11f35005e053805f02ea005a00ec01d03311d0600e8740800300740004737803a1cda3d1c01d0f4516b600e85ac8de30074378417582ea1f4e610939315dd05d60ba8c211ff21d743d68b3906f60e6c15a83bb06862ee20bacc2109b60dec3e989bf0b0a0e4c5ab90f1034a14c45888b2701ee0d0c0ba47d3856a4d543d8874f140a41b4878808d1b52302200bc05f0772029c00b82db29023112399c39d073628ea26dc39b1ffd005e00b83e387c64ddc61043e3986620f45a2401789b60f8c1bd8a93168a0e9c05b82b5002e2ef21f1c37b059a1ccc1f187ad10424cec61a859914f11cce34c8b31175e29e41cd89f5026a3fb234cc2cd06f6191c9068fbd0cd20e5c39944db940a16141c981a728220edc7208c4506f60b349068c2080bf017c4c142e1812a0fd202fc2e100be2fa21d1c80d1501017e05383a31046017a246d2af26262bda1aec2d515bd017e0538a0500be47bc60e8c3b112a518c5bf405f87462814053835d00be03143468e410fa62a0202fc35d0b060f540e781c5064e18349749205223a18ec31c805f25e61d6c3b087670e9e13bc26d405f818a0234049808b09622a0402f8b01154e2b042468ad880bf0ec41c5826b111e01e499a803d00be3cfa26dca3b152629bc15c887886bb160c98f811d102a0d7402991ef0b52030c3468e410256131c0028e0100e6224c0338cb8874730841d180a7140a1a6404a84db15024a64406c599188d1a666109347012a1d6c3b384db150213be3b28b3917720e9c9a244db875e20540f691ef015e04ac34c8d448747281405384ef101a2e1c2cc8d93039e1b9c7908c33175e4ccc1d1813509b62b9444a8b749e434ddc62244ef940a029c2778599101a2e1a277ca0509de029a6c9cc5b26ee30d2277cf21101a2e1c05b84ef039e0c9c0628d93026a2f1c9bb8bae89df13bc04a8c349e432d149bb8b30970f2a4c9bb8a78901b20548f7812b1c0a1a6607e80ff170d12ce16a928686bb073c1ea931f023a014c83185a709661c3403d43598c8e12ec15c90a50d320d741ac880c906b0ab411688349d130ecc32e838f04660b441468ab9270e02947ca4da980ce522243cc06724a11f1e7f792f285c30b84540814f0f8e38fa3e9cda90ecb02dc59c44ef98b630d425d8c5b168e30d415c864707e9123615c806709821d921fac0b701c612343a642e1814e32ec5f4415187de15a474440a79886260c0a882e11e423e947e883f510f2029a13bc2d104ed029e25f84b5014e08fc1608b3918120e6c7de863f0c5e0b5c35e43e3a6aa4f4c5a340a7897e12e425a8aef1672308460493550cba029c2fd87ad280612b407b87d318760f8c2a084ee87eb0fd443cc591260e311a1facf3b058e2ce41cd935524361ecc36887a90b3e23bc29885410a8a30ec97f8c0910f20fd496585069fff0e645884fd19f4a3f4462282c3869a0b0a7e8cfa502a23f446224b9386922e4a7e8caef059a3f447fec6471f7a3f8e1cc8bb89fa33fdc6104fc587362d1a7d2c2e117d13e76327809723b908be168823307260ecc1469387045e3e5646c942320493d4e47894489e9f029c97b427fa6ae09fa0a8c98305c23d4c7908f3b076e097c8a08f4f140a2fa460e8151188a0b34a1f8b7e82a3508c0a84f4f9e423d3c79d4f798d1a390476b4f539e423ce479d4f4f84be0edc25e4f4396722dfc1cd8fa69e730edc8a0825f253242443fa47c185c647c2170cc431e421f0479d898304aa4c1c1d781cf215a02c444c80231e720e2c11982cf112a40cc1b9833905c2471c176910d1e863d1e03282cb19e13d0e5098b9100ca03f4a3a8c870426323a79cd3071e6330745024f2d85a652123e0cf210f823cea60ecc4526662bba3e0c255130602c40e790ad0f82307440a8a0526660ebc974863b15de0e2c670d22113e651f41764c1d839e1b9c5a28bc7102a3d0c5c8875b05c60cfc3cc91f08f83073c37b80b1215a23bc33c86130c521f0425a84b9097e3084604865907e230748a484ad231e00ac8b947c196720ebc3f980b10f82073c5028f2d07163382796c6e719c20b54943833916fe3ce45dc4ce196fe2ee46708aee8f830d4479889950d523d1c79687c1154d3cb67968bb89e8f26fc4eb8f2d868a3cb27a1cb912406284a7a0c5410b3d3cee2c88c468f83)) (q (ReplayFast.packedGroup 6 0x190604d808b0af63fd231dc33f1175184e04d883885e718ec37a87710f92158495c814310ca0e4c3099359031e0bcc083801f01023fd42bc852922f21c848cb86e50bca435a31dc5610ee24ae40a18ded1fb2440402b8579003e02047fa46138f922d7443292b9104a15840a186130e0e37b488080570af2436c7fa461397362c6c5f381e30dae3d522fbc3d106de306a2dbc00f000604b211ec02d0db103b600a80ed0479159e46c86b889b7446c14f41fba80621340fd8f4511a1128e050801e891b1bcc44c432989ba22da127c0970c96093a00dc6c901e6138a00bc329002e49ec00d432980360b1c5f442e187661dc4476428b91e206d2098c13d0365006e00b801b0262125c14582e1065111962d9915a87f300c40c843f58e362164021872087c740848674329803604c41fa8193002e0d5481980af08ca19941948d5a8747160c4a44131851604c4170c5831292005a098c3f503260a2c00b801b0ae649241aa921302620b5435486b1015e11941ea87210e3e1b0c17080c50e4a34f2170c8150e0216bc80c413180360a2c00b9249096a0fd42518131091a0e1c17085991476490453c42e1968e30d454a827f8c8e0b82098c4a3002e484c0c983b107aa4a3c91391ef25c20e2c05784650cca04c469e8d5b016e09fc5a2413194f22a2452291f31455006e00b828b02620fe45f4801b0746160c1bd8573076606d42d28ef513e202cc25a83c10f621d3c07280691811006e1f1819313e2006ca32874918022b92246cc5b0b322a4a1fcd2990ae60fe45f48a15296a2a9a1fcc3b50e624a4c34188e7004615cc94c8c6d0c264a0c1fc806f08e904c6145801702622fa41fa848d0ae64c3432088c8891b12342b9930d0e4a15cc39984db18420dec04a8ff90f8e2a5c3ad875d096e01843b387ad150230241dd81ad0c5e0ce40998479278613fc0c644db8e4a12d43e38095184112361db85b7000a45a40598823016247b42b990f111de16ac2018629096a1aa473f87c71d0a3a1c04a843d17fd0fd6145801707c73f9c50243cb8ace440a098c1310d1a390431d413187960a2c00b83e3188a136c2b985a723de160c1bd83c10d323b3490d848d0f5a30a43ae813087c70a2c00b8bf7079627942b985a70b064ddc5ef43cb85163f9c00b42e989760fd2145c2e907720a2a174cc431b6e3cec1749307002e0ba46368be922e20f8c1e5873f1e610f8e63687711fc60f8a2dec8e10cea13ca1f1c37b1f7a486c1e0863f0da21eb43d9875d0f5231145028d811e024f849798531184203dc275808d0cd90ba66218be9002e0f8c6db8f3b0bee0dec1db84db07820ba43d5878b0f3216f459c8b7f17720cec42445f78bee3cea320c39f1f8917de1bd825f22d2136c90d8fbd07821b4431f87ad0eba17dc50286f11ff24bcc988808d01ee1daa2fbd06b11d22ce45bf8c3b0c8a2ee21f1cdb726da3de43b48be904be04cc3c7872907c626fc4288a1313ae272c9aa839b09860a543d8921b1f7a1b043a185d50c8217da3c7cff7188a3ff46104771872636ea3b4cf7917d2005c12f916911d21da450242e985d228123b5c8ef16fe3084a31945918751bc61bd93e101ee3cec46b88ee87c7136c1f1837b24363ef49f083c10da218fc07b87ad0f661d743d492f3011a31146c0853109d619b6a3d8c3a8bef1bc433685f70d351da63b48fff06f63ef41e0863f11ba1eb23b4d35507361eb47de863f11b91d9605190528d170d54916432984fe3112145c01705162fa4194849785a6484a194c017065249fc79843cb8cca134c76083cb1866193c580432986aa40ca145c28b17d2005c1aa868b00422d0c5c783810eca2a4405b876915fe08b424b8a11255e1d6c1948bc4892f347c24b476987160b5494384968ecb00845c783811ae248b457f8a11045a4abc04988808d17005c6db8355102a3a845bf833d177117363b885cc85172fa4251801705160d541d8825320b21a2a392c76515011a2e2c98cd28947005c1aa8c02892f166462c446588ca025c04a89b488cb2b9404989fc8797199413f8ec0866f1a2c39a428b8516166474f8a90851731642c98a9484ff191c3248ae483ab1194359407d80fa06b4373876b0ece1cb43c787ab0cd209fa03ec39d068604d40d6876b0ed21d9c3c7879d0f560cda00bc98300fa005c02f828b07462bbc1609299188a19240ea428b814e0f2c03e801700be125c577828b094634dc3d644a385824cc2145c58309461f4480b80b30176229c160828b0f621d3c3d688210e4a02341ec87d31722316c8078c4e8fa71924a49472581be038c03384b522b215bc44a8c16892f2bbc1608198879701f43e9805e85d31d24577428b87864f4c5c9426b8686407a03ec0a700be005c1e5807d0746017c0538017079601f44f88ff704d60b346228e89140a3e9c5bf426b80be029c00b83cb00fa27c41bd83c10f5a1d741d98ff7140a4e444f8837b07821eb441091570da21d7498880f70b0630ec2b29437108d075650a8fbc80fb01f40e2814f1c7e2e940bac067271501f67fb83b50b0608cc39892930de62264011865f058e01f41cc89d7287e2d4c1c782e703a6510c135849707f60ba203ec3b50e621bcc94988990046071494c807d06f60f043d681c524361b440ba81d527e640da0bac65f0e4a099c2f8849d02e901f614580790772) (q (ReplayFast.packedGroup 6 0x67c25a88950b0e197445b85bd0afe184e23e88d3077f154c31d910e833f00a402e84d910ce154c0cf8f1b220242cc37383b3113a19020cfc86700520efc02e84d911a200a44338553033e3c6c88090b30dce0ecc44e8612833f13642a9819f07660b440da88510a4e1cf444ec587116e18ea39ec59b1521067e014855310ce13640cf85870cba22dc2bf847d0fea0d9c1b7863b221e234c1fe80a50b7a140c01c866a8c77154c37d88a68b7b0ff405284ac80bb00a402e8175897e27b45b29463180d0176468863b0052017439e85bd0ac205d44b2473d8ac2166c267865d10ce1cf411983b305a21d6c0da80a510a201e413391ab12a6214c3e9c6230d4a4e8a39ec5310b3e1fac3da856110ce16443e944e1a356099a02ec02911a2166c31d84cf10ce2534270873d10ce254c02e89568e7b050c32e83b305a242cc78d873d113a0294226405d8c52188c02e86a52202212c454495792ae16444ad82c71ef9256e29f8c4092af0a9c07c86fd0a7e167c7f28f490fd61ed410583c2929b00a44a689631d99253609588671d9a381444989570a8a14fc3f5890b12b6263c4a687b50676264a44ec89d04cd255e2cf85450a7e2602270c59109c118ee433863a92a716445b748d1918a232e2cd946a918b12fc2618c0c90f316ec2d786fb10bb1b9438b463b8052164431d47c589d64e3a22ac12b1d861154702463b8c762dba320c6130b222f945b189e917422c8c19582e3067a2312309c591162a19043e28613068e407a309cb350c262ed23e2cb7b107a2c2a320c9c3139e276c309c1e30669067e0cf8879077f16445ec896d16c627a42a288ca833f164458a819f11a2239c1df87ad0f661d743d4859f0a8a25fc4a9832b122116f65e989dd28c62d6a270cbf516c6518c4f44471951e29243ea892088ab12fc44942f3867641a20cfcbd9165a301441e89f6824f1be454b4029833e0e4c0148589108a517c09381170de2026c0d44127a8be154c37c84d90a4e016c2c493db108a0e4c179810f024d0bce1c981a48227134c4df8ec28053067c37c83930b3600a4179814502250cce05b8b3685e7067c37c80291bda0bcc02b80510ac20ccc83b8a050b3611547fb8ff5119e225412d88b488ab3fdc26743338ac2067c37c83930b3623e41798113827e128c0d0813f094631541c9811302ee1bc47778ff70c8203142de909b09a60a3c66a42f38ac21be4502852b09c22842014c19f0df20e4c2cd8a9515b23fdc2388895099e3af41998029034206946fd80a1236e15e47528527210a016c0398cb080533fdc06790a31d4a1e9c6588ebd1db608fc2938eb10af20bcc8828ff505de1f146d58455119e00a451f43339d7a1be476d8ff7140a14ac2968e351fea138483b91b7094639d47528051066632c40b0843f12ad11c67fb819f0df20e4c3098adf08e206840d2809b014215e4293805b15ca46d442e845112ce0d5c38e4ae59d8612e45d58c1e88e31be43098ff708e200ec20490710c5a104c026847688e31be430980eb08e2016c0a544718bc611c256fc6f90c263fdc1c9859b09a618bc39687310e2e1c7c88486a90d420dbc8d682648c2714ac30982f2952f2a5c2964aa7954e2f2c8854ad990ce067a553c5bb0b82442a54ac55d0b363fdc54a4a978e6a470c97a4a95912a2a462678ec2947f096c7324a3b859a0ad451f4a15898612e45f14687876e195432d86868c7b34cc33c863c942751549c746138a5a281420986131fe928462518ff493fb27f485f4a058af214aa4fed233285127c632f86570af9279634886b493af0e7c6b945c988fa17224e5d45b266a11d24dfc4c3097230924dac68d0d7e3f82476c717062e1c7a474d2a90e5634547d6488181362202473c85b12c20cec4a948dd897e303a3e9cb150fa635cc9aa8b0a91a312fc25c8c048fa71f4c4a948c98c4e18b42be48bb9f4239340b08d0090b70d0c1a48b588fab04043ea485390a6216a45bd2c31095229e26c86db11060feca5b4895897e12e45fe48818142234a43cc4bf179d214683b91c320811b3e26f86ce877f0dec1df484981361bc2412c2c726091dae1ba8c128de3051437844a38136128a31dc4bf1d850bce1c9857909c23fd40d280a10259067e2c982f3033e0cb62c88a86833f3fdc2cd819f0d26130c9bc419f8ed616440cf8ff7065a18ec89d8b8d16f6254c5ac85411b0918ee7fb875b131218ec2a08c408c772cfc9aa87b30f523f6c613432d833e0e4c177863b076608cc3ad81b50142068401c82630f3a0dcc1448bbd24ca0d5c196463b8fa62efc31d8c408fa725144c78961056a19123b5c19f1fee166c2c8896d17ea2f945d08541097218ec5b1876b0e0a2f642678c908f3b08cc16882628f1f01cc85d804b03611dae2ae8ecc8ed30dbc8a08eee8eb70ecc0da81b3028e23c237fc4b917b5192e1cc8a588abf157c47c42f387260f1432582f30b22299c5478a490dae210452c42f38c960e4c1e292b705c20e5c17986ff0e6716445c246ff868e0b1c3a886fd8b2231022dec2d104660ed434092f90dfa1bfc2de46f58d024d42378c13f003d1b6623185008d93157431780f91efa3f941038f488d8304fc083818a8c9744ec325466d8abe19b234cceef06e519b600f8da72529192e08a919324e6026c00f81450ac23eaa0cfc3930b12154c7fa819f0349) (ReplayFast.packedGroup 6 0xb5403d80290d720b5490987d90b7e47e401482d50fca19742fd934d1e9e482411b91a50b5e27923f2c0c500f200a416a859b0f4f133c46746c38d862db239ec86d160621bc65f46fd8dfa01a439e91510b22258239ec59112891bf62c8897688ff332466e4299846e007c23f82988d9b389468d81591cad1ae67fb81138b36044a33dc579140a1e9c29340bf989202fc09644df84d217a413143f78d9a0dca14cc01f0946022a0e9c4df0d9a48842be41d191061b2c9104129800644248274127889210f4682405d8db60fda014c1d303a2049c02e838f005219742c381290f8a0a64279849d091713642a9916c825300a40e8848b00b900a60e9812700521f1437a92ac805300a4093869c8053074c02e8029253204a20e9c1d303a1197e46c84da8c7b1cf476741d180ba4b1c3f2867b024e07442ae863c83a31bf43f2929d00ba049c76681d12559195e65e864b841239ea31ec59b09aa1ae476141d184664b1c1c783b30eb62d440da81d1014a192c4b182630cae197c4f8828f0512220c31e47e5824e1a7443387c5818a16f46d646fd8b36049c50a93788d7312fc5e8469d8b222fba2dec5bd14b9136e168823315724e2435a902109b519ee14682d111b219ec343c65d10961ad4311857c8cf70b44963828d11b21a1c43b867a8d0f3a3c2ae862f1d9e1ad447e82130e3e1c5c18a8e6c8cf71aec35c862311c117362108483047e3b5c42588c90b9a3b3a325c38f203918f646484110c31184e37086290e41167688490b485330b44747828d0d723b0c33d867f01aa3c6414c8dac86831364293805b221d04a68b483b70d0e51f46e890d122821fd4777940d011218f497f4127824e017409483410dc621441fbc5530df21c5c31784548253049c2a9805d071e00a41a0848b025208cc1d982d10eb606d49c4918d07ee129a245c5530dc6136489b8587296e1f9c27e88b70c2504a6433889d06f204a40ba86088683049c0e9c59b02260174371859b284e2314a3541958822180a093c1d3024e20cc2c9805d071e4b1c1a0828d05a2065446c848b0cba212c55c857d011a188c778881b28161d7425a87e30b3e39a429f8a6a89173b7c2c9837914ee12e497d80950b22167c3b08a8f105a122a1a0c1d3024e20cc2c9837900ba0d0494e880509d70e7c32543418b261eb43d9875d10421ea47f583411cd240ec34e43418f5a1d747f580f70f661ea441092c70b264d4481d8a7f1132167c9c888d712a5074e02e8833068206540938850832b4b1c1bc838f0df20a8c396848906da0dbc1cb86790afa074c370940d16920c94046833901ee06521a0c1271066164c1bc8a3b068205d41e0839914650d0641987ad0eba3fac3d987a90b26049c51d8a39207629fc1cd859f09d6486a150c3991275049e419805d0052049c1a083b304660e3c9c3828d11b20b4474482a1271218fc3ad81d1115e1e721a0c83306f201744338b15100a219c3d687b30eba20843d48feb0dfa1a7425f85910f5a1d749c88b3f177e303c4c4855d06a60d040f1859d01f23cba34ec7c50b3d18262c88b3e82531eb43ae8ff912ad049e093883300ba219c37e860902521f8c3f287eb0eba1d3c3da9391104a130c34e88f98b222622304c6fd06f2182441282cd078216441cc8bbe904b20945de46098f5a1d7441087c51fd504a66c085911899049e4198379024e2c5409487eb0f6a1822094c127162a20cc1bc81290c130f041668251856a2cf2094c05d024e04a496388330f5a1d744108feb01ee1a34425825106a615840a188d7110615f438f86090a5909467f5837912b6254c9c686fc824f01744199169024e09443f187eb0eba1ed47f5896701fe25b2128c05d22d2049c419825112fe259a093cdd128fa1be439a85610286049c29688f90c1e030c777911d0102402a4bfc37904be04cc4b68541045236041a18bbc92db4d5449f4967a6aa2cda4adc3790b3e36044b34251a2d202cc37c87350252017496388330f5a1ec43ae88210e9e3bc47f5808d01ee256c1a985610286235c0c68251024e14b450284591b4212ba4adc37912b6130c4b3ce49271a30fa4adcfeb06f2167c4a9938d02ce004c61f49538f8a2602094c129162a20cc4a9946512af16446134953859a0ad4465c591169904a6419859b005245a44df84d31ba251f48688c551aaa04a404a8dfb183e03fc4bc469d876608cc8c983530ac2050c85988f1016604640c680610d3a0a9c07248a78b322682419c029114e232a02ec05d106621062c98a5c906701743b5c59110ce2fba0bac2b51065017602e802902ea210446585930ed61d747fc8feb0c3a29dc07b943b14fd1dae3d6876b14a12536a1389912875232e2c989a0908305d402e88a70b22232c4338bbf0732210419d86d1203e509c61348cb90ce518c62048a78052227643388958b22282a0bac593148616444338b8480bb05d402e845510a31644320c593150d11562a984d90df2517c39690150a4d05d6014817500ba232c320856108aa11c62c8859308e1115601485610256166c37c82a308aa1cb4702836706de133c35486a10d4a224c13282691d9e46ac249849f1d5e146439ec4271d75190646580290c823b342c8895b16dd190637c82a30e5a3b0c1b3836f0d521a843528c1b0e2d16f605b8b1a833f14ac293814522890176468805d09b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2476b866f127d0ba64a282b905d10d662cc9377122224041ea80b70cd20d62418d3771221146e0e783d50b0a474c4188b570b52218c28d401187020042457c98512ca22bc4bc43df8162219c2c283de915f261c44e837b267620ac3da89f5115e4e4c45c88b7097224ea45cc4b9124d22de1bd933b10521d8c32388b105923ef41cc8ff9120522be25c8916913b0e74780488d8b1e029a441c139026e293a43cc879139204044fd487981fa03fc5b941738eaa05ca43bc093157d21be11c801e90b70d241ba83ba90970e2c259484585524f22419c1e31cb920b61cd8d72904b0edca0491688f231c3476640198f220064525481b90b6206c1e193b105822b1a40dc37706ea2aea402c0290fdf163c00b47eb827205ca3c8c1391c7d0fde2c78c46805300a494e83f68eb30d0c3ac476b873e0e645da47598a8221aa269c5bf07ef0fdc4ab417380ca0d140b942bf857e526225cc3991e010fde3b58591002a0fdc25c89bf0bee12e400a86650b36134c3ac44b989721e4401487eb0bee00547968aca8bef025c2fb47eb802a164457a8ae914151f961c1895912962604171810524f11d663ac8ec08f2321443b5d29d00511d663238af28e7b20842c886c68dfb025c4d746258cfe189236dc03f14a11b661d081e312851b3e964809927a11ae626188d50fb900a635c80290b221b3a2a3c0c50a8d1b3e2df8c268d7312e400a80290d9e16fc2c886b91f3a2ab2367c591005216fc00a928b15e91b2e04b89988d8f42ac51846b9a1562ab234cc9210a8a29d2343c9890a8a303a052c0a50a4d189631286ba8bd3025404b89ac8903025404b89b2849f0b1412742578bd2095a1f3c3e70901190629b8ca089d70e742754639802a005a30cc04b0fd900760de801c8c070e1c3ac43bd86ee0ef2292c3b3204900a601485250aa3164c53b45258aa200a625c8028894f0d0c253405d9dce122433c805c8053164429280290c8114962c9802914ee00a451c8603005218e448e8ee7091219e402e86190fd61ed429242ab87360aaa31cc639150a0e6c77e4639856e2a1230ccf4114fd180e01488408bef42ac32791dc8b9b193c76a455190ce255a014c76b0052219c2c883f685570aac801452585624cc2281c39b05564fba253c37927610cee4ac833b1295120656582ad058a2c82238cbdb25162b2a208d2c70dc215f21fbcaf52726309a1f3c2cd056a0b04555414982924512134cc7f282508562a8910e825304a46534205842a3d8479b82051a01085667c821b26f5080e365869883f3422c253826483a737ac72641d19ba243420caccbd041a39ea0a5ce7704063a12094cc512179022e11a808a822700c4016850281f30134028921e814b07e42944071a21240840a54015805247e400a855d0ac200a42df859b00e21c5403d82d500f21354462892b136901c600a855d0ac200a42df838b0b3601c416a807b06a202942dd85af01f248c435d8687099d03e603c844b0df901c600a855d11a100560148113002a01ea01aca87016e2cfa00ac21500520e2c08985bf06a20d5407c81290c5e01c400a83d106de00d437d84110e2e14b430c8c1b19121a8436c403587ce1ad413482650d2200d42d881dc802b1364317838b0b7e0ebc00a819507ce074200ac015000e51f40db4071842a044c094802906ba18bc1aa8351071601c42df859b10f211c42c683af03a61ad40e886910c724fc20e9c6550cb623f447081d30e2e1b1c2bf8373046a12020e8c6b50d222a9c2d881d0825300a41aa8351042a0e2c089859b00f20fdc31486230e1614941e88129018a0dbca2d88b9119d14961c583af03a611fe292852a87ef0d441c585bf014a1bec43c871709b20fdc267865d0bed0fde35d860f0c05029640d84cf0cba1ad434885b1046e09a413280a503b90f9e32a88fd0db61c5a10ac029022601ec014838b022616fc2cd835101f2085434684d309aa212c1e8836d07ce1c2c38886cf11910f9e3468ca7217a00bc0ee85e90b66173476a414ba8ce052a10ac21500520e2c8b7811380520b542df868d07ee166c089884b07ce11fc26a84572922232223fc02907ee0b5410ac0c504290f9e06282d50b7e1a346d680f91dba12149ee825d1cd908566d686b91d85044e01482d502250116022821508fe0f9c0fe8cd709ce338a1f3cccf09ce331210ac21504123bac77284e71dc10116022873d199207fc1f3473d9e6a3cbc2738f2a838725ec0e1820b0fdd070e0e18f1687ef00a41d7838b07ee0f3a292d1a30a4d0fde01483af03664c7c1fb8dd122fd0fde01483510e7a0ebc0d9931f07161fd4a088dd1046a0fdc292870b0a4e466465e8d5d01b23b0a292c35101f20be48d689cb0a4a1c5a39ec02905aa2342364c2cf04660e2c9128b7882a7054c6428cab02d232ca35cc4c31db914063c88ec909da3a9a038c02923f200a435c87e505aa484c3ec85bf00e24f6c08786c90b22150471e407180521ae416a807100f5043e2c88593124101c601486b90fb203143f2862f0aba0b5490985bf01f211c42c4884500e21b6408789cb100a0a66032873c821f21142c484d90aba104c208844f0a02140c36d810f05311b6631792df0822206a038c4d90c5e15748bf807100a214b447e87070db21af240dc6bb111a1a42225c065089520166de893f016e24723f2c0290d72) (ReplayFast.packedGroup 6 0x27405186f1031a01446f686f9065912fe25f8a7f0a82247225fc59f097e3b342ae8a6a896700544d08ff3144d0f2605383c90b262a121e4c175014e12cc1e4461b8d8e29f2259c5930c720e6ca4f8a2688971be4a2f85530c120d0483843c9814e21021aec38906a6045493e83cd06da46fa176c35309120bb4773867908210bb62b092fc84ab04240c84175814e164c51c40a782ea20540538b06846f1dc41c98131228250143b4820303420dcc39a91c70b6623bc89740a7814e05d498d87ee83b302540498ab0814f186c4a580a70c360bb40ba81d9071642b40e783b726ca08dc67041d985da029c402817525fe0b541c584b307aa0d7438580792462112a0bac61b02ea2d72053c61b02ea0bb40ec82550b36029c28683c8814f029c2df8aaf138a4ccc5b043c98b36223212ac25516b90bb630d873283a7074c0b2815f1be507660ba861b16ba35c40ba861b16ba0ebc3a48a8d04f60acc42681d905f109ee44b931e83b307240eb81d904f6001400385b307920bb43ac484d8c5e475403c884d19821ac445a47498c3605d45ae8a8d0e91213625f8b648f93328c680815b19251d668d981d88e931d0c8be80790c5e070a3a1c1eb23aa23da379c55d10d1186e379861b0e7731543f744c397da2b2c2619300846308c4a15472792624ccc4c6462b899218aa379d13f0c351b662a086b889a7134c1adc58b22ca0d6c0d346b78b0e21341f7930f2805186e0ba8591102a2fba2ebc4c90e7513be2ea84ee81e7175c08880f3226d173e11a90308b8300ac87144ed8b222bd21f3ce0509da3aba19bc5151d75042e12f813d22d231542c5810b185a02242bf84e30b6616ec2e086f311de0cda150c3e726d905d60ba82a1160e1a6c26a87ef0f922c542c88aad0e92270a0bac69b02ea1354399417582ea135643387ee82eb0a842c884d502ea1f243f74175856a0e6c1bd81750f5a1d743c185cf136e519457545cfa55e20d450044d58b2245d45058ff315e90a862e784d50c360a8434d892285430a84a4f461b8c361a6e2c786388c3724bc459850289ab173c26a86390a760d3443544d58c36173c16684c305861a4c1dc859b153a135444693db153e1d6455244d585b620142cd89ad1d062f0c552888d129a135230dc5cf059a130c2c882c30d260ee44fa858f0f62005c31c874305b62bd446086690d360edc3f9861b228204a2304c6e32831173e30489870c122ef4304859b0b1e029c2e788c10cd22cf401f87ab0f16163c31c86d915e5173e46583b90b1e18e41f382db0b9d182679c86090b222efa304cf390c121c9c47c858f0c72164457a803f0f5a1d7435b92af1415226e2a290128d6f166c01f87b30f52163c05393db0c721eac3c5834307324c8c31f83b9188215042cf84b511ba0b5c31786b70cd21b62393c7331e722e0a35dce4b2462390a2fac6810d750bfe17183a105fd09ee77991d522fa474444d422580d6330a0f3c1e704f617d4112424b8e4e092a42ac8b7199e3c541068eea907b1e1c42a4127824e20f245cc00700060552351c6a3016122de45b82010432338a45bcf4d03fe34b22e6c5cd116e085c0fe8f4a916f3c4c1058ee88b9b3e8c77d82011e65049e45b81270b9922de21b8443088a3422457cec7196e059c6ff48719bfa37bc0b08c8490c734749b184311a1d20f6a418d1a901f00ec20247e5839628b2372d12f224a1b923caca2d0396291a3afc85721e51b3e90587de85d30ba483f467583c62cea330c4d90a0912be25684af07fa11f400f42298a6e08a2307c561031d04661bc86608213042408c801e837f514c5cb41bd837a06fc3d0435982762562155c5951305097612e82ab06b235c433a8d71123a26242eec5970b7e005a26dc98912b21bb44c143598556261412e835905a6200c05784db125a241c04982bd1a9d136e4978359100624248f792c90ebe1e541f482d300f60ce43f2435992f21b3c05783590bba166430784db12022454327881510e247bc49c86d71281183e47f8913102a47bc095860e89b743c403c8c610c9e136c03489048d9f32ec2ee86758b32247226dc383045a136a2eec5dd0a3626222eec35912124bcc3b08787127e20d449744db855a1b3a155c98504ba0aac2ee896505a208cc33a839f101e247445883b3107a0a341c7938711b2136c31f82c71f7920f619d835710630b1c7b0480f8b3219d22eec5dd12f1196e314865b0d7917762ee89648d931b5c13044f1870e13c22eec98504ba1b241cf85dd058e519440789008bbb1b242ee880f8b0a47ec3bfc595002d1b26364891d1e722622364c93f035602dc36484cd018a01e44b7898900d2223c4ac81e318e51b262d585590d13165c00b42ab84ba0aac4bc8965125e193c33a839f05763ef233ad29913110aae4bc893f12ca0aac49746618c3a0d1c8724611a14e19d46da86c8813302649dc92c88c1f24943bf89308bbb20f448445cd9f6e3f5c21f8d1c890b4fdc45f902685d3183c83b829e84bb2614457825d0cca0ba44be932f12590ba6457825d0cca0ba21acc097012a23fa174d3750b9a24d212ec979130e191c8fc82e904ba474c65d851b011a2454407892084bb47e4323825d10620d643378ed50d123b5a1acd3771201097676a83d518ba18dc12e86610c2239b42ee848485d3191c8fc83590a36474c04682e91daa)) (q (ReplayFast.packedGroup 6 0x76c1f480f326662a120edc0f303b62684957875d0f5a29740f7c2c109d64fba0edc1db0246002c1a980f3024a4d0499981ef14ca21ec30041258a62268c299853f002e04944ce41ef8dea005c2998a7e83b703cc091853100160d4c51484bf0a66005c09281298b2228c2092d2c70df204949a8412381e62684079812307d21542091c0f30016048c957875d0b22163c3d680170ac2210416083db1d0a0e6416f86f514b10496a108898824703cc510800b06a64edc50f410f8d961bac5124109a0ae07dc305847681e7002c0798353024645a405d80bd02120c8c08791c902221c82087c0f3021e45a2091c6dd0251043e079800b06a6043c67e80b1051e0a5c5d3411182fa097a087c0bb017a0952079c00b07664adc10d40b9812a21da005c69b100a002c05480f301720bbc1e4800b0dea043a079c0b9022203cc99f85930a8214ec00582ef0792164409140f381e6044405c837b0b2615142a0853b00160bbc1e48591024604944d28a6f14a60e641a1803f1cf24c8c3d686d10c7e1d7435b41258a621b1c451869882472a3c37a8a8881e703cc088853b0a821514005859314be296c4518a608223164c2c880f30172002c17783c902222a1c97c8ecd0e1a25ca088ca670dea006453040f381720bbc1f483c881e326ac9578a30817320142c980f10016247405c800b144e1f7441587b50db6297205cc00b017203cc00585bf0c4502e6005891d01721fbc00585bf27b6289c36c8e6881e7163c54940b98172164c078c00b150902e605c80f10016247449785b512c902e600580a90b26002c2c880b90896268451387dd105229fc3b188ea81e32ea42c985910173002c25940a98b1e36da012c58b0cce20e2005c80505de0f24005838f0466009437183b30172405c05d80bd1e7d002e402802505de0f2437183b3001602a405c80f10fd207ba078c2ef202e0f22054c6e301520ecc05c88f1202d02a62c384dd022203cc14185088017002c012858705de0f2410886e3076602a405c88f10fd2137408880f302a2142438a83fb0932125435e40b98b0e0ff4092880110ae06ca054c2ef07920ecc0d782ef07920094371800b01720ecc8bf80a901e61ab402c889e81530bbc1e480250dc6084400580b922fe0ecca0f823906e21c540548123259e095c35a8293194d02a60548e8f1d9e08c41098e6c8173161c1fe8125100203c2005c2ef0792009437183b3017206cc2c383b310ae418c0ed837106d650ac00581b48173154c05c875a8507460427d832284774fdc24288bf0c66170a118c3050626095c4cb421b8b220fda108c805004a1b8c17783c90766084407987e7051508462b488d083b718ac47884dd022219ca012c025100904a63708899016103c61d98857035d009e2178fce804b0bbc1e48025025201e426483b301e24b1c2ae875b036a00c401392b50cb104a617783c90252076c1d981b503df0a24142830d11bd04a617783c9004a04a403c8567258e03c2094c2ef0792076c1d981b5036604a48a9889e83b70bbc1e480251d12084410d839104560bbc1e480251d12084410d92b30462512428b8391260e0ecc2cd823b0aee184c0ed81eb05064e1c79f857d03de49ba11dc2ef07920094744821104364acc11894490a2e0e4498383b30c5e132411d86e10dba2364359865911ee0a0c0f78f3e84770e4438c83210d4e076c9e793d905d623649b8870084373a8410d807927fa18bc2648f8d2769086e65e8ea1076606d4144864a8423084417783c91d423a3c10d80f11979084601286f300f23a843998e8e841f34a464e85151a2103c61d986d30365009e30c8872804b083c40a82ef0792234401282df04763a3c1c8858b04564ca465e8313042239b2012c42105de0f241d9823f04664044a118015061a1eec1848e6d1c0a3b64012876f0f7e009c75783f3089a1b4c07888de84770bbc1e488d1041e20541d982df036a04a411d8715002e1894766423b8c5a189c1d992c70eb606cc1f991531192227c11d93a30c6e186423684ac825302f474783b31d9e04a41098291061a39b2107c20f1d420bbc1e483b30e6a404400a8657017602f414488850b8e39ea32bc3b3035e1b4c07886568e6b083c40a82de8e4f1c3c191420f85de0f24393820e8e67086c65e4727876608cc1c79011284618ac05d80bd11e22214a38462b8766507c0d7420f9d1e3a8410e820f04363b3c73691c9197908c61c880bb017a29c411841d383a61f222efc5df279d189629d85330e4e242a2b3c4c90c4a196431585668d5b21bca0940b989b202e228bc3b30a2e4acc4789449036d1a9e2d985af0e0119ce9be83228c47164454d4019829e0062304c59712310f262c783c9002d151e3398f2887930f24053854702e90ab615690e68afb188c35386ad233a15f2238c471150d154654286b9144d0f261e480a70b7e0cb2259ca9b13564ccc51844718cde2a121e4c01709660f240ba80a708e215442c98015005215843638a3521261cf43d64471802a11c2052d05b0149140e11682a924ad12ce2c980a71502029c0ba84b30c72182407b93db14ba140c3d6875d1fd6268225fca290a7e288a259c0a702ea297425f84b28d8f4b1c37c84891dce19e4208857d0c521c5a281c503144d12fe959858b0722297400a8a1d21261ecc3d484bf23260d4c2b081150352) (ReplayFast.packedGroup 6 0x64196863917de31341618af4877f076c05382a106bb1f541adc01918810cb6150853b03b6029c00c8293069221ac62642a187da0a82194c01917090a8600c8988852700645f741db8b22164c00c8a868293006459f40a994160066064801902920ca4054414980320d72054c0a901931a6c06440a980322e0c00c81490d3602a414982c31565052600c832d16b90066150835b00320d240a486f525f2005c750853b0f2105261ad82a102ae3ce400c835b0292164c7d3839903b505261ad87d50b1e0a840a4801700ba280a00cc2a106b6055c19683bf0dea4c1c00c8016877f0a841ad8157065a3ce43e242a189aa0efc1ad82a10b26163ca1f863907dd0a861ad813d05420efc0ab814905de0f2400b935107b6161c2a984d928be23d428243db8faa164c4d142a1877e0cb41ad82a10b26163ca1f863914690a861ad83bf02920cb41e4863905410f261a485970a760f6a1dfc32d07d245a405983c90b1e18e4261435b86b60fb479c83ed130e0efc1f6835b1c9245a405993010b1e18e449743bf877e0fb634d80a887930cb40a489e0877f0524484435b8b1e18e42c9835a829313541f683bf02921a6c2c983c9064211543f743c9815204f41e443ed877e05241ba869b07da164c1ad903b06920fbc1e187ad0f6620843d4872311364c0c3688a6b284e005a1f7c2c1059a28ba1f6c0a9027a164c1e4c3c92726246a1dfc2ef0fde1be400a83bf0152162c77382a306ce1f840d285b721ba04b4077852b0a5e15748a242378b2e29fa0a4c3e90fde1be446083bf046e423ca2f855308fa1f6c42f8148846f0fa4196823717ce1f544b24237876e0bbc05482e1046d0fa6196884087b721ac4d443c98152244a1dfc029002a02a21b8c233059e18421aec59314850d6e054891c865b16fc3f74329a60e029a191c3490f6a1d1c925885a864318bc264815107de15a4194846f00a2028c85885c928ad0bae0f1833d1ac906a687b91d703510a2e7a2901a8407230c4f94131872645043b88131040508d6026814c8393099413385f1046a00dc24e80aa81230dfc17781c9266a024417540b981720a2a186c2d120810c261ba8347058e0eea182c6f927050c0e7738679091218bc31488a9033d0c0619e87c0834743dc8eb81a2850b03f414240f58de203d400f42bb8576198c0e5836101310bae98589a6854b0cfc181429785c608b40e5833d060109862988260835f42048e68057035d0a4e064894a850b04144c042698cb623ba0cfc6f90ac2067c773423186ea0ac4922421b8b0e12ba109cfe707bd02661c1809883f70dd410d4025a67e00920fbc3a10a0506361c684d282eb0e341ad414182ea2c22005c1570015027e04f85ce827b055c402411586e209a2078c45f093102a60548115046102a62c9813d039604540c680a9263a050407880c90ad622844d085d7015e1bac6b140f183ee063490980c9015215b4450818d263a04540a0835503f60a9c16980f1133a29d451b80930396481c11682f11dfd03c60c680a90ada0d5442c86d101e220a4a3b40f1831a02a498e81150ec603c20fdc5911491050608a8a8526660634054931d028103c62c880f083ef0634054811501920d542b685bf1d9a0a149e682128153164c0fb80a9022a164c53f40a9815207ec0c680c906aa119ca5285750c5e1b0c2f682931a3e200c35387fd03850a4e0fd80a9031a52942ba80c906aa18bc36185ed0bca16c42d786d1022a0e1439188290ec60a5c00b85bf052602bc95782a50b32282a152c6eb1b0e267a14bc5331f423f9410b8f10852716fc31784c90de61acc16986908153164c0548115031a347c19642118e7e414c04e866c8153164c108818d022a16fc0544211822a08420fdc11503f6063429f8533052616fc2c9859114e90a4e2c98a6e8523158400b41fb8b1e07ec00b428b8dfa274a142d1d722fa0642084c05502110a0e1aa860e83f71584766418d831a07ec565418d83f6063414186ff0bed0a0e0fd818d17b507ee2c981f70b264e4c0fd421b873252720fdc1fb031b086c08a82310b26063212bc6d7264d063608a818d04ae0a0c1968a7f217e517c84783fd08fa1bc2141c1150151095e0648115109e290a12ac471147108c62c98a26831b063410dc1151081063610d82310b2604545138ff31472163c0c642318b26050210dc593022a0cb2109ca410a7229120fdc11514ed07de08a8a2683df0d1c66841db873628ca0c6d29d1501050608a89a0827b04540648a42825315b42c3814309b214a488883bf08f61482092c56b03f5045639d81148217042c091c73f024604f47a9814082470ecc0d9411584364c6c5a882d707d903ce0e5884481930bbc1e4800b01921fbc0fb812903b603cc2c9800b02460454092818d03dd04a6079859302461fbc0058115024a04a20edc7ef01e6002c09181150b2607dc10983b906a6158409281db03df07bc3d688210b22186a109c00b0b22163c5188125145507de079800b02460d74420418d8ac24b1c1a99193022a0e44959858b285606a41b68371013a028c378923b031a013c152861311b1076e8c9811507224acc2c5942b03520b7c1b68371013a028c378935f031904961a992c70ac21be49a886850d06226420894450e39048e2c980f3144e002c1a9812301e6076c1f481f7024a08462c884b283ef))) (q (q (ReplayFast.packedGroup 6 0x2459943db801227021e4c009163d0f160048984878700245fd43bf80122a621dec00918710ed60048b4a874b0024582438f80122ca21b4c00915b501f61a18135073a0ad405b807c864f158c28342b98006003c2e28ff484ff0e7ca1e42518b0a403407a42098aae3bd2102c1b5258233620dcc1b9142507ce1bc90e52721010602086270c5a0d040f981c50c5e081410492ff076e02c4385914318060b7458d825117c60ae40f1854684a32fb415c864703c63c9a104c62d0682094451c82510082189c316834103e607142ee80c50c5e0b742de8b1916420b2c6dc84bb0c8e371c6e6846d0d3e31d439682090e163702128c2050c4e18b41a081f30c5e09441a081e3018a3b746df4251840a0104313862d068207cc0e2862f0572094413f83d5039e450c38580090b7e005c1ea86690762073c0f1836905b20e2c913825d064e04e41a286ba86d3078c15c8f270c8e29da13fc0c505ba16f49d74251840a189c316834103e618bc06285dd016e0ae416e93ae840b15bc5ab862d0c5e2ef41a08b0f00820714317862d040a0ae45d689d514a212ec13f420585720d0497f83b701621c2c8a18c0305ba2744a088b990c8e02546b640418c5a0d04317804104a218b41a0862f07724d2a020c6270c5a0d040f9862f07720b74166856f1efa43bc004846d08ae33c41028f471ee61c2c0208f8086830d041aec3b50e610d062469292865b0d9c8c3432980a21072131c56d1efd09862c2932884af002456186ed15fd094e0048a0682471b5c13041178042005c2b0858b0b4d03d601080170ac22d5c00480f517d5044e01080172572098c95b40f58042005c2b08b570012008400b80f518aa05e41518253253a3b9c1b3839706060d04334830506720b5c09182e1117903d60bc8021002e03d45a8834110ca0ca207ac1790042005c2b08257022e50a426c83c5253642fc196943306d200dc04e835d01ea1bc402881130e0e37b212bc009071e28b454c8a4715160b0412b432d80122fac1bd86d1074a0cb439143a5801228b49c98a7a871f0cb400483a517010d7639f818922ba027437841138b12045c26c929b0aaa044c4fe86c103160514051435b80122adc3a88af8869312748db40d999ce3d6c06c8d68844f00241138ace868300249ce42e180121e52140c009292909f60049440834f002460541799fce0024060921904a5030601080170ac22d5c0048021002e0d0417082330ee23fdc1c9856102f21bec12988fd05a213cc132809b034e3394267827d01ea03041f0427d882601b44e541a78012008400b86f10d8219b40c784cf08360a04823883100121ee45ea41798012008400b83411fee0e4c2b0834906b6041c0bc8181140a094c0d382d10946157c13e87a686b71dc41c981a50342212450243498012008400b83410ee208cc1c983c50ac21b041a4809b1fea0684502817704a60b4427984df19aa1aac36143498ac21bc400f866d1bda063c20a841a868300241c983c51fce4d7400a832980122cec5c08c3d0c8a2eea13ec14500ae37b2093c069024d048e004837b07761eac3c58b3b177619d405b827c8043002409192910041048e7f3812284e715c4466412380122e04091927f0215048e0048015021600a413981230b2e165494c8a9884e70024139859706820ca42ca8c3886530024194859516090d06983814884e7002417082730b2e165454c4329801251bc194432d801220ac3da867715e10a4e00482930f590ca6160864f012e0ef4855410b9fce002408592ba85cf002401042c380122e02156c90f0c92191c5714297836206cc131c367272d042e7f3800916761654004810b189504c60048c3c8217002414b826305de042c12f9169076e02c409980b3282219a497f929b0dce04c461e8009056a0e6c36b82a1045a43a415686cf17610a860048af0852f0024131868b17d50a4e41083a484ef00245dd42639fce076e2cb814980122a0a09ec6d7052d017e004805e8193002405b8b3a8153002459d40a780122aa458982bd24b9017e0e58ac28053002412940198012312a00ac00917d5002e119838f05ce221413140098192164400c8b850b220fb40048019100a017ca31858f002e0d6c4a686868013164415083ed0032002c004858f002e00a426c894d0aa6161c27887e311ba167a004c009014e00642c78639002e26dc2a986b914360b4c15e8f7c80170a841f68019002a163c31c8017001600a426c855311ce161c2788f8b0f5a076c49b405f801202a200ac00900322252005c0190d3900262c880090292002c19440098b22029c0a4813d05860a4c00a82a104ee017c2c780170aa6423c0ed847b0f5a18ec410834100124e3a161c2a1002a164c02f8149027a0b0c4eb87b30f52226c1908a6a85870a840538019029204f400a82770b26017c1a48a3105820f0c3d987a911360c8453a42a1829216441ae40158b220052149c0bb289100563f780190292017c626801500320b0c27641db8016006440d418d80ca330a02fc591029200640ab82930b1e017c0c688508293164415040a78b2205242c880a680131b44004418da6360632053c1db014e0064150813d0faa0cb42c7801706b602a4901894d0eba1f8c1e4432d83b60a8409e817503b6029c00c82a1027a0cb41df8293105a1ecc3d483210793226c607432d8542) (ReplayFast.packedGroup 6 0x27ec0498ae2801b4204006800f063117ee2e1825c88870d145a7441d869a0d2c22f42ed88861074237810509850a9630089b08427183c1ce85971ae60a4c00b805d1cd5032617382c301920e74109885b0f561d9c0d6813504ed084e15a80a883f70b9c07a407d93da29ac9868bfd17464d1c3ae8b250f5a0ad403e859703f6097400b82ed16c905ce31992990ab2005c1098ba50a62165c1bd8ba306860e6451b82b5077605cc3d7417197460d0c1cc8b570a62156400b8139054a00fc2cb87af0eaa05c407b85fb0c6e527c511463790fa3a82152c63716ae156400b8ba325fe3fdc15286e710462e0c8158f0a8c6f2d5c2ac862c8c672d5c2ac801717460e641098c0d0b2e3c0453444e19dfa29a20f9d4b504ba27b41cd8ba306860ad40f984d109c10adea5a8ba307422ff415b8c0c81834a44060462d8d1229aa15bc2b71df9172e20285cb0805189602c940f22aa426c92f4623a43200a230dd22506590fbe2a683ef1a79184616185e983960a8225cc9f913c2282425c89d48bcf156c0c443db89d6078c1ed43f784be014c8b4437f86fe117c1bc83ec86ff0dd41bf83f68b9311c404c847a80bf017c26f454d8192052226bc0af07de3542246c597091912f6196829a84fb0b1c13e4413815e353c1f7c48107de104a158c26f056207c49ef420384060dca22ac415014e26ca033c06708f5110e2a682c286fb022427a4377995212f46fa432b85ce0cac22f436185a2419217dcdd11829009e2f38443004e17a468842bba0fa41fa127c13702722942126c5c911062eba11fc12b09ea47aa04cc24d047e03d415d845f07da4b2498c82bd06ee1d841b0839d073e0e6c3c38099092a11540a0824f260e135a15dc0f5002a0aec129424d812e08fc17380f50c1e0df4308822704fa0fdc17d819d0ec21e1c12642fb85f620f41264611868e183e17382c287df025c04983ee8c0308fc240809313d515462a888748b231db438b45518bb600ec80043c9970603f42c843b58b0a3c249cc4275859a09d21d4c3b507920ea41e143b5873e0e6c1da44e989d215422fbcbdd012a278a2f8c4eb09be046425f41ff8be23cf40ff8f068be308641068ee28bd3110c2168d248887179c01384430856344a013c447088a009a2f3c86326c611242198fc88b3f167c61245e5808246ea22dc45b217117762bc85a48baf4484443840686770cec4aa89468b9f0d9c804459b8b3623a43958cde881346d419285e708111726441813514f1171e1a68345173117160b58e368b8721c42e1815902ce38da2e1ccb302ba32522dac5270af247ea2d8d0872346003c001818f03120d4c097459f984e19bc597459b91d2166c21d84231a25166e684842f1f61164e2bd85a8837306e4390459197060404507458f8dc640020dbcb2b056a2f5a04fd0c520fe105c04f8003036d046e2c7811b19d9163e472843f08663d8a2bed48f0afa3dbc2248f708afb10cc21a8f7a89c33b2c60343df8d1a1afc74543dda6c21382152d291076e0f7c8a08024821f15cc39040679366019c150810f054a47ac4d982a100ce043c2cd42a58a6215942c8410f93660a9408785310aca1b24514410fa1e20a9451189b301fa0bbc0ab85ab099602bc0878d451aae04ac29e91e914550a968f789b305de055c0958aed01fa43c41528157157a150c6fe8559029e0f745604067854247bc033857d1366164c00b88670b1e43c42cd458f8b1e2bec2a18adc8b1f0bbc0ab812b0a6226cc07e930d015e167c2a1858f1599019e2be8531136603f41778157023a47bc099812b0b4e160c057859b21e201e40a983390b3e019c374459f95a602546a2459b95f62b14152c6d70549164e29b853d15f643c456b45918d922bea2c7cfa915f915f64d980fd069601943a993108ad716043e5455f8e8615768be81c2855b191c5704045808a0ab228bc0a905a600a20fac1eb03ea43f225ed10d275112be2f4809313750f5e2d792e6855304dc09c8a5682eb0df411682a90396488c12440a78aba12f498d817504ba0f5c65d838d0abe00a492983e1095e145c04b864f014e20540a040a78202029a2b3c02d00560f322aec26f097a4c7c1d781b307ae4c6c1c68dd10fea504404381a121ba1eec1e744bd823a0ebc2ae8017004212f22afccbb0fb200a22aed48505a632ec0144409807610222abc4c505e612522aac46d25c911a62348031080d154e0b485388aa310f482587b6837f3b142888eb4801300240df454d801228322a5c0090fc90976004825c8a8f00245b544d78012135a2a2c009208d15060048e2a86cb00241b2433180120cc229fc00926b914ee00493be8a7300242a64533801222b2297c009123d148600489328a2f00245544509801228f2281c00911f513ce0048c2289e300242a544ed80122c4a275c00913b1137e0048b5489bb00245ce44d580122f32269c009185513160048a8a898700244c544bf80122f02259c00917e112be0048b408947002462944998012295224ac009148d12360048a62890b00244b4447d80122f8223dc009156d11c60048b7688df00244a7446780122e2222fc00916bd11560048b96889700244ae441d8012243220dc009158510560048a2c88270024573441180122b3a1fec00915f10fde00489e687e7002450c43ef801227fa1f6c00913990fa600484c487c3)) (q (ReplayFast.packedGroup 6 0xa948f7812a818f1c841aa8351056d01162b7862f00820714146829b2492118438191eb24261c2c8aa85e3039a2054601931b16ce40cc06380450a910736381870b0bc60afc93b9425075a073406288a4857f1c2c8aa85e316ce07aa14dc703054a15bc14d8815029e16742c0912108c2122a146c56f051a0d541a88711056f0a6c152c0a71f3e053a14dc12b0ebe1604330428d8bc618bc2b7871b23720a6c819828d263e01ec8d781ea851b071414d83ad24aa40cc05785e301d60a941468db511490a9614d83ad24aa053c2ce912108ae153a14dc62727ce15bc38d91b90bc607aa146c3ad24fa47bc254428784ba1f3c26589871f3e474c12e87cf09423fdc4978649014e24744ac8017029e04ec72d41f3895e120455140dba1aa175a06cc0d903e6036a0ecc1d90c0109a6163826884f30af41638ac884d30b2c1598b2084b306242fd42478d9a091c0ae81671935095612a81371c81091e7128df102c23232093c12708f2009211dc0250c7a3aba114d05d103e0a6a112c4c904d1081e07e80ff156907ce06e80d71add01ae0358024804f11dc0138024836f214c01241a788e6166c0124199847600920bac3e5004905ce01280790449048e11188450f061dd2079cdaf0b82357a021c3ed039645f4137937307b63bb2019c51704de01e431182d905ce45f40d58e8d006633343578d3d048e41ea019c03320a6133a019c0790a2e09bc31182d90042005c2b3807500a201341c682e7074e1ac425a82a700c20234197849f01c206943a5874d030606043c587990a5a1b9c05280430065029620d830108f5010e3c1822d070a09e40fe82488067145c027804b000601e431181d7016e0962012c02517a203cc0d38043006605cc0528351102a14340218a4d0c6d029609180a516d220540ba40a5814a069c021803302e747bc31c8172814b16fc40a80a482eb010c5b48351174a18da091c1a7008600cc4f6817504ba160c8f785a7024625c20bac1a723de00cc4f680fd05de010c0b9c12b1c09046623f871e81e7010c4b740a594d61664607407da8d251ca021c07d0ae649249098355014a1c6c39086b10085029603e83a3014a484403e40a5814a01f4924921306aa00cc90c84cb0d6246f415280af1a96356410b8d50814b484c03e857324920d541c4927706da0eb405292190d62184c9e7871f0c2a03ca052c07d0ae60d541fa8ba324ee0eb494786dd014a303c00b86ed1db64cdc4e340a5a4ee0eb403e857324920d548fd8579014a04642da852b0e3e051484441198e0603ce0e188f7063600bc811407d806627b403e92af0ec21e1c04985470706484c079851680fb188c1b4403380fa00a408c80330b16459407b9051011a01f47fb83690a8e200c1c78ba3067a0b8c0ba407d823200cc2c5851b23ee3fdc5d191fb002e303c01086ed1db61a9c03e85ab0e1a1c2403c888b21f9031e1eb84650e0101f608c851b0066162c8fd80a7181e2e8c00b86ed1db61a9c1c68ff723a647dc26584a1207e01f435f83ad07a24954021920906a2499408c802100f20e3414382f880fb165c7688a730c92288a019c11900fa031c0d391d323ee00cc16a832f00ea029c53594010b0a47ec5d1801702aa008409d92a704b9031e0538a6b02e60e3403e9253014e0314063417380fa0e349298b2482e336641da8e2c80fb303403e81a6823300945e8407d8d26161426885a8804b0094607811900fa1a4c0d3828d034e2e8c08c839b00fa0b340b8837b07821ebc3aa869303e614c42ac80170fd625ba0b8c07d0d26069c31981a71fce081a08cc199164901f608c8ba302e605c40db807d04ba0d0c4f6837903322c341dc8b1707761eb43ae863a80fb069c0cc857300fa0edc47781b522821fcc2d586291ba22ecc03a8ca6836f05cc0b889ed06f206640d38b0d17460ee40db8b2b184a3fe43ae87ad07760d0c15b417382e227b41bc81a7174605cca5a85650ab215cc6088017045225d20b9c823034d05c608c81a71fce05cc0b8882312e905ce08c81a71fce05ca15bc975051b15cc15b417382e60972103c17112dd06660cc8119253a18b20ccc119076602c41a087310046405c0cc8ecf238a081c73d4119804a303a01fc28d258e197a012c03f15aa00940d39393181a208c5fe403f823227b47fb81a7077204644f680c104ba01e401f834d00ca0abe1ab8caa807f069c1dc811913da030412e8393007e1ec43a785990b2a005c15f82c7264e4f6c79182ae857f069c1dc80c104ba22c48368b17011a22040d880b327d50abe36881a7002e3c0c03c8a6d00ca156469584e71a1900fe0d383b9023227b4060825d007e2e8a08ccba306f62e543d6875d0c76069c2ca80170ab200949868c0c804b0dec32281a709c2160c34983b9023227b41288ff705b61f4401281a305be2b5415f8b6482330b241cf83c10f5a19143bf875d262203dc0d3831f180e4c4c08c896f055e2d92322c59914d5138632284e10b3229a2270c64505920e7c44e84e08c8b0b2434981a70772193c32289ec8c9f094412e807900ca32a41efc2dd11620b7a16dcff7059a1a4c39483b905b60f7a322c6450c75192e2ac885c8c8b1d743d68b8a8c773fe45fe463981ee47dc44946379746053ca26422982720d0c11441738b0a05cc2d34601890227222dcc4170b7616e400643198902) (ReplayFast.packedGroup 6 0x1a40628c7080bf0b54087838d0c1e0bbc06f858b0352053411e808301da01a402f833f195503b603480f7071a0bbc2c581a902d9020e08780a70c1e0bbc169814d017e16dc11e82d5071a037c2c581a90a2e05f40b983c720a61f843b290dd0292132405b8c6f1b1a03b484181610ca6020c6d181d51fd105f61a5860e82e705cc05b8d9a829b043c06f8321029905ce170818c80bf0bbc02f834b02e50536034807901ee0b54087838d0c1e0bbc06f858b0352029c28b82d302da0d2c0a6416d814e0bbc28b833902920e9c05b816d026a017c652414d9986152c05b80c518ed043e087860f05de072c16a85210d26019a087c60f05de037c16a810f100e39b209ec093108a5074957410f8c1e0bbc06f82d5099201e40348ca503be475c1768c9281bf0534173869305a60b5406f80af027a1204087814d0a2e05f43078481039607ca0bec06708f609741aa8a8d05d6106a0a6c10f05aa04f406f80af029a05f40cd90f100d6492412e419b890231a487883e482fb043c266813d05aa037c0578481088e097498f82d31ba251f48f683af24ee04bc266857306aa408a0a6d31f05a6053426682fa829b047498f82d30b5605f444b410f835a0b5409e80df090202bc0cd8c6105aa05340d691c920f217b41068181021d08368788078829b053416a813d01be12040578d6283e7352c8e891d522fa35346ac820d18c106b616a80df05a6031405783ee829b053406f81f2829b05340cd82d5027a037c24080af05a606b412e844718c213348868d6b0b5634f42b180b714fe4f8c43089a0835b0b54057844883370194034827304b9053616a82e705c2037c28b80b7027a120405782d305ed037e09e814d0a2e0b9c06f825d057e042c00b82d505a60d543fe819b08f64da420d419b8a2e02dc153819a81bf05341738517027a0b4c1538157046a02dc0d68065014e037c072808d096a0f345fc823d017e034a0d6c517016e0e9c16a874b0e9a1d9c3c181ad026a20d420d4235857e053605382d523a63f9ca00832f21fe09740328f9f002e05341278c948337025c9f288350da21e24a52874507ca038603480e0827b04f412e846505aa0b4c15384f315c2019411a80af13f20e0c049819b14ee4c7c44b8c60846b029c8e980c514ee02dc11a413d89e6119423082d508d247b41d7927713f22b845d68c1f16e20e0c1d0813c88d30b4c0628a7705aa119423080af016e27e457080931a7911862c2810b08c111961698b2e88c3485c00b423582ae019487f8c6e833702dc0cd41f388c2097416a82d303e602bc28b8447099a091412e806518c2225c886931f1a7a08d43928d47026e28e2230c2d505a607cc0578517089309cc1aa92490ae61ac46ab871f1ab20da41818d5323c23182223c15700f201ac630443f80d6325221dc2d301890e8e0e6806b19fd0d3e1c4834f1a6907ae0f591e721f906060c0801d087600c421f83a3080510fe8f7801c887706140c0843f08751116502921688831ef42804181830a007421f818102ae16ac7678ecd1c0a118c29c8eae887f00740bd81850e16169c502845d0f86005a21ed0b9086f10dc75a8ec5062a3aa221dcecd1d5e0fb476744398062172a21bc43706d20fb475144379d660c6c7534435a42e15e450291e10a5110ce6d18d9f062a3672218c9f91e022822217c5ab21da1164618442d8a5215e42d3442b8af6169a214cf691ee20c547bd44279ece0da47b1442585662c721dcc36f06ce186a0dfc1bf1c7100761aa80150772007413b435f89be13ac2c385f1097e0d7c9de43b985ce0a6a00ec3b905ce0dfc12982c3067201841718b9f0f621de43d688210eba1eac1cc82c70e7222ac98892f3107e1e8431a810301f6023c00e8222884310843104423884213c2207c421081d0fa621083e8804b10fc012441f8c3e00921fac44100490fb621e802480d301a401243e5896e00921eec4c100490f4e21d802487a310e401243b5888a00921c7c53d00490e1629a802486eb10d40124373886600921b4c43100490cae2178024864b10b401243238856009218ec42900490c6e2138024862b1094012430588460092181c44900490b6e223802485930dd41914229a0fa08a215fc0a7029108167fc832a8243048410242b987260ae2151d1b707b90a6e1dc80f4821709bc085401b8a46006a146c5e108d104561b68114824b12ac092424b870a092a0f4d0b92936049a0cfc5e1101d046e012811b213215f202ec05d253a3b9c2ac819f0df247a48fd85ab0b6a281402d914521121c5c87886e4819310dc012405d8192017401440c990ce00a414d86f91db60a340cf848925320a8c062854d06ce0afc06485b720e241cc0f48d8c81930adc0d28d890b16097406484950202131215fc4990426112a15bc12b05da362214dc6f90ac200a494c8303018a153444783050e2e36946cb820d27420f4c63741ef88de07bc290419f85ce1be42ac8867053623b402082b70b4617740cf867a856f1be42ac829b11da1b1c020895f09a10a6e2df8559253a1b1c16e82a306ce0db494e829b064a0c74388888f21790a6e151836706da15643638ee70df20a6c27c85e50e3d0a6e18a87170082181484b428d8b7e00520e6c5430049031e119838b075a0dca022c0450bc615bc06381cd08ea009c26384fe839b107c38f835506a2)))) (q (q (q (ReplayFast.packedGroup 6 0x48e7498e95065632aa085c0cb01ae042c163816102460b2c15982bd12d624f449481c11d12182400b416181960974091c2c7068a2e6a087c1cd0375042e16380ed8676255422140df819601e206bc151066103460a8927b019643c408240cd899a0412065c0cd0196037c00e9029216d033606f9315019703b400e80cb02a249ec06f810f030e0a9c08584cb02461a9435580d101ae03340b0818d018a513c0be8d071a4e121c13c832d06190586153905723320a7c6408c7918e609c40b040d781a20a9c0c2905723320a7c0b98c5e81a3035c068819b004a06b48cc8d3e8337035c63e8d77233206a2091c10f0246035c0ea819d0335075601283031af1048e087812303a3060c69841bb82ea341a0d6c0d7004a0dcc6ba41a9863a35ea0cec0d707ea35da0cdcd7f01ae34920c1c3ed195903b693d810524f603b40a8801d20520604065927b01be043c153819b0d421aac0c181bb26e620720c1c6ab20523be42ff824302e6060a0cdc01d2052032c15382671df217fc0cd81730865043e0ce80ed035206b426582a704ce043c7f841bb8f3a0d9c1b041ad854e041c268849b04cd06a6153918121164cd497684cb232a09a20cec2a725a603b4133908b1c36132c134418d831a034415381bb031a0dcc06b8d408337090c11984bc831b0a9c0dd8185019a31ec18a8c78830f47b40a8418598ca319c18a8c6a81bf054493d8251003a037c1f1815124f606142658104830b054406585aa81bf054493d82510196037c015807520424c340824183830637646ef831b1bcd060e0c18dd507da37820c1c31506d2376a0b6c3691a31058609e8175058e2c6206fc16d02a249ec12880cb003a0a9c06f9021020a132c46740df82e6034415382e9058e05fc0b080de82ff0a9c4674161899602bc0b08cb302fb32bc18a8cac82e70b1c2de416d82a249ec12880cb18de03740b68173099640840be817f004a0dcc1818dd5210e376a0bfcdd907ea0c746f390871bbd05f68d387f10b5e41fc0be8de706ea377a0bec373060637820b9cde3004a0dcc1818dd71bba379401b84510382526a0b6c0dd054e041c134816d1bc600941b983031bae37741f58de482db05840b98dd907ea0c746f3816d1bbd05ce0128373060637546ed816da0ae380c14f835d20790586119849d03f240841b3941282a349ec0a6c2c70029032e065835501960a9c03d40218042005a092cebf07ea3a92087cdb51b9d032e2b9801d05220b1c246401d81960494087801d029a4c7c13982fa829b0b1c00e814b85662c6a09ec2c70849032e09e8125021e3f9c00e82a70ae64c34878894923da15e40658f1d002e0e1409181d10fed04f600e810f024a15cc8f6818f21e204f4153807b002e497c16382a7084a0e140a5413d8ab64112092c01d24f609a2091ccb301ae355a087c2a7242614fc00ec01d02170a9c9098104820f0b1c16582bd15a1041616380de81e710dc01d83f8803b125c00e82a701e603b616380ec81e715cc2d5930d21e20ecc95b8233045247b415187d3086d00261b283f3077a002480f401d87660a9c5a880f324264c1c00b827d046608a4082862b017a0074385810a803b00741539213020e329c8aa810b9db60b1c1e186ed09b9041e00e87c3037e41d410f4105854e2d44909827d05ce005c0798b51076608cc1149307242615147498e970a22143c7178edb22aa0c3433f826d0c5e1a941918e9481e72d4417383b3054e005c01092130aea15b40d780690a8a03cc0bf870d030a3b6c64a8515195d03ce65581831bee04c4161810504a503b615e8aca81bf0b2c5f640cb858e0d545f34059858e0b2c5f9401f81d621b402c925f24ce503c00f82390a4902fe88a840e80a703140618053023902d60018406814b3a7465c815f1c75020e38785de80bf0e3c107404381be208c019c0df05aa0a9c28b860f05de017c041803306c608b402181ab2636115405f841b014a0cf40f1879b0f3e1e4c3bc883704460ff4030815100d1010e28b8033045a020c30782ef01be0b5416980cb082a02dc21d8d948067020c02f860f05de037c16a82d3016a00cc02180cb900e45f40eb84c91ba201a42a68c8280870b5428b860f00be020c1c082ef05a60d5407680cb03d604f402140eda6e607c402c818704c6063a065c833083500ce28b810b002e0bbc2c59165020e1d940a2838d03520d540a482830ac2084405b8e8d006601446d98e65064636c205ac05f2636183c1c0851705aa02d420d80bf07420b8c92c8300816b029c041860f0702145c16982a7016a0f6c27583a105c60cf48fa94870ee61e043c68223108a032c0fb40b581be0b4c1d793f9014e020c30783810a2e0a9c04982490f021e248fa87630ef612fc2c380b50a760fdc5d986a31ea2504410d40b585aa037c30782ef0702145c1538083012609243c091f50f121d8c3bd84bf03be067429987850eee1e2c02f82f10f42079c17282f5049618fc3268643024a16b4034812303ca1d0405a835501e6330a05fc6e704ae4bfc1d2408385aa17a4307405f81be043c2c5916505aa043c1c6860f05de037c2c581a9014e145c16980f700be148429780b7010603b43178321047a02fc44440ed8396145c116838106720bfc22540838a2e043c053805f0a5e02dc30782d50a42072c1c682ef01be162c0d482d300f2) (ReplayFast.packedGroup 6 0x2c20e805f0f5a208405d80bd07b20064161839f201e0d6c85584d2839b029c12e841d00160d5c73e41cb8b0a0a5a0a3c5850146124c07581471c66211a0e4cce919d60c6c67741c59eb2339c1ba8f5e8377473c1b385851f2620bc66c837d200d06be0d7807c8243425427b81208373123c01d84fd2659012e025804d0bc61fb4417404b836206cc0258367213906b605381fb078906a62c280a706ae0c4c43687150b4d038e071825283070dcc1b4831519523a1c8b38e7e80471814318903d0046060a0cec56f0e41066e1ee83e5184902fe05f8fba831b1a5c76b41879ed63dcc18a8f7c82fb05f46598eaf063a3aca0bec17d004a0dcc7514081811202042584185830a3ed468283731f5906160c28025063a3f1a0c2cd0f062a346a0c1c72d06ba44920bfccad07a232d20bacc8f064a322a0b9c17502e60f4c1e88cfa82eb3e1467b83f51f2d05ce67982db1f0d05b61e98ea882c339641e98e5082ab1c54393414d829a0c141958d0c829b34641e98fb28297415c4488528827b32dc755831d1d6d049665e8eaf063a3aea08cc649055904568fe8c24821f3e240d8410b824a32c2084c2071365041e0b68cb281fb32d40c18cb281ab035407e8ea9060a3ad207ec3d1064a3a8a073c5790231038e07e860e81c30b0420a82130a4103667b58f73063a33c206aceb11d4a0c6c75f40bf9a460c747e640a1878a0284411825c81430f1405f811d014102fe1e280d9017e24bc8fc80d4817f0a1c48489870c924b7414389090126261c41382c50e9e4c7c059825d017e0f7407040d9923a166404c40d5829e418c1d787f4817f071401440a9a2ae4b7495784ee814309742c191fb014102664c4809900ba028600b814f1c7e0d6448e409993120f1412e85830b520f1402e825d076e160c04c848f108d02661e283b70e6244fc1a0802300ba02c412e81c5081a025e03c81b6811b0e54101407d8852109c18d83ed1edd013e26780498992025c12e84cd05ce013c02180d50d2618bc03e80a70092023403280990c22397a04cd17d19e1012612e854d018a372c0328c7508c611ac22c8c8926e6370c6e48dc51b1e36e47cc85110bf2012405f408d814e036435080a080fb013c264809704ba133402180d5082601f4046806507160b9c0f6836f077232a4017866a80fb013c26684c901aa010c04b825d05ce183c6a7807f00fa019412e8c8701fa094a04bc04f0086484a027c0d5009e3a3a02fc2810131013e0279299099a0b9c26480d500be005402782d105021ac407a825d083a12d404b87b101330d941dd409785ce097420e874f0ef2019407383570542019404b84710396088c0f0855e809f1334027854d118d013e26684c900be035400a804f17660ea417380f504ba1074161801910b6403c3d693270262208436885690b2206e440b877e809f133417384c900be03d412e841d01aa0054054806506ae09dc1588ce7009e238a02fc4cd099213cc26684c901aa017c0838015096a094c173809906720dfc04a92fb0ec21d743a787ad01c60eec0598109073a0e5c1b28681260e0d8420a4107899a132427984cd020e0254129410780be133417384c9020e042c208809908f9042e26682e70992017c08385c9068e135a083c4cd01aa132425a810704a6042600a82e702121d3c07180b30a9a042c08787ad0eba0814279410f86120b0a085d169075104263b087b1040a11c411883e0820f133406a84b5020e1f1c129410785a208cc26684c905ce02cc61b8253020e11f423883bd068e09fa083c4cd01aa0b9c1bf92fb0eba1eb41688233016630dc00a93d30031017e26682e701aa132412e841d00be135c73e82d10d5e3a6c0838d5100fe408412d81f4820f09740328cab08c63a4424384f280bf133402f4105818a15346cc40d9814e0eb41b840d5899a037406a84cd01b102865bc838d04660284063826503ba04542d98c5681b347e406c40dd856602a206cc2bd05410356266814c819b084c28440cb8426052202cc22f089a1d6c338403f8e161f0a005c00b007e03340a6400b81a20374198800b0196366c06a8e948017037406580d10016186406e833100b1002e06880dd066209f429f82a700161fa406580d880170cc400280031b6a002c1ab946c81bb43bc01f405980b23a5206bd46902a9032e0a8805e80b3032c25a817f007e042406e937b00b1032e06e8cab007e15bc06b405981ba32aa01fc05907ca00fa02cc10701960164082825d02160b1c5ee89df070e0e8a01fc0cb01be00fc082825d00d632c2083c107007e1f3a083c0cb020d01660658059020f05cc02fc2e706ad01662c085a9007f037c065810504ba01ac0b98161007e15941ab92b100b2005c1c782a7278a202c82b91530e16017a02cc56525621b8c2c082a70b1e13649ed848b0aa2067c18791db0392041c13c86b50902139201fc2c7020a13440a580cb02e60164082825d00d6037c1539299007e005c087908b21324d8420186b50006503c14c410f97362f6c5f78175021e1bb43868d0a807f0584065803f020a097403580df0ab234aa02cc2c717cd00fe1638161019605cc082825d039a01641c7801706ae04f403580df054e0af456682a303a21aac7cf803e82e7032c082825d00d6042c06f8caa82c3133c082c10b01be032c082806905ce0aba082c8230209)) (q (ReplayFast.packedGroup 6 0x38c1738029000200cc008c06506ed003602582bf0001002682b82f880030054014801b0d260b9c023800b0a8a0dec1dd87ab0f5a1d74410860f0002084c0de83c50ada03d41298ff926224bcc957810301f6023c96e9157107e175436882f50efa024431a90a90ca206043ff8ca500c61cda000c60f001600a4349837b008e0b9c2a283bb0f5a20843ae87ab0f32020c00d80850a060efc26a800d04a6007c0048ff926224bcc95792dd22ae0f1409480110206023c2ea86d5002e18d400086ef015102163bf800b00520dec02382e70a8a0eec00d808904a60a6c006808481131eb43ae8ff90c06161c27940858052032c1e240838052011c173801b001615141bd83bb0f5a1d74041800d11de094c79c86df1ff24c442b680f70a0e0fec279408380ba076c00b404786ca0e741cd839909da4c1c24c40018eba4c4407d8011066a1f7c31a80470ca21e5c0004081992a058c45d406180c222ec0af85c480ef3dfc83f4025860600947e14069876a0c8c0648d0280bf053405f40598ab610d202ac48115c2024c4fc40358356166401a404b9cd60174344402ba52205e200fc2531e1e183a00dc2e7058600ac00d80150096007c00a813105e60034129404b89aa12fc807844a80570b9c16182e701ea094ca318130803f0b9c00f8253003600ac25184b308ce3ea4261815105264f4a015c60f04a6006c30e875d0f5a00542a08308803f005407a801f092a084c237401f8036007c53f852f201e0efa00fc01b04262624261825d0dae3fdc07093268037006c02e80170096007c010848d05ce094c01585970aad00ae2cb8498803f00ac153804b00ba005c1738055003d00ae025801b00b200ac024862f078a17d4062854d002a366415a80cc80b300ac024801b02a218bc2fa810480970ec4021899500ba1a4c62e9133071a484c05082ed0256019c15e8df4805700ac02e804b02a20f142bb806b2961012e02e804b0aee0084129801b05ce00ac02c80168097006c173802b00ba005c02580550042094c02cc59714fe1b2424a405580360b9c02e8017078a084c53f84950dae4a9408082c90fad012e02e801700361234015805d002e006c021814904ee04ec7229213029d00ae02e801700360e1411b401b9e72097c099916900960b9c07a825302a20edc98392ff0fea2094a0886e700360224046857f002a16342a2835f00560a540a0404b8086484c79c402b84de19740c9802b076e012c311804310960f5413382250cfa4bfc8d5809f0e1621f403c8198809709bc0c9802b0cba015402584ac80ab09bc3f982e70cba4cd4133941511de0fc41ff9169182a0be2025c02904de00ac05892ff0c1a0edc32e80490d4a1aa404f8267235614fc03e8069039200bc8c7811100ed00ae173854d018a254415b85451b3606040698c6f009201a200cc04300f5003600c82e70019007e22f802b0909003600c800d003e0124014401f803e01e4011c0691979003600f800d014e0d5a006c00d0b163fdc0d180a70032002c00f848300960b7c3498055083a0164317832121fa443411e915d01460144011405980f201a46554055803206b2025ce7d1cbe10740f782268047398474a8e931d32174c2fc832508421fe43d283e8803f029c07a4019801a045c3e7800d1fee008c99f80a70b1600640d287e1239e027466d8aa105ae33641b6804b213e131c265857f0b4e01540d888d3102642842d985bb279e4824318801e80ab00342c58ff7009600643f091cf013a069466c802311e6169c0538cdb15420b5c1b6805500b1008e0068ff70b1600640d287e1239e008c84f8e29025a13d42d34023801a162c2d28019034a1f848e7809d19b6008c0d880c30aca16da011c56521b900660068367228206cc00c81470f9d00661b381b3072243840068ff70b16029c8ae80eb02421f3c26384cb017a006400286670176022404081bb1542423c1eb92d1035d0066006839122ba0d9c0d980eb0242450487080c30f9e132c263858b1fee068c1b5804b22820aec0db8023053a182c968824115e604f40c680d8801b029c0068019018216140894019801a029c0fd400d8032003417340598352020c5d3400d803209841c891cf04ba029c0258059001a017c04d8085036202cc0058e7d1952057c0b84085814e36ac005804b1cfa32a40b5806b0ade1fda02fc00d00b2012c00c8261023e0e448e7858504ba029c02f81cb015a19c473e8ca9010a05ac28e400d80321f3c02c804b0722473c00681cb1f3e19c2006c26106260c1c18b811f021a4cfc1c885850ed23fec20487a30b0a43c47cf86ab0caa06dc00685bb082d01660258019017a2d5c02c87cf0e2a43c47cf8705036e1064087405980320e448e78261021a029c08f80bd00b20b5c12d804b03d500ae32084b280330974053800b003200ac035835721e202f473e816b0ade3a1205ec0a707bd00ae02580a706ae013c6554019814e002c00c825d083a0d5c73e8065195601e487f802b22f60e4c12d81c3045618bc16e405f9542436480b404f869a03b200cc019105e41b40e585851f2602cc09980f700960974053800b009e017c5ab853102de1d5c3a780e5096a1f3a02fd0f100d5013e16f9036803300a400c839303423fd42c4944b0572427402781cd01a60b440614019814e09740e682d7076606d400a9307014e) (ReplayFast.packedGroup 6 0x7c00280290249023e1f285c680e705ac64c40078332395416d8e52800b01ec00f80a300ce012c04780ef002e00140508073000e1c2476d80b5866e38fa039c25d1d5a074a003c08f010a028c025848f0afe01cc00384e324d21b1438c4073811e0214247857f0096019c051801f000a02840778017080e16cc271800f00e6074c2ca8098814302146e9801b880e100c2d9848f01d1001600f80a300ce012c00280a126590016033801f011e02d4077804b069202ec737807b2356010c051801b01d60014001885720cd03ae0478085003e028c033804b080e1a3c2018719091e1a9c7a8825f07ee236a00dc1b50362438480b836d0b9e215c4088aa105ae006c0e240b580621e3a052c289202d028642b81b103660ecc6e8408f80f6007c02591ab0086019c047828d2232055400d8122811f019c03d801f00f2064a03dc0a30096007c05a4043803e028c02580eb016a01ec014808f014a007c021810680f703ac051801f2935010e03d80430052023c08e80a500ce028c050801f002e0aa403583dd1a4503ae01480a5003e017c014808f00ce028c05080eb2232074a075c01f009646ac014808f014a019c05180a1020600ec87584070e3203c407586a681e304ac8638389275500a60338028811f019c00f807900ce047c052801f009600640a6812b01e2020404740a580ce007c00c807b014a01e40a6815b07160b640b29017235e1d0a0b2c0a3033a0292084c3c90c9204220adc0a50146019c1e783af029d05360518067102a053a052c0670146028400f804b014a0eb492a83cf00f20e240a640a5803e0064268808500ce028c050804b02b602940758ba907aa1bdc93a812b223a4494a3f838b03a6430414584b0814b028c00f811d0032019c05280a082b7047400c80670146028400f81cf014b01e434680a504aa10fa0acc33314fd040e081815b1c2a05640b2832b1c8d05ae64f83251935056e08181851c2a056c64f83251931040e0b781031c3e0cac7134161a3560be2078c25d033603c4658410382de05ac16d8e1c806700cc7ee8d2f06563f4a01bc0a302c2040c01b416182c2012c040840300ce215a01bc03702c2012c03388571d7100de0b0804b006e46dc20385b3214212920cec067029d058628f80d4820f041c0b083f505b6393a058c0b10d521cba0b6c10b05b605b20ccc32b06ea39620c9c19902c7058c0c9832b1a6106667ef8fcd06ea348a0c9c32502c5061667b8cf5064a33ea078cdfb02ca3a52077c085235200ec27d849d091e03c42bf85b3030a03bc05384e2831b06e40cf4185807603bc80393fe82f3020c040902082eb019c0c7870b026102d684084170b5e02d20b8d081082e003c962416f82ea3232019c0331a2e0b6c7e5416b86ea0c9464641639faa0b6c68c41519086091a0a6c12b03a503f6a4d817c804b03f40128fe507ea3efa09eccb51d8a0dcc75a405180a2282a083cc9b192e0f4464f4057836206cc02b8f89076644f428c40f9820e0c0c1ba8eb281e7022c0278f24811742642008ead080616bc978802680d3061403481850116341c1828d10819b0334048812909a1036e8758190819b1ac4048408b830a0cac1e98fae809b029c026809080eb020407d40518cde26f2026c0fb01021342017c2d904b6022a016c0a7005e00b4048402f814e01340288132805b03340c080a702ae01d4037802d005e036c7098e111c2e44b41f68e1881b7143406d8e9109d23a5a06dce99225a3a4a017c18100ea00bc06d9057225a070a06dc02f1cc6036c73881fd1ce5036e0c0806f014e03ca03ac07508b211b406d8eb5019a3a8c0ab850d014e0604066817701f201d475985d109d2108c3e687fb041638242fe940f0be6388c2108695043a085c7108e0d24e2381a07ccf831f1e3e442748e1281b701d4053813c819b029c066804f01f2460a066c031029a17bc06680da829b114c731814d08a60604749414d851a114c10b8eb4825b02dc597405989b204b2000c059000100ae01580008293179c0004147833a00020a0c439000104f62178000827715ac0004133885a0002098c445000104b68b58000825352d40004045808a0002090c2090001047e1528000822f192c000411383820002088c42b0001043e2da8000821b08fc00040db81b60002082c2450001040e2c9800081f7485c00040418082000207ac3cb000103b6193800081d7146c00040e59fce0002071cb5700010386765800081bb0c7c00040d99dea0002069c5db000103362ec8000819747ac00040c9a4920002061d30d000103068f68000817f47ec00040bda3de000205dc82f000102b68788000815343bc00040a78ab60002051c5590001027e2c08000813b15c4000409b89960002049c4c7000102462d58000811f16a4000408d8b4e0002044c5a3000102162d080008107161400040818b060002033c5730001018e0318eb1062a3a92031c32301923a8a030c18b03020622027d1210001012e2b28000808f011c0258d2107a234ba025c3f507a63f72023cfc11a160b6c7dc4033864a0dd4690402980f2007e2b780008037013c19d40159d2e38bc2888e92802311d40cc400d80c20202000c029000200cc90982e7001a0f1401480010066038c0088029000200541c5925301b9005600682e7078a00a43498015057a019a00ac00d078a))) (q (q (ReplayFast.packedGroup 6 0x942f6800d004a16bc2fe81c2804b00141d6800d18321b0a006c005003600fc006803902a50036002801b008a00fc01480e31086142c006401b809e001407180250035013e01884d1000d00fe0028029007d01260258c4c802b00540c7401f84ba007c123402b9d7a37ec0b48e94804f012400b401b815a006c0138023000a42642f58720804700ac011403f82520972018c005025100b60258bec8057060403c4025800a030a010c12d14ed00664219128800300140078001004a001400c80570302001400080250032055c0108f5c803300642318e82803300640028e85000201d485c804e803306040008025000a006402f8f751eee00ac1b48031080a3db42d78328803300040128005005a0504205807c8003000400c801700ea00fc741846d09a100fe0008075003d006601c8181004a001400c80390a1a11740028186807311b4003402b9eea3d947bb8f5b0aa6383a012c177002900867ab8f5f0a72382a004c015000200140c781890042009420f887f0012005c015870b07d61f0a015c2f90c2e06fa004c015000a05d40048132804302f400a8005031e0d4c0c4802102ea04cc82b82f9194e475c01c825b005604bc86188a480430054002818f06a6062400b80211efe001c049803f00aa0be48dc91b50e2e41840084055a0ea415c3e1403f800a115c01f4025802a00140c78353031200940be8175103203940658f7e809b005400280bd00ba03940c781891d9a38fc00b83530a2601247bf90611db500be25d80952456065a00ac04d005e001c049845908da060404e8017037e005402d81472372085c733404d800a00bc00b90b900933b3475d85111c7d00be053802d01f6102c6184029800a0324017802900420604000801700ce024c22c846d00920e2c1c4917d009a015405786651aae35f428885cd0a1e35248aa8ed2809300a4033846d08c601b49098181000234d416781f100d201240a34069805206041859213000234d416780c5027601a45d5815880d3055c6d28d891b3a14e46d140678252017e00084d080530d5402f8067005e00a202fc35500bd019e1aa92130322063c02280cc809b046408a402f80020134090802f014e0d54033402f814e000403481810e3e1bec2fe802f069e1572017c06900ee01bc0c0802d0816029c07d85790a5204fc336931b0002484c38f86fb0bfa044481980c5005e070a03bc001009901a61aa806880e7113c293406980ea029c0c781910002032402284d080a301445044067a426032400084d10aaa017e0c88045031d016e12c81810315015e7428df51d0e154c73f404f9d020da4743403b81f204f2013c0ad000a00ec0f48056803702b4002803b0002013c089825d0116006c02b805b00f2009a02dc03b0002421c89691a302a1015e05680050076000403c8068809700ec0034049a372070a023c03b09a1010e002808c8077000404d825d009201e40358cbc804f049c07980268007056407f8101134202dc4dc4001815a00140038003013600040609098800300ec06f8001000e000ca4d86b101363dcc0c18e848077000407e80038002010c00180298e3e1c8490280db0021000e021802500860004003801701363c9402380030196100a001c7172116000c01d9075009607fc014404b86a63c3442a838506d20dcc6478ccb05fa02f45be4047818217aa021c181000e026c3908043006248ca021c001087900de0348127031e016c40c4019832200c4811400181a202fc05e80190002051405680a7006e010c83f88090b7616bc0738353022d010e00c80370002029c05680bf0af2224405e8161002100de0538091017a039408980ad0b621ac408d40198002044c05680a7005a05ec067840b012200640a0810f001600dc3038186806f102c21b4001815a0004053818f015a0d4c07280a7017a04cc09881490df601da019c39f183e09ac5db401f833612d4054401b896a001a007c4b50121001e0488005803e001c00780050e2a445c00d4007800a1c5400f9117000e01ec0b14029838e331a003c04b003e001438a800f222e46ac38680a31cca01ec0198017006e001c28a8d0f04323f2200dc10b02da05fa003c00700e5003e0028715003e028c033804b010a006c20685b9013600a476a800f130e3b5c34a8ece801f007c002871500ce006c28f804b0146116c8408003082e16bc2038047001e02142dc81710afe124c8038843002e1c4c02b8042808f38e471883f51929010e09b8a7f07ce3b62014c04b0146007c042801b0b7205c4248857e8037006c002870d1db6028c05a80168037001438a801f0146019c0258029036e021442b801a800b007c033800500be025c02380430146007c041849308b63e24452408380be010c0408005003e028c025857f02e208ea02fc0a301d1011e00f80050146011ca4d802900bd011e002801f0106069c28f810701de007c05180050106019c04c8729034e481426d80468107001400f80a308b60352021c005003e028c033825d0142020c05d80eb010a010c22d80ef82e6057c0bf8cb081d7028400f80a3009616e2047c2a9178e04d45494083803e147c0504043803e028c050881908ba019c12e80430096020c04288431bf2023c70a40bb814602ec074c01f2936028205dc0a1000a007c051804b0176041c04285b881770284051845a8143) (ReplayFast.packedGroup 5 0x26044a584412872318c203401386f200149c6801301b22eb4014803280274c4407b8005004601e40a9400d80961ca40048005001e00341cf801b08620b349e980d90f62008c3a7801f121201ac00980b3202e1a3402889d506863a7200fc0150efd003600189e0801300244538009003e1664012937714ee01d43bf4009803e00e4004800d0086001c02e8081008e22e40208ecf0c4a39ec0ca820b22fe3a82006c00d0072007c5439377184e01d4013400d8006010c040800c8073006c025801f0092010c02e804d0102309404a8d5d02f2035a00fc04b0072261c01f80490086020400f403f807216640124039800a04a40258039000600fc4d089e1075610c201fd3770b3229da01cc0990062007c61393771415007e025805d002e053c00f40358a6e005a017cf89239a06c2014c4a70f5a165406e8016802b050c00a401f8a1a007a013c597101900960258a84804300140c8401b8096282200ac0050029004602582dc801b012c25c400380520014071800d0672008c1a880d90006004498f811d075e02f48a08111021a418c42b86d32642014c055801b018e35140ec831913de02e2008c0bd0021007e71f808f049a04e409b93771335004600280e3001a0d44014802301b20974001812b029e170c0038459004d000e014800501c600341a88011025638140018029000a038c00683510022008c06c825d015a21e400f807f020a02348fc846d0af21994240917d0212052c6c18d670402358200fc0110006006e014800d06a20014071802301b2097409580ad23f2199408488ae800700a400280e3001a0d44008812b0046036412e80ad00064c7c08e83af0fea225c043801b10f20f2432388af23b219949ad883a803700a40068003263e225c011800501c60d44008812b01b209740328c848007004402e8029000a003401180d904ba02b41a880e300363b74001802100ca0b2c01a802f1341006e062800d004602b402e868d005200140718351002204ac06c825d00363224038801f00a2167c04a8c5f1a86059c69c401f990237a40b38d8a8037003401180ad00ba1a34014800501c60d44008812b01b2097401c80510b3e0254012807f003e001400d8132807336446f4815d1b15009669d8d4302ba34e200dc00d0046001401480e306a2004409580d904ba11642e14011801a008c00280e10022085490f8707089e034a008c4d901c2027c0068351004600140718029008a141402c870700e5003605e8005001a1c8400d80d901c600a4012884309fe46e4285801120ae0882012c005007e054c0128029007209ec6444039800a43d401f4025800a0034390803f02a6)) (q (ReplayFast.packedGroup 3 0xc00880030002007400280d906f2405c50b80a501660a3c18892930ed6486c1e086d10f5a1d7498888df01ee00f422080ed185d000600e806f0002285c0084013800a008c0098099002a00bc00c80430102027c76680471d5a018a00cc015005e006c010803b02fa02040c68088802700140078157002600c4023400d8006002c006401380d6008c00280e100560064658400d801a00240028003002600b49bb812917b5006e12e8047002a03d4045803680270de49e587ad0eba0e7ca328005262203dc009806102861dfa009c82125ba18fc8ab86d10eba4c4407b92af000a004c12e82ab125e036406e8023050a) (q (ReplayFast.packedGroup 2 0x26400885370bed000600680090002002c50580078006001c0588e8e8017012c002801d059a026450d80bd00ba3b3401a8a0e8003003400480030002002c007401191b651a46ae400f800a004c06c800f00063a3c008804b0006405c0598311184a171c032827480030014004800d0026003c04c801d1d1e) (ReplayFast.packedGroup 1 0x20014071400180060024006800117de00140018043017a017412f83f7000e02047668017003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28879 : (runProg 6 (evenMask 217) (s28879,get4 s28879 0) p28879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h46 h47 h62 h64 h72 h80 h84 h91 h103 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s28879 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z993 20),Z5164,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1759,Z5756,Z1759,Z1759⟩,⟨(R u49 Z2589 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4338 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1173,(R (R Z5286 u39 39) u103 103),Z1173,Z1173⟩,⟨(R Z1920 u103 103),Z6744,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2822,(R (R Z7425 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z475,Z4907,Z475,Z475⟩,⟨Z1329,Z5495,Z1329,Z1329⟩,⟨Z2183,(R (R Z6838 u64 64) u128 128),Z2183,Z2183⟩,⟨(R Z3051 u91 91),Z7522,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z605,(R (R Z5029 u39 39) u103 103),Z605,Z605⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5627 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3527,(R (R Z7687 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),Z5211,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1818,(R (R Z5790 u39 39) u103 103),Z1818,Z1818⟩,⟨(R Z2649 u60 60),Z7260,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z290,Z4430,Z290,Z290⟩,⟨Z1198,Z5420,Z1198,Z1198⟩,⟨Z1966,Z6776,Z1966,Z1966⟩,⟨Z2869,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z503,Z4936,Z503,Z503⟩,⟨Z1356,Z5538,Z1356,Z1356⟩,⟨Z2229,Z6861,Z2229,Z2229⟩,⟨(R (R u124 Z3104 124) u128 128),Z7567,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5065 u39 39) u103 103),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R Z5662 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2472,(R (R Z7074 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3589,(R (R Z7717 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4091 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,Z5237,Z1107,Z1107⟩,⟨Z1834,(R (R Z5822 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u62 Z2736 62),(R (R Z7319 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4562,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u8 Z1215 8),(R Z5448 u91 91),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2049 8),Z6794,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u49 Z2895 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z543,Z4972,Z543,Z543⟩,⟨(R u20 Z1418 20),Z5567,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2255,Z6892,Z2255,Z2255⟩,⟨Z3327,(R (R Z7604 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5110,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5688 u91 91),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z7107,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨Z1139,Z5262,Z1139,Z1139⟩,⟨Z1856,(R (R Z6716 u16 16) u80 80),Z1856,Z1856⟩,⟨(R Z2781 u126 126),(R (R Z7400 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z376 8),(R (R Z4634 u39 39) u103 103),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1254,(R (R Z5473 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6813,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z7491,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z574,(R Z5001 u91 91),Z574,Z574⟩,⟨(R u29 Z1474 29),Z5604,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2278 124),Z6954,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3455,(R (R Z7642 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨Z936,(R (R Z5140 u39 39) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5720,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3756,(R (R Z7814 u64 64) u128 128),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z997 20),(R (R Z5168 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1763,(R (R Z5762 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7218,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,Z5292,Z1180,Z1180⟩,⟨(R (R Z1945 u37 37) u46 46),Z6753,(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨Z2835,(R (R Z7429 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z488,(R (R Z4913 u39 39) u103 103),Z488,Z488⟩,⟨Z1337,Z5516,Z1337,Z1337⟩,⟨Z2187,Z6842,Z2187,Z2187⟩,⟨(R u124 Z3086 124),Z7536,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5035 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z5633,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3533,Z7692,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1015 20),Z5215,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨(R u124 Z2665 124),Z7284,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4483 u39 39) u91 91) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1202 20),Z5426,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1971,(R (R Z6781 u16 16) u80 80),Z1971,Z1971⟩,⟨Z2876,(R (R Z7447 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z507,Z4955,Z507,Z507⟩,⟨Z1362,Z5546,Z1362,Z1362⟩,⟨(R Z2237 u111 111),Z6867,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3211,(R (R Z7577 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z722 u77 77),Z5069,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1568 29),(R Z5668 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z7078 u16 16) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨Z3613,(R (R Z7729 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1116,Z5246,Z1116,Z1116⟩,⟨Z1838,(R (R Z5828 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u62 Z2749 62),Z7345,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4591 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1219 20),Z5455,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2068,Z6799,Z2068,Z2068⟩,⟨(R u113 Z2933 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z556,Z4981,Z556,Z556⟩,⟨Z1425,Z5577,Z1425,Z1425⟩,⟨(R Z2266 u60 60),Z6927,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3388,(R (R Z7617 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z883,Z5118,Z883,Z883⟩,⟨Z1643,(R Z5697 u91 91),Z1643,Z1643⟩,⟨(R u113 Z2521 113),Z7111,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3656,Z7770,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4231,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1145,Z5268,Z1145,Z1145⟩,⟨Z1860,Z6723,Z1860,Z1860⟩,⟨Z2787,(R (R Z7405 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4647 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5477,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6819,Z2151,Z2151⟩,⟨Z3012,Z7496,Z3012,Z3012⟩⟩,⟨⟨Z581,Z5007,Z581,Z581⟩,⟨(R u93 Z1485 93),Z5611,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2282 124),Z6971,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3463,Z7646,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z944 20),Z5147,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1735,(R (R Z5726 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z7154,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1001 20),Z5178,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1799,Z5770,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z7238,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z258 8),Z4378,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1186,Z5298,Z1186,Z1186⟩,⟨Z1953,Z6761,Z1953,Z1953⟩,⟨(R Z2839 u103 103),(R (R Z7434 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,Z4920,Z495,Z495⟩,⟨Z1346,(R Z5526 u91 91),Z1346,Z1346⟩,⟨Z2198,Z6849,Z2198,Z2198⟩,⟨(R u124 Z3093 124),(R (R Z7551 u64 64) u128 128),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z617 u80 80),Z5042,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z5639,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u47 (R u45 Z2385 45) 47),Z7064,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5221,Z1065,Z1065⟩,⟨Z1826,Z5802,Z1826,Z1826⟩,⟨(R Z2677 u84 84),(R (R Z7297 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4496 u91 91),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1206 20),Z5434,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,(R (R Z6785 u16 16) u80 80),Z1975,Z1975⟩,⟨Z2885,(R (R Z7453 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z511,Z4959,Z511,Z511⟩,⟨Z1374,Z5553,Z1374,Z1374⟩,⟨Z2242,(R (R Z6873 u64 64) u128 128),Z2242,Z2242⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7582,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z5092,(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1583 93),(R Z5675 u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z7086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,Z7735,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1121,(R (R (R Z5250 u39 39) u91 91) u103 103),Z1121,Z1121⟩,⟨Z1847,Z5843,Z1847,Z1847⟩,⟨Z2757,Z7356,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z359 8),Z4618,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1231,Z5460,Z1231,Z1231⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6805 u64 64) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2946,(R (R Z7479 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u91 91),Z4987,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u124 Z1452 124),(R Z5588 u91 91),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2270,(R (R Z6935 u16 16) u80 80),Z2270,Z2270⟩,⟨Z3397,Z7624,Z3397,Z3397⟩⟩,⟨⟨Z926,(R Z5127 u91 91),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5709 u39 39) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2525 49),Z7122,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3691,(R (R Z7781 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4235,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1155,Z5272,Z1155,Z1155⟩,⟨Z1866,Z6734,Z1866,Z1866⟩,⟨Z2802,(R (R Z7412 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1309,(R (R Z5483 u39 39) u103 103),Z1309,Z1309⟩,⟨(R (R Z2159 u41 41) u46 46),(R (R Z6828 u64 64) u128 128),(R (R Z2159 u41 41) u46 46),(R (R Z2159 u41 41) u46 46)⟩,⟨(R Z3020 u60 60),Z7506,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z588 u16 16),Z5014,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2286,Z6989,Z2286,Z2286⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5151,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1750,Z5733,Z1750,Z1750⟩,⟨Z2574,Z7180,Z2574,Z2574⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1005 20),Z5186,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1813 u103 103),Z5779,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z7242,Z2626,Z2626⟩⟩,⟨⟨Z267,Z4402,Z267,Z267⟩,⟨Z1194,Z5306,Z1194,Z1194⟩,⟨Z1961,Z6770,Z1961,Z1961⟩,⟨(R Z2864 u64 64),(R (R Z7438 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,Z4926,Z499,Z499⟩,⟨Z1352,Z5533,Z1352,Z1352⟩,⟨Z2217,(R (R Z6855 u64 64) u128 128),Z2217,Z2217⟩,⟨(R (R u124 Z3100 124) u128 128),Z7558,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5058,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1554 29),(R Z5654 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u47 (R u45 Z2398 45) 47),(R (R Z7070 u16 16) u80 80),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,⟨Z3572,Z7709,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4074 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5810,Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4538,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u8 Z1211 8),Z5439,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2045 8),(R (R Z6789 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2890 u128 128),(R (R Z7459 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z522,Z4966,Z522,Z522⟩,⟨Z1413,(R (R Z5560 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2247,Z6884,Z2247,Z2247⟩,⟨Z3318,Z7594,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5102,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R (R Z5681 u39 39) u91 91) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z7095,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,Z7746,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4206 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,(R Z5257 u91 91),Z1132,Z1132⟩,⟨Z1851,Z5856,Z1851,Z1851⟩,⟨Z2772,Z7371,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4628 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5467,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),Z6809,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z567,(R (R (R Z4994 u39 39) u91 91) u103 103),Z567,Z567⟩,⟨(R u29 Z1468 29),(R Z5597 u91 91),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2274 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3437,Z7634,Z3437,Z3437⟩⟩,⟨⟨(R Z931 u84 84),(R Z5133 u91 91),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5716,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),Z7130,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3718,Z7798,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4314,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1169,Z5279,Z1169,Z1169⟩,⟨Z1870,Z6738,Z1870,Z1870⟩,⟨Z2815,(R (R Z7417 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z460,Z4696,Z460,Z460⟩,⟨Z1322,Z5489,Z1322,Z1322⟩,⟨Z2175,Z6832,Z2175,Z2175⟩,⟨(R u124 Z3031 124),Z7516,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z594,(R (R Z5021 u39 39) u103 103),Z594,Z594⟩,⟨(R u29 Z1503 29),Z5621,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z6995,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3512,(R (R Z7666 u64 64) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z5157 u39 39) u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1754,Z5743,Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z994 20),(R (R Z5165 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1760,Z5757,Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4339 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1175,(R (R Z5287 u39 39) u103 103),Z1175,Z1175⟩,⟨Z1924,(R (R Z6747 u64 64) u128 128),Z1924,Z1924⟩,⟨Z2828,(R (R Z7426 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z476,(R Z4909 u91 91),Z476,Z476⟩,⟨Z1330,Z5499,Z1330,Z1330⟩,⟨Z2184,Z6839,Z2184,Z2184⟩,⟨(R u124 Z3080 124),Z7528,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z606,(R (R Z5030 u39 39) u103 103),Z606,Z606⟩,⟨(R u29 Z1508 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z7022,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,Z7688,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1010 20),Z5212,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1819,(R (R Z5791 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u124 Z2659 124),Z7261,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z291,(R (R Z4439 u39 39) u103 103),Z291,Z291⟩,⟨Z1199,Z5422,Z1199,Z1199⟩,⟨Z1967,(R (R Z6778 u64 64) u128 128),Z1967,Z1967⟩,⟨Z2870,(R (R Z7444 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z504,Z4952,Z504,Z504⟩,⟨Z1357,Z5541,Z1357,Z1357⟩,⟨Z2231,(R (R Z6862 u64 64) u128 128),Z2231,Z2231⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7571,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5066,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5664 u39 39) u91 91) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7075 u16 16) u80 80),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3591,Z7718,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4102,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,(R (R Z5239 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1835,(R (R Z5823 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u62 Z2743 62),Z7321,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4571,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1216,(R Z5449 u91 91),Z1216,Z1216⟩,⟨(R u8 Z2050 8),Z6795,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2921 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z545,Z4974,Z545,Z545⟩,⟨Z1419,Z5572,Z1419,Z1419⟩,⟨Z2257,Z6894,Z2257,Z2257⟩,⟨Z3335,(R (R Z7611 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5114,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5689 u91 91),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7108,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3642,(R (R Z7758 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R (R Z4222 u39 39) u103 103),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨Z1142,Z5263,Z1142,Z1142⟩,⟨Z1857,Z6720,Z1857,Z1857⟩,⟨(R Z2782 u126 126),(R (R Z7402 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4635 u39 39) u103 103),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u29 Z1255 29),Z5474,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z6815,Z2133,Z2133⟩,⟨(R u124 Z2988 124),Z7492,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z575,Z5002,Z575,Z575⟩,⟨(R u29 Z1477 29),Z5607,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2279,(R (R Z6958 u64 64) u128 128),Z2279,Z2279⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z941 20),Z5141,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z5721,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z7145,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,(R (R Z7816 u64 64) u128 128),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z998 20),(R (R Z5171 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1765,(R (R Z5763 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7227,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4352,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1181,Z5293,Z1181,Z1181⟩,⟨(R (R Z1946 u37 37) u46 46),Z6755,(R (R Z1946 u37 37) u46 46),(R (R Z1946 u37 37) u46 46)⟩,⟨(R Z2836 u103 103),(R (R Z7430 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z489,Z4914,Z489,Z489⟩,⟨Z1341,Z5520,Z1341,Z1341⟩,⟨Z2188,Z6846,Z2188,Z2188⟩,⟨(R u124 Z3087 124),(R (R Z7538 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z614 u80 80),Z5037,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),Z5634,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z7049,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,Z7694,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5216,Z1042,Z1042⟩,⟨Z1823,Z5797,Z1823,Z1823⟩,⟨Z2666,(R (R Z7293 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨(R Z295 u72 72),(R Z4490 u91 91),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,Z5427,Z1203,Z1203⟩,⟨Z1972,(R (R Z6782 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2878,(R (R Z7448 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z508,Z4956,Z508,Z508⟩,⟨Z1368,Z5547,Z1368,Z1368⟩,⟨(R Z2238 u111 111),(R (R Z6868 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7578,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨(R u29 Z1569 29),(R Z5671 u91 91),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z7080 u16 16) u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨Z3614,(R (R Z7731 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4142 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1117,(R Z5247 u91 91),Z1117,Z1117⟩,⟨Z1840,(R (R Z5831 u39 39) u103 103),Z1840,Z1840⟩,⟨Z2750,Z7349,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4592 u39 39) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u20 (R u8 Z1220 8) 20),(R (R Z5456 u39 39) u103 103),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨Z2070,Z6800,Z2070,Z2070⟩,⟨(R u113 Z2934 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4983 u39 39) u103 103),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u20 Z1427 20),Z5580,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2267 u60 60),(R (R Z6932 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3392,Z7618,Z3392,Z3392⟩⟩,⟨⟨(R u20 Z894 20),Z5121,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1653 u80 80),(R Z5698 u91 91),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z7112,Z2522,Z2522⟩,⟨Z3672,Z7774,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4232,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1146,(R (R Z5269 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1862,Z6724,Z1862,Z1862⟩,⟨Z2792,(R (R Z7406 u16 16) u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4648 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z5480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6820,Z2152,Z2152⟩,⟨Z3017,Z7498,Z3017,Z3017⟩⟩,⟨⟨Z585,Z5008,Z585,Z585⟩,⟨(R u93 Z1486 93),Z5612,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,Z6975,Z2283,Z2283⟩,⟨Z3464,(R (R Z7651 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u20 Z945 20),Z5148,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1736,(R (R Z5727 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z7157 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1002 20),Z5179,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1800,Z5773,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7239,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4390 u39 39) u103 103),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1187,Z5299,Z1187,Z1187⟩,⟨Z1954,(R (R Z6763 u64 64) u128 128),Z1954,Z1954⟩,⟨Z2840,(R (R Z7435 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z496,Z4922,Z496,Z496⟩,⟨Z1347,(R Z5527 u91 91),Z1347,Z1347⟩,⟨Z2199,Z6850,Z2199,Z2199⟩,⟨(R u124 Z3094 124),Z7552,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z671,Z5043,Z671,Z671⟩,⟨(R u93 Z1534 93),Z5642,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u47 (R u45 Z2386 45) 47),(R (R Z7067 u64 64) u128 128),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,⟨Z3564,Z7702,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z5223 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z5803,Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R Z4510 u91 91),Z300,Z300⟩,⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5435 u39 39) u103 103),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z1976,(R (R Z6786 u16 16) u80 80),Z1976,Z1976⟩,⟨(R Z2887 u128 128),(R (R Z7454 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z512,Z4961,Z512,Z512⟩,⟨Z1380,Z5554,Z1380,Z1380⟩,⟨Z2243,(R (R Z6877 u64 64) u128 128),Z2243,Z2243⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7583,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R Z5094 u39 39) u103 103),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1593 93),(R Z5676 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z7088,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,(R (R Z7740 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4170,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,(R Z5252 u91 91),Z1122,Z1122⟩,⟨Z1848,Z5846,Z1848,Z1848⟩,⟨Z2763,Z7362,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4622 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1236,Z5464,Z1236,Z1236⟩,⟨(R (R Z2080 u72 72) u103 103),Z6806,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 Z2952 62),(R (R Z7481 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z563 u91 91),Z4990,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u124 Z1455 124),(R Z5592 u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2271 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3433,(R (R Z7626 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z927,(R Z5129 u91 91),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u128 128),Z5710,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2526 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3708,Z7785,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4236,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1161,Z5273,Z1161,Z1161⟩,⟨Z1867,Z6735,Z1867,Z1867⟩,⟨Z2805,(R (R Z7414 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),Z4690,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1310,(R (R Z5484 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2164,Z6829,Z2164,Z2164⟩,⟨(R u124 Z3026 124),(R (R Z7511 u64 64) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z590 u16 16),Z5016,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5618,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u124 Z2287 124),(R (R Z6991 u64 64) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3508,(R (R Z7659 u64 64) u128 128),Z3508,Z3508⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5152,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1751,Z5734,Z1751,Z1751⟩,⟨Z2575,(R (R Z7187 u64 64) u128 128),Z2575,Z2575⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1006 20),Z5189,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1814 u103 103),Z5782,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,Z7243,Z2628,Z2628⟩⟩,⟨⟨Z281,Z4403,Z281,Z281⟩,⟨Z1195,Z5309,Z1195,Z1195⟩,⟨Z1962,Z6771,Z1962,Z1962⟩,⟨(R Z2865 u64 64),(R (R Z7439 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,Z4928,Z500,Z500⟩,⟨Z1353,(R (R Z5534 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2218,Z6856,Z2218,Z2218⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7560 u64 64) u128 128),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z5061 u91 91),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1555 29),(R (R (R Z5655 u39 39) u91 91) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z7071 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3574,(R (R Z7711 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5229,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,(R (R Z5817 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,(R (R Z4558 u39 39) u103 103),Z340,Z340⟩,⟨(R u20 Z1212 20),Z5442,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u8 Z2046 8),(R (R Z6790 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2891 u128 128),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z531,(R Z4967 u91 91),Z531,Z531⟩,⟨Z1414,(R (R Z5561 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2249,Z6885,Z2249,Z2249⟩,⟨Z3319,(R (R Z7596 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5106,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R (R (R Z5682 u39 39) u91 91) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z7096,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R (R Z7747 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4208 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1133,Z5258,Z1133,Z1133⟩,⟨Z1853,Z5859,Z1853,Z1853⟩,⟨Z2773,(R (R Z7391 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4629 u39 39) u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1251 u72 72),Z5468,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2115 109),Z6810,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2975 124),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z568,(R Z4995 u91 91),Z568,Z568⟩,⟨(R u29 Z1469 29),Z5598,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R (R Z6941 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3451,Z7635,Z3451,Z3451⟩⟩,⟨⟨(R Z932 u84 84),(R Z5137 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5717 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z7131,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3726,(R (R Z7802 u64 64) u128 128),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4322 u91 91),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1170,Z5280,Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6739,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2817,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z2817,Z2817⟩⟩,⟨⟨Z465,Z4705,Z465,Z465⟩,⟨Z1323,Z5490,Z1323,Z1323⟩,⟨Z2177,Z6833,Z2177,Z2177⟩,⟨(R u124 Z3033 124),Z7517,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z599,Z5024,Z599,Z599⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5624,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2315 109),Z7002,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3521,Z7667,Z3521,Z3521⟩⟩,⟨⟨(R u20 Z990 20),Z5158,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1755,Z5746,Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z995 20),(R (R Z5166 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4342,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,(R (R Z5288 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1936,(R (R Z6749 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2831,(R (R Z7427 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z478,Z4911,Z478,Z478⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨Z2185,Z6840,Z2185,Z2185⟩,⟨(R u124 Z3081 124),(R (R Z7530 u64 64) u128 128),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z611,(R (R Z5031 u39 39) u103 103),Z611,Z611⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5631 u39 39) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2359 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3530,Z7689,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1011 20),Z5213,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1820,(R (R Z5792 u39 39) u103 103),Z1820,Z1820⟩,⟨Z2660,Z7265,Z2660,Z2660⟩⟩,⟨⟨Z292,Z4442,Z292,Z292⟩,⟨Z1200,Z5424,Z1200,Z1200⟩,⟨Z1968,(R (R Z6779 u16 16) u80 80),Z1968,Z1968⟩,⟨Z2872,(R (R Z7445 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z505,Z4953,Z505,Z505⟩,⟨Z1358,(R (R Z5543 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2235,Z6863,Z2235,Z2235⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7572,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5067,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1566 29),(R Z5666 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7076 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3593,Z7724,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,Z5241,Z1111,Z1111⟩,⟨Z1836,(R (R Z5824 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u62 Z2745 62),Z7336,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4572,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u8 Z1217 8),(R Z5450 u91 91),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2051 u39 39),Z6796,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2927 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z547,Z4978,Z547,Z547⟩,⟨(R u20 Z1421 20),Z5573,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2260,(R (R Z6902 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3337,Z7612,Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5116,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5693 u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z7109,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3644,Z7760,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4223 u39 39) u103 103),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1143,Z5264,Z1143,Z1143⟩,⟨Z1858,Z6721,Z1858,Z1858⟩,⟨(R Z2784 u126 126),(R (R Z7403 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4636 u39 39) u103 103),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u29 Z1261 29),Z5475,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R (R Z6817 u64 64) u128 128),Z2136,Z2136⟩,⟨(R Z2997 u126 126),Z7494,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z579,(R (R Z5004 u39 39) u103 103),Z579,Z579⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5609 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u124 Z2280 124),Z6960,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3458,Z7644,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z942 20),Z5142,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1723,Z5724,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z7146,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3761,(R (R Z7822 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),Z5173,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1788 u39 39),(R (R Z5764 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z7229,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4354,Z247,Z247⟩,⟨Z1183,Z5294,Z1183,Z1183⟩,⟨(R (R Z1948 u37 37) u46 46),Z6756,(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨(R Z2837 u103 103),(R (R Z7432 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z491,Z4916,Z491,Z491⟩,⟨Z1344,(R Z5522 u91 91),Z1344,Z1344⟩,⟨Z2189,(R (R Z6847 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u124 Z3088 124),Z7546,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z615,Z5038,Z615,Z615⟩,⟨(R u93 Z1529 93),Z5637,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2381 u126 126),(R (R Z7053 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3538,(R (R Z7696 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5798,Z1824,Z1824⟩,⟨(R u124 Z2668 124),(R (R Z7295 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4493 u91 91),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u8 Z1204 8),Z5430,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1973,(R (R Z6783 u16 16) u80 80),Z1973,Z1973⟩,⟨Z2879,(R (R Z7450 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z509,Z4957,Z509,Z509⟩,⟨Z1369,Z5550,Z1369,Z1369⟩,⟨(R Z2240 u111 111),Z6871,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7580,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5088,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5672 u39 39) u91 91) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,Z7733,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4158 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1118,(R Z5248 u91 91),Z1118,Z1118⟩,⟨Z1841,(R (R Z5834 u39 39) u103 103),Z1841,Z1841⟩,⟨(R u62 Z2752 62),(R (R Z7352 u64 64) u128 128),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u8 Z356 8),Z4594,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1221 8),Z5457,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2073,Z6801,Z2073,Z2073⟩,⟨(R u113 Z2939 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z4984,Z560,Z560⟩,⟨(R u20 Z1430 20),Z5583,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2268 u60 60),(R (R Z6933 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3393,Z7620,Z3393,Z3393⟩⟩,⟨⟨(R u20 Z897 20),Z5122,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R Z1654 u128 128),(R Z5701 u91 91),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2523 49),Z7113,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3675,(R (R Z7775 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z176,Z4233,Z176,Z176⟩,⟨Z1147,Z5270,Z1147,Z1147⟩,⟨Z1863,(R (R Z6730 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2794,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z440 65),Z4658,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u91 91),(R (R Z5481 u39 39) u103 103),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2156,Z6822,Z2156,Z2156⟩,⟨Z3018,(R (R Z7500 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R Z586 u16 16),Z5011,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1489 93),Z5613,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2284 124),Z6977,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3489,Z7652,Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R Z5149 u39 39) u103 103),Z962,Z962⟩,⟨Z1737,(R (R Z5728 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2557 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1003 20),Z5182,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1811,Z5774,Z1811,Z1811⟩,⟨(R u113 Z2616 113),Z7240,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4391 u39 39) u103 103),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨Z1956,(R (R Z6764 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2841,(R (R Z7436 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z497,Z4923,Z497,Z497⟩,⟨Z1348,(R Z5531 u91 91),Z1348,Z1348⟩,⟨Z2209,Z6853,Z2209,Z2209⟩,⟨(R u124 Z3098 124),Z7554,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5047,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1552 u126 126),Z5643,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u47 (R u45 Z2394 45) 47),(R (R Z7068 u16 16) u80 80),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,⟨Z3566,(R (R Z7704 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5806,Z1828,Z1828⟩,⟨(R u49 Z2688 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4522 u39 39) u103 103),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u8 Z1209 8),Z5436,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2030,(R (R Z6787 u16 16) u80 80),Z2030,Z2030⟩,⟨(R Z2888 u128 128),(R (R Z7455 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z518,Z4962,Z518,Z518⟩,⟨Z1382,Z5558,Z1382,Z1382⟩,⟨Z2244,(R (R Z6880 u64 64) u128 128),Z2244,Z2244⟩,⟨(R (R Z3263 u111 111) u125 125),Z7585,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5096,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1594 93),(R Z5679 u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z7089,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,Z7741,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,(R Z5253 u91 91),Z1124,Z1124⟩,⟨Z1849,Z5849,Z1849,Z1849⟩,⟨Z2764,Z7364,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4623 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1242,(R (R Z5465 u39 39) u103 103),Z1242,Z1242⟩,⟨(R (R Z2081 u72 72) u103 103),Z6807,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u62 Z2953 62),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4991 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u124 Z1458 124),(R Z5593 u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2272,(R (R Z6938 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3434,(R (R Z7631 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z928,(R (R (R Z5130 u39 39) u91 91) u103 103),Z928,Z928⟩,⟨(R (R Z1658 u80 80) u128 128),Z5712,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2527 49),Z7128,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3710,(R (R Z7786 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4238,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1164,Z5276,Z1164,Z1164⟩,⟨Z1868,Z6736,Z1868,Z1868⟩,⟨(R Z2808 u39 39),(R (R Z7415 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z455 u77 77),Z4694,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1317,(R (R Z5487 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2166,Z6830,Z2166,Z2166⟩,⟨(R u124 Z3028 124),Z7512,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z591 u16 16),Z5017,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1501 29),Z5619,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u124 Z2288 124),Z6992,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3509,Z7660,Z3509,Z3509⟩⟩,⟨⟨(R Z985 u84 84),Z5153,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1752,Z5737,Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1007 20),Z5208,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1815,Z5785,Z1815,Z1815⟩,⟨(R u20 Z2635 20),Z7257,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z282,Z4404,Z282,Z282⟩,⟨Z1196,Z5418,Z1196,Z1196⟩,⟨Z1963,Z6772,Z1963,Z1963⟩,⟨(R Z2866 u64 64),(R (R Z7440 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,(R (R Z4929 u39 39) u103 103),Z501,Z501⟩,⟨Z1354,Z5535,Z1354,Z1354⟩,⟨Z2219,Z6857,Z2219,Z2219⟩,⟨(R u124 Z3102 124),(R (R Z7563 u64 64) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5063,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨(R u29 Z1556 29),(R Z5658 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u47 Z2440 47),(R (R Z7072 u16 16) u80 80),(R u47 Z2440 47),(R u47 Z2440 47)⟩,⟨Z3575,Z7713,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5230,Z1091,Z1091⟩,⟨Z1832,(R (R Z5818 u39 39) u103 103),Z1832,Z1832⟩,⟨(R Z2731 u125 125),(R (R Z7305 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z343,(R (R Z4559 u39 39) u103 103),Z343,Z343⟩,⟨(R u20 (R u8 Z1213 8) 20),(R Z5444 u91 91),(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨Z2047,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z2047,Z2047⟩,⟨(R Z2892 u128 128),(R (R Z7461 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z539,Z4968,Z539,Z539⟩,⟨(R u20 Z1415 20),(R (R Z5562 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2251,(R (R Z6886 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3320,Z7599,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5107 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),(R (R (R Z5683 u39 39) u91 91) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),Z7101,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3637,Z7748,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z5260 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1854,Z5865,Z1854,Z1854⟩,⟨Z2776,(R (R Z7398 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4631 u39 39) u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5469,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2116 109),Z6811,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2976 124),Z7489,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z569,(R Z4997 u91 91),Z569,Z569⟩,⟨(R u29 Z1470 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3452,Z7636,Z3452,Z3452⟩⟩,⟨⟨(R Z933 u84 84),Z5138,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5718,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z7137,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3729,Z7806,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1171,Z5284,Z1171,Z1171⟩,⟨(R u109 Z1906 109),Z6741,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2818,(R (R Z7423 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z471,Z4718,Z471,Z471⟩,⟨Z1327,Z5493,Z1327,Z1327⟩,⟨Z2180,Z6834,Z2180,Z2180⟩,⟨Z3037,Z7519,Z3037,Z3037⟩⟩,⟨⟨Z600,Z5025,Z600,Z600⟩,⟨(R u29 Z1505 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3524,(R (R Z7672 u64 64) u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u20 Z991 20),Z5159,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1756,(R (R Z5753 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2587 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z996 20),(R (R Z5167 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1762,(R (R Z5761 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2603 113),Z7206,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4346,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1179,(R (R Z5291 u39 39) u103 103),Z1179,Z1179⟩,⟨Z1943,Z6752,Z1943,Z1943⟩,⟨(R Z2834 u103 103),(R (R Z7428 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z486,Z4912,Z486,Z486⟩,⟨Z1336,(R (R Z5513 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2186,Z6841,Z2186,Z2186⟩,⟨(R u124 Z3082 124),Z7533,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5032 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5632,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2360 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,Z7691,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1014 20),(R (R Z5214 u39 39) u103 103),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1821,(R (R Z5795 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u124 Z2662 124),Z7266,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z293,(R (R (R Z4482 u39 39) u91 91) u103 103),Z293,Z293⟩,⟨Z1201,Z5425,Z1201,Z1201⟩,⟨Z1969,(R (R Z6780 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2873,(R (R Z7446 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z506,(R Z4954 u91 91),Z506,Z506⟩,⟨Z1359,Z5545,Z1359,Z1359⟩,⟨(R Z2236 u111 111),Z6864,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7573,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5068,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R Z5667 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z7077 u16 16) u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨Z3594,(R (R Z7726 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4106,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,Z5242,Z1114,Z1114⟩,⟨Z1837,(R (R Z5827 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u62 Z2748 62),Z7344,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4587,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u20 (R u8 Z1218 8) 20),(R Z5453 u91 91),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨Z2067,Z6797,Z2067,Z2067⟩,⟨(R u113 Z2928 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨(R u20 Z1424 20),Z5576,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2263 u60 60),(R (R Z6917 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3339,Z7613,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5117,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1637,(R Z5694 u91 91),Z1637,Z1637⟩,⟨(R u113 Z2519 113),Z7110,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3647,Z7769,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4224 u39 39) u103 103),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1144,Z5267,Z1144,Z1144⟩,⟨Z1859,Z6722,Z1859,Z1859⟩,⟨(R Z2786 u126 126),(R (R Z7404 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4646 u39 39) u103 103),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1267 29),Z5476,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2150,Z6818,Z2150,Z2150⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨Z580,Z5005,Z580,Z580⟩,⟨(R u93 Z1484 93),Z5610,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2281,Z6966,Z2281,Z2281⟩,⟨Z3460,Z7645,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z943 20),Z5143,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1733,(R (R Z5725 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z7152,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3762,Z7824,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1000 20),Z5174,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1789,(R (R Z5767 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z7230,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4366,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1184,Z5297,Z1184,Z1184⟩,⟨Z1951,Z6758,Z1951,Z1951⟩,⟨(R Z2838 u103 103),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z492,Z4917,Z492,Z492⟩,⟨Z1345,(R (R (R Z5524 u39 39) u91 91) u103 103),Z1345,Z1345⟩,⟨Z2197,Z6848,Z2197,Z2197⟩,⟨(R u124 Z3092 124),Z7547,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z616 u80 80),Z5041,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u47 (R u45 Z2383 45) 47),Z7056,(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,⟨Z3540,Z7698,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),Z5218,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,Z5801,Z1825,Z1825⟩,⟨(R u124 Z2671 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4494 u91 91),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1205,Z5432,Z1205,Z1205⟩,⟨Z1974,(R (R Z6784 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2882,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z510,(R (R Z4958 u39 39) u103 103),Z510,Z510⟩,⟨Z1370,(R (R Z5551 u39 39) u103 103),Z1370,Z1370⟩,⟨(R Z2241 u111 111),Z6872,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7581,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5090 u91 91),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R Z5674 u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z7084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,Z7734,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4159 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1119,(R Z5249 u91 91),Z1119,Z1119⟩,⟨Z1845,Z5839,Z1845,Z1845⟩,⟨(R u62 Z2754 62),Z7354,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u8 Z357 8),Z4604,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1229,Z5459,Z1229,Z1229⟩,⟨(R (R Z2078 u72 72) u103 103),Z6803,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2942 u125 125),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z561 u91 91),Z4986,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1451,(R Z5587 u91 91),Z1451,Z1451⟩,⟨Z2269,(R (R Z6934 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3395,(R (R Z7622 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z908,Z5126,Z908,Z908⟩,⟨(R (R Z1655 u80 80) u128 128),Z5708,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2524 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3679,Z7776,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z182,Z4234,Z182,Z182⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z1865,(R (R Z6733 u16 16) u80 80),Z1865,Z1865⟩,⟨Z2796,(R (R Z7411 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z441 65),Z4670,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R Z5482 u39 39) u103 103),Z1307,Z1307⟩,⟨(R (R Z2158 u41 41) u46 46),Z6823,(R (R Z2158 u41 41) u46 46),(R (R Z2158 u41 41) u46 46)⟩,⟨Z3019,Z7501,Z3019,Z3019⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5013 u39 39) u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1490 93),Z5616,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2285 124),Z6984,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3495,Z7653,Z3495,Z3495⟩⟩,⟨⟨Z981,Z5150,Z981,Z981⟩,⟨Z1749,(R (R Z5731 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2558 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1004 20),Z5183,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1812 u103 103),Z5775,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2617 113),Z7241,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4401,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1193,Z5303,Z1193,Z1193⟩,⟨Z1957,Z6769,Z1957,Z1957⟩,⟨Z2844,(R (R Z7437 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z498,(R Z4925 u91 91),Z498,Z498⟩,⟨Z1349,Z5532,Z1349,Z1349⟩,⟨(R Z2213 u41 41),Z6854,(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7556 u64 64) u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),Z5050,(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨Z1553,Z5646,Z1553,Z1553⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z7069 u16 16) u80 80),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,⟨Z3570,Z7706,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5225,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1829,Z5807,Z1829,Z1829⟩,⟨(R u113 Z2708 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4523 u39 39) u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1210,Z5438,Z1210,Z1210⟩,⟨(R u8 Z2043 8),(R (R Z6788 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2889,(R (R Z7456 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z519,Z4965,Z519,Z519⟩,⟨Z1383,(R (R Z5559 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2246,(R (R Z6882 u64 64) u128 128),Z2246,Z2246⟩,⟨Z3317,(R (R Z7587 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),Z5101,(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u93 Z1595 93),(R (R (R Z5680 u39 39) u91 91) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7742,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4194,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R Z5254 u91 91),Z1128,Z1128⟩,⟨Z1850,Z5853,Z1850,Z1850⟩,⟨Z2770,Z7370,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4627 u39 39) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5466,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2082 u72 72),Z6808,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u62 Z2965 62),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,(R Z4992 u91 91),Z565,Z565⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5594 u91 91),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2273,(R (R Z6939 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3436,Z7633,Z3436,Z3436⟩⟩,⟨⟨(R Z930 u84 84),(R Z5132 u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5713,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z7129,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3715,Z7797,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4240,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1167,(R (R Z5277 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1869,Z6737,Z1869,Z1869⟩,⟨(R Z2810 u39 39),(R (R Z7416 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,Z4695,Z459,Z459⟩,⟨Z1321,Z5488,Z1321,Z1321⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,⟨(R u124 Z3030 124),Z7515,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z593,Z5020,Z593,Z593⟩,⟨(R u29 Z1502 29),Z5620,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2290,Z6994,Z2290,Z2290⟩,⟨Z3510,Z7661,Z3510,Z3510⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5156,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1753,Z5739,Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1008 20),(R Z5210 u91 91),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1817 u103 103),(R (R Z5789 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u20 Z2647 20),Z7259,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z283,Z4406,Z283,Z283⟩,⟨Z1197,(R Z5419 u91 91),Z1197,Z1197⟩,⟨Z1965,Z6773,Z1965,Z1965⟩,⟨Z2867,(R (R Z7442 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z502,Z4932,Z502,Z502⟩,⟨Z1355,Z5537,Z1355,Z1355⟩,⟨Z2224,Z6858,Z2224,Z2224⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7565 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z714,Z5064,Z714,Z714⟩,⟨(R u29 Z1557 29),(R Z5659 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7073 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3577,Z7715,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4090 u39 39) u103 103),Z88,Z88⟩,⟨Z1095,Z5231,Z1095,Z1095⟩,⟨Z1833,(R (R Z5819 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2734,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4560 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 Z1214 20),(R Z5445 u91 91),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u8 Z2048 8),Z6793,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2893,(R (R Z7462 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z542,(R (R Z4971 u39 39) u103 103),Z542,Z542⟩,⟨Z1416,(R (R Z5565 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2253,Z6891,Z2253,Z2253⟩,⟨Z3321,Z7602,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5109,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5686 u39 39) u91 91) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3639,(R (R Z7753 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z4215,Z139,Z139⟩,⟨Z1135,Z5261,Z1135,Z1135⟩,⟨Z1855,Z6713,Z1855,Z1855⟩,⟨Z2779,(R (R Z7399 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z4632 u39 39) u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5472,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z6812,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),Z7490,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z573,(R Z4998 u91 91),Z573,Z573⟩,⟨(R u29 Z1473 29),Z5603,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2277,Z6948,Z2277,Z2277⟩,⟨Z3454,Z7637,Z3454,Z3454⟩⟩,⟨⟨Z934,Z5139,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5719,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z7138,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3730,(R (R Z7807 u64 64) u128 128),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4334,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1172,(R (R Z5285 u39 39) u103 103),Z1172,Z1172⟩,⟨(R u109 Z1917 109),Z6742,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2820,(R (R Z7424 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z472,Z4906,Z472,Z472⟩,⟨Z1328,Z5494,Z1328,Z1328⟩,⟨Z2182,Z6836,Z2182,Z2182⟩,⟨Z3042,(R (R Z7521 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z601,Z5028,Z601,Z601⟩,⟨(R u29 Z1506 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7016,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3525,(R (R Z7681 u64 64) u128 128),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z992 20),Z5160,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1757,Z5755,Z1757,Z1757⟩,⟨(R u49 Z2588 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28879 ok28879)
