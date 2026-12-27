import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38105 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 9076897063737167347768) (lf 77978150488493595035746308)) (node (lf 1279072875734867980) (lf 878297596391964716) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1728707) (lf 8855148809891132719132) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 129751499767816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79790579942186610048679940) (lf 3342675) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 16912769148) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262138234951729288) (lf 7084324430306089467934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 114358605185036) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750407) (lf 878287698908119056) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384971407) (lf 6641539514444890226704) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512451469747699730) (lf 8855446054063609479208) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1080995317913796782) (lf 101166210285606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 99516339658901) (lf 99516339658901)) (node (lf 864792845361676440) (lf 7379409281792660979736) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973286937) (lf 131953475846196) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 9076843009546522525732) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1089541) (lf 3260709) (lf 8560226107782356140102) (lf 1089541)) (node (lf 122058542669974) (lf 1135001672419213347) (lf 122058542669974) (lf 122058542669974)) (node (lf 15503909063) (lf 8855211860285916020764) (lf 15503909063) (lf 15503909063)) (node (lf 8929278100447367282850) (lf 118756383326216) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 1135014321366990912) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285399777292) (lf 7379508364282998194206) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040960235) (lf 127552879132686) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671480967) (lf 878307490117713936) (lf 10671480967) (lf 10671480967)) (node (lf 1089970077883973778) (lf 8264916043329066860560) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16443449541) (lf 8855247897879028072492) (lf 16443449541) (lf 16443449541)) (node (lf 132507057856721) (lf 1998964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10256777027746147745798) (lf 963856087935901724) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4362575917) (lf 7084324427007554584600) (lf 4362575917) (lf 4362575917)) (node (lf 1558297154291384394) (lf 123158187999296) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 7986864223) (lf 118759604551736) (lf 7986864223) (lf 7986864223)))) (node (node (node (lf 13221601413) (lf 3457327) (lf 9003083079038570184784) (lf 13221601413)) (node (lf 55528894341157) (lf 12080930868) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 105563585773596) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 8560181037701221892104) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 3441009) (lf 13624270987) (lf 13624270987)) (node (lf 11745468587) (lf 1080987066810892384) (lf 11745468587) (lf 11745468587)) (node (lf 16040845455) (lf 7896107270340352737310) (lf 16040845455) (lf 16040845455)) (node (lf 8389501029) (lf 114359142055956) (lf 8389501029) (lf 8389501029))) (node (node (lf 114908697059469) (lf 878294296514854936) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447589) (lf 109960827043856) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 8855401020266358947884) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566579) (lf 135253084520516) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301653) (lf 878300893987373086) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992669) (lf 7379508360984463310872) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 9298059838636526469184) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 129755660517446) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 8855401011470265925660) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 78074720927756) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125925) (lf 8855121781696298680336) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 8264925063722461151272) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 134150485868566) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 900827138058944536) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 6346382606463792283672) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 7379562416274619760686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974935) (lf 135254426697816) (lf 974935) (lf 974935))) (node (node (lf 119307280507017) (lf 1135014319085289502) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702584) (lf 8855337958876459368472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 8707502788712033533960) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 135255500439656) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 8707755023276515573828) (lf 1335429)) (node (lf 103364630315148) (lf 11544059948) (lf 103364630315148) (lf 103364630315148)) (node (lf 15369576645) (lf 7084306414808068325404) (lf 15369576645) (lf 15369576645)) (node (lf 1990885) (lf 7969732104954111623176) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 900825489529700416) (lf 57727112241161) (lf 57727112241161)) (node (lf 614411) (lf 8855211861385427648542) (lf 614411) (lf 614411)) (node (lf 128108608430249) (lf 7674674273965792755724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96216999387275) (lf 878294295977984016) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 8855148803294062952464) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 95669054717996) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 118758396592166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957909) (lf 810737553593761820) (lf 12147957909) (lf 12147957909)) (node (lf 516139) (lf 9297870665461944008728) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 8265006135112823734324) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693418338057388088) (lf 114360350015526) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 8560262136579375169606) (lf 4630585349)) (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 7084333436405832597532) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261243017) (lf 3195235) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027415695) (lf 9297969747952281223198) (lf 14027415695) (lf 14027415695)) (node (lf 16040943787) (lf 114358739402766) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187857) (lf 963877532305375248) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 95667175669776) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 117659287601196) (lf 14832672917) (lf 14832672917)) (node (lf 7986913395) (lf 114361557975096) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171548823) (lf 1080953531236483100) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 8855211858086892765208) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 123158724870216) (lf 1827027) (lf 1827027)) (node (lf 210014103650366) (lf 135252279214136) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 8781713147352444665944) (lf 7231862348606289805445)) (node (lf 99517413531813) (lf 900818886352863267) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 131951865233436) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 7969930263337716285448) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888523) (lf 3539313) (lf 24740957888523) (lf 24740957888523)) (node (lf 15772016811) (lf 1135039055815114819) (lf 15772016811) (lf 15772016811)) (node (lf 1071978771065159822) (lf 8855401012569777553438) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057873069) (lf 101165002326036) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936828446616682632) (lf 878296495538143256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 138548129792016) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 9298239971626505338924) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 129755660517446) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846103) (lf 864780749256523806) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592303) (lf 9297969744653746339864) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9298167925027583557696) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 6346436652957855711262) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 101164465455116) (lf 16040911047) (lf 16040911047))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 6346382602065745772560) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027399313) (lf 8264952085320225423400) (lf 14027399313) (lf 14027399313)) (node (lf 62129856897071) (lf 134150485868566) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15944596496403) (lf 1080947480969371672) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 7084252369413516525592) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061472918) (lf 7896107279136445759534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259798) (lf 135255500439656) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007061) (lf 878297596123529256) (lf 119309428007061) (lf 119309428007061)) (node (lf 175926223011896) (lf 9298122867041077215256) (lf 175926223011896) (lf 175926223011896)) (node (lf 12986944728738600517712) (lf 82472499068936) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 135256305746036) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 8707800059272789360708) (lf 1335431)) (node (lf 990895282651824268) (lf 900814488306286627) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 9297915703657241051164) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3473755) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 963875884313002048) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315529797) (lf 7084333437505344225310) (lf 7315529797) (lf 7315529797)) (node (lf 132506789159081) (lf 9002947933666353479692) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 9731956871) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 7084306408210998558736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449555) (lf 8264925065921484406828) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662138960) (lf 1507384) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147925125) (lf 13087506460) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 7084306412609045069848) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 9298059832039456702516) (lf 15101272217) (lf 15101272217)) (node (lf 1711436585663037500) (lf 7674737338654227218470) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 8707908146763358076998) (lf 4630683653)) (node (lf 1368227) (lf 900827139535339566) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 9297942725255005323292) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 7674728314962298044424) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 3342691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1044936279962468516) (lf 1135017065582231619) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040845521) (lf 123155906297886) (lf 16040845521) (lf 16040845521)) (node (lf 7584194667) (lf 134149948997646) (lf 7584194667) (lf 7584194667))) (node (node (lf 44531361882121) (lf 1134996725959720976) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 9297942718657935556624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854691476) (lf 7379562415175108132908) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986896947) (lf 134152767569976) (lf 7986896947) (lf 7986896947))) (node (node (lf 711652314142883974) (lf 1134992876326379548) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107741) (lf 7084333434206809341976) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 131955757547606) (lf 1810525) (lf 1810525)) (node (lf 16980385985) (lf 127556503011396) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9003074085033454960744) (lf 4764803079)) (node (lf 125906229469349) (lf 963877534721294388) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 8265006121918684200988) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 9076734907762302648328) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946296333) (lf 3408249) (lf 1946296333) (lf 1946296333)) (node (lf 59926403915789) (lf 6198790635077291409424) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223433) (lf 94569274638376) (lf 6510223433) (lf 6510223433)) (node (lf 139104396091565) (lf 8707908119275567382548) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 810737553325326360) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 9298023783451228373008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 8264952088618760306734) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 127557308317776) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 963857187447791646) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 123155503644696) (lf 516143) (lf 516143)) (node (lf 6510338079) (lf 8855446071655795523656) (lf 6510338079) (lf 6510338079)) (node (lf 3482023) (lf 135253889826896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338427527) (lf 14362894422) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 7084306415907579953182) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 7084252365015470014480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 123156577386536) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995246) (lf 101166076067876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182836929063844724740) (lf 1135014318682636312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288703145) (lf 8855139800492854706200) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288983) (lf 9298122879135705120814) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 8707610890496253411364) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850667668) (lf 864783498371137576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1597507) (lf 6346391615862070296604) (lf 1597507) (lf 1597507)) (node (lf 1585320401323098192) (lf 91268592222216) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178773) (lf 8781587028970692018232) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 8707836088069808390212) (lf 1597579)) (node (lf 1288081174635470862) (lf 1008900885470511148) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14430052551) (lf 7084324429206577840156) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940896786378424328) (lf 1080969474624847936) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12249124504285802479684) (lf 8855220868584682405918) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1049465172316979368) (lf 101164599672846) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 96217938911371) (lf 10939924496) (lf 96217938911371) (lf 96217938911371)) (node (lf 11289920812058490978322) (lf 6641602564839673528336) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 16443400341) (lf 7084360466799689891884) (lf 16443400341) (lf 16443400341)) (node (lf 16175194345) (lf 1769560) (lf 16175194345) (lf 16175194345))) (node (node (lf 17044108140551) (lf 878307490923020316) (lf 17044108140551) (lf 17044108140551)) (node (lf 1466539) (lf 9297915701458217795608) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 9298167918430513791028) (lf 778333) (lf 778333)) (node (lf 16980549869) (lf 8707836071577133973542) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 8707908152260916215888) (lf 11074084997)) (node (lf 29140078370853) (lf 1080959575597277230) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 7896017197248293535772) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 1080981571400237142) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 7896071241543333707806) (lf 13624729743) (lf 13624729743)) (node (lf 62129722662957) (lf 82473304375316) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1225023080250851340) (lf 702645109250031640) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 8264952072126085890064) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 9298023798844391161900) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 118760409858116) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191877664902) (lf 783715955963707422) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16980123837) (lf 8855220865286147522584) (lf 16980123837) (lf 16980123837)) (node (lf 1024093) (lf 138554572243056) (lf 1024093) (lf 1024093)) (node (lf 16913268928) (lf 135253084520516) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 1135006073083625524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614661) (lf 8265042150715703230492) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 8707908112678497615880) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020136461) (lf 3187075) (lf 3020136461) (lf 3020136461)) (node (lf 11068532865973856059404) (lf 83572547584016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6510223377) (lf 9297933724652820332584) (lf 6510223377) (lf 6510223377)) (node (lf 1080994218402152620) (lf 114359276273686) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5570224147) (lf 10201096216) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 9298167898639304491024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 117659421818926) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980596) (lf 127557845188696) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573028832560971784) (lf 1080950779504255006) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12819226783) (lf 7896071238244798824472) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 76974940848136) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 134154915053656) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035920284480454790) (lf 15033983072) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 9297915704756752678942) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161893) (lf 135249326424076) (lf 7584161893) (lf 7584161893))) (node (node (lf 17043571204103) (lf 109964249595939) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026049777679) (lf 9297861653864642740240) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080987069898621072) (lf 8265042157312772997160) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192058031) (lf 118758262374436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 756694358065217564) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532881064) (lf 6420178589958019465240) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973401625) (lf 105565196386356) (lf 5973401625) (lf 5973401625)) (node (lf 7986683961) (lf 134151425392676) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 7084261378811794538524) (lf 680003) (lf 680003)) (node (lf 123709890961617) (lf 108860778528776) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277079) (lf 9076770962947600744504) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 7674737355146901635140) (lf 1106053)) (node (lf 10478164998020038557708) (lf 810742494416699427) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1613893) (lf 9297870667660967264284) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241189) (lf 16912449603) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769480) (lf 7379472335485979164702) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 118756651761676) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448974183116652550) (lf 734173610343907344) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 86871082516496) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761491) (lf 9298167911833444024360) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 107763280150566) (lf 1974385) (lf 1974385))) (node (node (lf 10537345173) (lf 783712101566103580) (lf 10537345173) (lf 10537345173)) (node (lf 516157) (lf 7895918115857467949080) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 138550545711156) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825560) (lf 101166210285606) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8707800060372300988486) (lf 872488965)) (node (lf 122058542669966) (lf 1135001675037114412) (lf 122058542669966) (lf 122058542669966)) (node (lf 14430036103) (lf 9297933718055750565916) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 127552476479496) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 963880277192015907) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802430476) (lf 7896017198347805163550) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15906726091) (lf 129751902421006) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 900799095143686160) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 8855211853688846254096) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 9297969755648862617644) (lf 14564237461) (lf 14564237461)) (node (lf 16175177937) (lf 2015350) (lf 16175177937) (lf 16175177937))) (node (node (lf 87421443301523) (lf 963856087936163868) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575901) (lf 7379472332187444281368) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 131954281152576) (lf 1827037) (lf 1827037)) (node (lf 210014640652382) (lf 127555697705016) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 11074183301) (lf 3195187) (lf 8707908156658962727000) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 13087703092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 109961632350236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 8707754990291166740488) (lf 16443547845) (lf 16443547845))) (node (node (lf 909820592747806859) (lf 3457393) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11611234443) (lf 1080987068958376032) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159878) (lf 8855337962174994251806) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 68726792429613) (lf 118757188632596) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114908697043081) (lf 774702701744513048) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 117657408552976) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 9298122878036193493036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679221) (lf 114362497499206) (lf 7852679221) (lf 7852679221))) (node (node (lf 48929945346069) (lf 10940039198) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091053) (lf 7896017195049270280216) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 8265105220901695832128) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 134153707094086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 56627600613383) (lf 13087801408) (lf 56627600613383) (lf 56627600613383)) (node (lf 128107668906183) (lf 9298122869240100470812) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 9297843639466133225488) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 9297942731852075089960) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211051) (lf 135249997512726) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 963853888912908312) (lf 14161207443) (lf 14161207443)) (node (lf 31339638497305) (lf 6420169582758764707864) (lf 31339638497305) (lf 31339638497305)) (node (lf 8191327264458147414166) (lf 7896071250339426730030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259798) (lf 129757942218856) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007063) (lf 774711505823563816) (lf 119309428007063) (lf 119309428007063)) (node (lf 1441187619047702584) (lf 9298059816646293913624) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 81372987424776) (lf 1826975) (lf 1826975)) (node (lf 3244303) (lf 130857722298476) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3473693) (lf 9002902928456405270596) (lf 1597573)) (node (lf 120956816359564) (lf 13087637548) (lf 120956816359564) (lf 120956816359564)) (node (lf 13490495621) (lf 7895963154052764991516) (lf 13490495621) (lf 13490495621)) (node (lf 1876163) (lf 8707601867903835865096) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432583) (lf 3359067) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 900825483422752832) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925323) (lf 9297933719155262193694) (lf 1925323) (lf 1925323)) (node (lf 132506789388489) (lf 7969876222341210996748) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 9731956875) (lf 9731956875)) (node (lf 1071952929991475342) (lf 9297870661063897497616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 7084333445201925619756) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 127554489745446) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 878300893853155356) (lf 99516339626117) (lf 99516339626117)) (node (lf 417835) (lf 6420223625954293252120) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 8855301945472603127860) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693417238545760312) (lf 118758396592166) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 8707836089169320017990) (lf 1409392645)) (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 7379481341585722294300) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 135249057988616) (lf 7047258149) (lf 7047258149))) (node (node (lf 6198790635083801870468) (lf 3228003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 1080973869248479299) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966988999) (lf 105563719991326) (lf 14966988999) (lf 14966988999)) (node (lf 15772246187) (lf 118756785979406) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7084333429808762830864) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 123156845821996) (lf 16443285653) (lf 16443285653)) (node (lf 7852679251) (lf 118759604551736) (lf 7852679251) (lf 7852679251))) (node (node (lf 118207768879239) (lf 1080949679992627228) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 9297933715856727310360) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 131954818023496) (lf 1827019) (lf 1827019)) (node (lf 1720439936224313406) (lf 108864805060676) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 9003074076237361938520) (lf 1006706695)) (node (lf 95119098552453) (lf 900818892459933748) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 138548935098396) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 8560226073697495678984) (lf 1892455) (lf 1892455))) (node (node (lf 1946263563) (lf 3277173) (lf 1946263563) (lf 1946263563)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978771065127054) (lf 9298122870339612098590) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 139104127639725) (lf 118757188632596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941237388) (lf 783709901133471768) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702859460757) (lf 7379562399781945344016) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 98967723868206) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549875) (lf 134153707094086) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759285257) (lf 878307491057238046) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 105563317338136) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9298239982621621616704) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 129756331606096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 14362001443) (lf 96218610196615) (lf 96218610196615)) (node (lf 128107132035269) (lf 6420223629252828135454) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 107761535320076) (lf 16040911015) (lf 16040911015))) (node (node (lf 702640716170477700) (lf 3359103) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674276) (lf 6420169578360718196752) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16175079633) (lf 8855247895680004816936) (lf 16175079633) (lf 16175079633)) (node (lf 7584210991) (lf 8707800033984021921814) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 1080971123154092056) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362543145) (lf 7379400274593406222360) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 9298059828740921819182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577773782) (lf 135255768875116) (lf 16577773782) (lf 16577773782))) (node (node (lf 119309428007049) (lf 810740302842593320) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575609) (lf 9298167903037351002136) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 6124994647185017716744) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 7674728341350577111096) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 9002947964452679057476) (lf 1597575)) (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 12027736542807803314182) (lf 6420241642551826022428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 7674593206973476683784) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920724715757726105608) (lf 963875879145463872) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436383245) (lf 7379481342685233922078) (lf 5436383245) (lf 5436383245)) (node (lf 1080992019110461640) (lf 9076734909961325903884) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 7379454313390888255504) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 8855220876281263800364) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792527921232) (lf 1605700) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6641530511650192507012) (lf 864776894657355804) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 7379454317788934766616) (lf 1548459) (lf 1548459)) (node (lf 14564270233) (lf 8265105214304626065460) (lf 14564270233) (lf 14564270233)) (node (lf 1711436585662906428) (lf 8707800042780114944038) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 9076843028238220197958) (lf 4630814725)) (node (lf 1400995) (lf 963877534318641198) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 98966515908636) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 7969876220142187741192) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3211625) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044928033423917192) (lf 1135017070347386952) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966988943) (lf 131951999451166) (lf 14966988943) (lf 14966988943)) (node (lf 8389501035) (lf 8707800029585975410702) (lf 8389501035) (lf 8389501035))) (node (node (lf 1224988445433233416) (lf 1134986279256612880) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 98965710602256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070428668052) (lf 7896071249239915102252) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577896691) (lf 135252279214136) (lf 16577896691) (lf 16577896691))) (node (node (lf 7895918115861830975622) (lf 1135014318951071772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 7379481339386699038744) (lf 12953559221) (lf 12953559221)) (node (lf 794717) (lf 138552827412566) (lf 794717) (lf 794717)) (node (lf 16175079617) (lf 129755526299716) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 9076897090125446414440) (lf 1543626759)) (node (lf 99517413499013) (lf 1008905283517022260) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754491495030974873608) (lf 8855301932278463594524) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7986864231) (lf 8560262102494514708488) (lf 7986864231) (lf 7986864231))) (node (node (lf 3020038157) (lf 3424633) (lf 3020038157) (lf 3020038157)) (node (lf 11068316684945203691532) (lf 6346364587667236257808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7583965257) (lf 7379472340983537303592) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 1228822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 810731500307120152) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 8855337954478412857360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 9297969756748374245422) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 129756331606096) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330428896601853558792) (lf 963877533244899358) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516127) (lf 131951596797976) (lf 516127) (lf 516127)) (node (lf 778327) (lf 9298239987019668127816) (lf 778327) (lf 778327)) (node (lf 3514795) (lf 127557845188696) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 783718705347707014) (lf 15033172003) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 128107668971721) (lf 7895963155152276619294) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907479523460) (lf 3473791) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062952877763625100) (lf 7379400270195359711248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 123709085524113) (lf 131952670539816) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194347) (lf 107763145932836) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321931657363) (lf 734173611149213724) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 9297861658262689251352) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 8855446057362144362542) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 101166076067876) (lf 7986913337) (lf 7986913337))) (node (node (lf 7969822186296669536392) (lf 900827139132686376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 6420178592157042720796) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 1114120) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 8560262128882793775160) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 8707908145663846449220) (lf 1335443)) (node (lf 105014031999119) (lf 1080958476085461027) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 7379472334386467536924) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 101716168335525) (lf 1135012667535654947) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094292082700) (lf 9297942726354516951070) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1080992019110232232) (lf 107761669537806) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10671480971) (lf 9664225296) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 94567664025616) (lf 12148170899) (lf 12148170899)) (node (lf 14832836805) (lf 7379508371979579588652) (lf 14832836805) (lf 14832836805)) (node (lf 132507192074449) (lf 1900648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 47830836387863) (lf 900809546141335580) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222563498) (lf 6420241640352802766872) (lf 104466222563498) (lf 104466222563498)) (node (lf 761939) (lf 9298239976024551850036) (lf 761939) (lf 761939)) (node (lf 16980484317) (lf 8707908129171172032550) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 9076843033735778336848) (lf 13221568645)) (node (lf 55528357437477) (lf 1080971124630487086) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259986953) (lf 8264952078723155656732) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 9076680864566774104072) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 3154485291) (lf 1135024762163740707) (lf 3154485291) (lf 3154485291)) (node (lf 16040681615) (lf 8265006123018195828766) (lf 16040681615) (lf 16040681615)) (node (lf 8389533805) (lf 1212436) (lf 8389533805) (lf 8389533805))) (node (node (lf 1225023080250851336) (lf 878287699444989976) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 99517816152213) (lf 8855247882485865283600) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 7896107278036934131756) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 127556503011396) (lf 16309182643) (lf 16309182643))) (node (node (lf 963857191810515078) (lf 878297595452440606) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058221) (lf 9297942723055982067736) (lf 12685058221) (lf 12685058221)) (node (lf 761885) (lf 7896107289032050409536) (lf 761885) (lf 761885)) (node (lf 138554573062336) (lf 114362497499206) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 1135006070465912884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502125765) (lf 8855337961075482624028) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798631) (lf 9076842994153359736840) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238057828838834188) (lf 7084234350616960499728) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7583965201) (lf 6641611585233067819048) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399415980) (lf 118757322850326) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9298239956233342550032) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 123156980039726) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 129756868477016) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 1080971123556745246) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935485086) (lf 8265006119719660945432) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843423) (lf 76974940848136) (lf 1843423) (lf 1843423)) (node (lf 3293449) (lf 135254426697816) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3539277) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583015338118) (lf 16107462768) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443769540) (lf 6420241643651337650206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731139051561) (lf 90169349013516) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 25839664226311) (lf 684626312694005776) (lf 25839664226311) (lf 25839664226311)) (node (lf 11142328850567594852390) (lf 6198817656675055681552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 8855337967672552390696) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 127554355527716) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 878294296783290396) (lf 10537312403) (lf 10537312403)) (node (lf 105565532881048) (lf 6641539518842936737816) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288969) (lf 109963242962996) (lf 6510288969) (lf 6510288969)) (node (lf 7852597337) (lf 8560262117887677497380) (lf 7852597337) (lf 7852597337))) (node (node (lf 1279055281468375052) (lf 1134999476013858856) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1614019) (lf 7379409283991684235292) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 114358336749576) (lf 15101305049) (lf 15101305049)) (node (lf 3326231) (lf 9003056044246666379320) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 1138821) (lf 3375389) (lf 7969885260326791331908) (lf 1138821)) (node (lf 103914386137229) (lf 810742501865848876) (lf 103914386137229) (lf 103914386137229)) (node (lf 6778593349) (lf 6346436651858344083484) (lf 6778593349) (lf 6778593349)) (node (lf 1892581) (lf 135249057988616) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 16913031292) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 7895981169550786134046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879765196806) (lf 711647910458277904) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384938639) (lf 7084261372214724771856) (lf 131403384938639) (lf 131403384938639)) (node (lf 1990867) (lf 9298239969427482083368) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 108862791794726) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 878297595318222876) (lf 99516071190661) (lf 99516071190661)) (node (lf 499755) (lf 8264852997332330070040) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 7379562419573154644020) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862825528) (lf 107763280150566) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 9002947965552190685254) (lf 1409359877)) (node (lf 999903581552427150) (lf 1135014320024813612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8486466154191170060422) (lf 6641611578635998052380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 963880277192015939) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027415751) (lf 8264952079822667284510) (lf 14027415751) (lf 14027415751)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745353871) (lf 900827137522073616) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579221) (lf 9297933711458680799248) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443449493) (lf 105564659515436) (lf 16443449493) (lf 16443449493)) (node (lf 16175145169) (lf 107764488110136) (lf 16175145169) (lf 16175145169))) (node (node (lf 118207768879251) (lf 963877533110681628) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389140541) (lf 7895981166252251250712) (lf 8389140541) (lf 8389140541)) (node (lf 1810643) (lf 138551351017536) (lf 1810643) (lf 1810643)) (node (lf 210014640652350) (lf 129754720993336) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 9003056061838852423768) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 864790095440904244) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166948361) (lf 117658213859356) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 9002902895471056437256) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 999913480043151502) (lf 9298059819944828796958) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389500973) (lf 127553281785876) (lf 8389500973) (lf 8389500973))) (node (node (lf 79724123619464) (lf 774708756306296856) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 123154966773776) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 8855446056262632734764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 118760544075846) (lf 8389566517) (lf 8389566517))) (node (node (lf 31337759301641) (lf 10603749406) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091037) (lf 8264952076524132401176) (lf 16980091037) (lf 16980091037)) (node (lf 2072797) (lf 8855401031261475225664) (lf 2072797) (lf 2072797)) (node (lf 3195139) (lf 135253218738246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 13422362659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 8855446047466539712540) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 90169349013516) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 5829873768000938803216) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 7084360464600666636328) (lf 15101206729) (lf 15101206729)) (node (lf 62129856929839) (lf 7305658333195195957270) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 945853788350218387) (lf 963877532842246168) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 3825639465) (lf 6641530511643681980440) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571222) (lf 8265006131814288850990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577872102) (lf 130857453863016) (lf 16577872102) (lf 16577872102))) (node (node (lf 101715094446217) (lf 878296496611885096) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028284) (lf 8265105198911463276568) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843297) (lf 81372987424776) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 134156257230956) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 7969930296323065118788) (lf 1138823)) (node (lf 120958896808084) (lf 864785697394393132) (lf 120958896808084) (lf 120958896808084)) (node (lf 125907571875973) (lf 8264898035527627112476) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 91268592222216) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3391835) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663115) (lf 6641611579735509680158) (lf 1663115) (lf 1663115)) (node (lf 132506789388457) (lf 9002893890470824935436) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 87420906365063) (lf 878296495001272336) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260750) (lf 6420223621556246741008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 7379481350381815316524) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 130853024677926) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312389) (lf 10940022812) (lf 10537312389) (lf 10537312389)) (node (lf 1414164371881738282) (lf 6641584554839210524696) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441666201) (lf 9298023803242437673012) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 127554489745446) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 9002983994349209714758) (lf 2483134469)) (node (lf 417827) (lf 864786790262095907) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 7895990175650529263644) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 8560117987306438590472) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379382255801213173892) (lf 3260771) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160329) (lf 1080973874818842696) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040730823) (lf 109961766567966) (lf 16040730823) (lf 16040730823)) (node (lf 1071986469458493610) (lf 127552879132686) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44531361898509) (lf 1080943082922860560) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 7379481334988652527632) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269854691524) (lf 131952938975276) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679219) (lf 127555697705016) (lf 7852679219) (lf 7852679219))) (node (node (lf 118208171532435) (lf 1080971123422527516) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 6641611576436974796824) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 138551887888456) (lf 1728715) (lf 1728715)) (node (lf 16980517089) (lf 114362363281476) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 9076897081329353392216) (lf 1543577607)) (node (lf 125905692598437) (lf 900827139937992756) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 7379562406379015110684) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957189) (lf 3252619) (lf 1140957189) (lf 1140957189)) (node (lf 1417261) (lf 5756068777307456864272) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 9298239963929923944478) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104396091621) (lf 9002893894868871446548) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114358941237384) (lf 783715955561054232) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 8265006115321614434320) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 7084360467899201519662) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 135253218738246) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48929945329673) (lf 900806791725080606) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 109961363914776) (lf 532543) (lf 532543)) (node (lf 6510338135) (lf 8855401035659521736776) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 130855843250256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 14362632278) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912455598217) (lf 6641584558137745408030) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 6641530507245635469328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206673) (lf 109962437656616) (lf 15101206673) (lf 15101206673)) (node (lf 7449960495) (lf 91270471270436) (lf 7449960495) (lf 7449960495))) (node (node (lf 29139004497941) (lf 1134996726496591896) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 7895909108658213191704) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 8265105211006091182126) (lf 1777753) (lf 1777753)) (node (lf 135805928259798) (lf 91270471270436) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 828746454143238280) (lf 11275624488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559225) (lf 9298239960631389061144) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 7305586267904576503816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 9002902921859335503928) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 9076734940747651481668) (lf 1204363)) (node (lf 1288081172555022350) (lf 963864884029186092) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 98531217821732469624815622) (lf 6641602571436743295004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 7969741112153366380552) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940896786378440740) (lf 963877535526600768) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7315529741) (lf 7895990176750040891422) (lf 7315529741) (lf 7315529741)) (node (lf 1080992019110461608) (lf 8707836057283482812428) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10671497359) (lf 878300893047848976) (lf 10671497359) (lf 10671497359)) (node (lf 3557187603) (lf 8855193839290336739344) (lf 3557187603) (lf 3557187603)) (node (lf 16443400389) (lf 9297942734051098345516) (lf 16443400389) (lf 16443400389)) (node (lf 132507192107241) (lf 1622086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 864780749122306076) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 7895963151853741735960) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 8855401024664405458996) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711436585126035516) (lf 8781587019075087368230) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 8560262142076933308496) (lf 9463472261)) (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 7084360458003596869660) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3342697) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1044936279962468488) (lf 1008923977362178134) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040730767) (lf 138549069316126) (lf 16040730767) (lf 16040730767)) (node (lf 68726792478765) (lf 8707836058382994440206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035389073414974177288) (lf 1135014318145765392) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740197) (lf 7084360451406527102992) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269451923604) (lf 8265006130714777223212) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662515) (lf 108864805060676) (lf 16443662515) (lf 16443662515))) (node (node (lf 963857191877664914) (lf 774706001822973982) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953559213) (lf 7895990173451506008088) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 131956428636256) (lf 8389402717) (lf 8389402717)) (node (lf 16913400032) (lf 130855037943876) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 125906229502117) (lf 1008913530995081268) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877768) (lf 9298023790048298139676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 8707836055084459556872) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 11068532865973856059428) (lf 6420151563962208682000) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416017) (lf 8264916056523206393896) (lf 5436416017) (lf 5436416017)) (node (lf 1135039063399416036) (lf 101165136543766) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570207763) (lf 878300893584719896) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 9298059812248247402512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 105564793733166) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 130855843250256) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330573028832560988180) (lf 1008895937332641822) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575599) (lf 138548666662936) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 9298167937122211463254) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 129756868477016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164743) (lf 3391821) (lf 22541666164743) (lf 22541666164743)) (node (lf 1035923583082487970) (lf 15033720928) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 119311039013001) (lf 8264898036627138740254) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7895909104260166680592) (lf 1433647) (lf 1433647)) (node (lf 132505178546321) (lf 138549740404776) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192090799) (lf 108862657576996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 711654507528044572) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973658265) (lf 6198817661073102192664) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973401673) (lf 9298167915131978907694) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 118758262374436) (lf 7986815065) (lf 7986815065))) (node (node (lf 972878684850667656) (lf 963877533915988008) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 6641539521041959993372) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 101164197019656) (lf 15101321433) (lf 15101321433)) (node (lf 3162391) (lf 8707836081472738623544) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597587) (lf 3178789) (lf 9076843027138708570180) (lf 1597587)) (node (lf 104464276177038) (lf 1080958476085649452) (lf 104464276177038) (lf 104464276177038)) (node (lf 13490512007) (lf 7895981168451274506268) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 108860778528776) (lf 1990851) (lf 1990851))) (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 1135012670153392192) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124497688330010636) (lf 98966650126366) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1080992018976014504) (lf 114358739402766) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11745222795) (lf 13087408144) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 7084324422609508073488) (lf 16308936883) (lf 16308936883)) (node (lf 16443482329) (lf 7896017206044386557996) (lf 16443482329) (lf 16443482329)) (node (lf 16175194321) (lf 1933420) (lf 16175194321) (lf 16175194321))) (node (node (lf 47830836371475) (lf 900805692213452828) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548349) (lf 6641602569237720039448) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 109964048269376) (lf 761931) (lf 761931)) (node (lf 16980484285) (lf 107764488110136) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 10000375941) (lf 3522861) (lf 8781713142954398154832) (lf 10000375941)) (node (lf 55528894308389) (lf 1135002774548742190) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852101) (lf 8855247889082935050268) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 3020251147) (lf 1135024762163740739) (lf 3020251147) (lf 3020251147)) (node (lf 14966907023) (lf 8855301933377975222302) (lf 14966907023) (lf 14966907023)) (node (lf 68727060930605) (lf 101165002326036) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250834952) (lf 711652308504789016) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702322573477) (lf 9297969740255699828752) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 8855337969871575646252) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019665060905138) (lf 129755526299716) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1253401) (lf 810737553727979550) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 98966247473176) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 8265042170506912530496) (lf 8389369885) (lf 8389369885)) (node (lf 16107962560) (lf 118760544075846) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 12885426211) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 9298059818845317169180) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 8781713103371979554824) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532865973856010252) (lf 7379382255796850196496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 62128917192777) (lf 7084333443002902364200) (lf 62128917192777) (lf 62128917192777)) (node (lf 1135037413930598572) (lf 127553416003606) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 5829873772398985314328) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804653068487) (lf 131953073193006) (lf 135804653068487) (lf 135804653068487)) (node (lf 974963) (lf 130856380121176) (lf 974963) (lf 974963))) (node (node (lf 101715094462613) (lf 1134996726899245086) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 8855301930079440338968) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 8559919828922833928200) (lf 15101321375) (lf 15101321375)) (node (lf 3326217) (lf 129757942218856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926016521) (lf 3227987) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 16107724912) (lf 1384489) (lf 1384489)) (node (lf 7969930299079227113608) (lf 6641602572536254922782) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584161865) (lf 91268860657676) (lf 7584161865) (lf 7584161865))) (node (node (lf 25840603766799) (lf 878285499884830736) (lf 25840603766799) (lf 25840603766799)) (node (lf 11142328850567594852366) (lf 6346391609265000529936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7718232147) (lf 9298059825442386935848) (lf 7718232147) (lf 7718232147)) (node (lf 16040943791) (lf 135250937036836) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 774708756574732316) (lf 12147925139) (lf 12147925139)) (node (lf 101716906541208) (lf 86871619387416) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287234073) (lf 117659824472116) (lf 53332287234073) (lf 53332287234073)) (node (lf 7852597305) (lf 8707836070477622345764) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279072873654419468) (lf 1135014319756378152) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630403) (lf 7895918118056491204636) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 118756383326216) (lf 15101305041) (lf 15101305041)) (node (lf 3408153) (lf 9076843020541638803512) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1204357) (lf 3391773) (lf 8560181070686570725444) (lf 1204357)) (node (lf 121506572181645) (lf 878300894926897196) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940559313576148996) (lf 92369446043676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 900825483422728227) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 8264916051025648255006) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 134149814779916) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 7379409277394614468624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 6641611587432091074604) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 114360350015526) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10268876933) (lf 810733698323603484) (lf 10268876933) (lf 10268876933)) (node (lf 516147) (lf 8855148807692109463576) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 7896071253637961613364) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338862694456) (lf 108862791794726) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 9076734941847163109446) (lf 2483101701)) (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 95667980976156) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 963880284506996808) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040730827) (lf 8855247890182446678046) (lf 16040730827) (lf 16040730827)) (node (lf 16040943819) (lf 101164599672846) (lf 16040943819) (lf 16040943819))) (node (node (lf 6420178585566483398790) (lf 963849490866397200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 109962706092076) (lf 16443482309) (lf 16443482309)) (node (lf 1085498367919587536) (lf 108863999754296) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 87421443301511) (lf 1008895937198424092) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094074925) (lf 8264916047727113371672) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 117661166649416) (lf 1810635) (lf 1810635)) (node (lf 210014640521278) (lf 134152767569976) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 9076843038133824847960) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 878307492533633076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 123155772080156) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 9076689871766028861448) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452171) (lf 1135039058432458864) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074081079438) (lf 8265105202209998159902) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 139104396091627) (lf 129752305074196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936828446616682632) (lf 774702703288090648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 131951059927056) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 9298167914032467279916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 48929945346057) (lf 13087522846) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 8855247886883911794712) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 9298122889031309770816) (lf 1810589) (lf 1810589)) (node (lf 3219847) (lf 118761215164496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 13422362691) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 9298239962830412316700) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 1146892) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 6198808649475800924176) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 7379508369780556333096) (lf 16174948553) (lf 16174948553)) (node (lf 7584211047) (lf 118757322850326) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 85772107743256) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 9298023799943902789678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577872086) (lf 134155988795496) (lf 16577872086) (lf 16577872086))) (node (node (lf 119307280490633) (lf 783718705078321192) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926223028280) (lf 8855401009271242670104) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 8707529810309797806088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 135255903092846) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 8560226106682844512324) (lf 1204359)) (node (lf 120958896808076) (lf 878307491996762156) (lf 120958896808076) (lf 120958896808076)) (node (lf 1026930679425286276) (lf 8855193845887406506012) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 7231871349203642138632) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3440987) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 963875879145439267) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315480589) (lf 95668115193886) (lf 7315480589) (lf 7315480589)) (node (lf 128108474212521) (lf 7969930265536739541004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 783705504496336912) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664227982) (lf 92368640737296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352197) (lf 7895990184446622285868) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171728) (lf 135251071254566) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147990677) (lf 10469531676) (lf 12147990677) (lf 12147990677)) (node (lf 1564861) (lf 92369177608216) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 8855337974269622157364) (lf 15101272265) (lf 15101272265)) (node (lf 1711436585663037532) (lf 7674728331454972461094) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 9076770970644182138950) (lf 2483200005)) (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 8264925057125391384604) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 7305793433487435923464) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 828755251310133384) (lf 1135017068199903304) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027382927) (lf 117658348077086) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 1080971122617221136) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8855220860888101011472) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679371776148) (lf 138550008840236) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986896979) (lf 129754720993336) (lf 7986896979) (lf 7986896979))) (node (node (lf 118208171532423) (lf 1134996726765027356) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 95667712540696) (lf 8389107757) (lf 8389107757)) (node (lf 122060556353738) (lf 123159664394326) (lf 122060556353738) (lf 122060556353738)) (node (lf 16980517057) (lf 118760409858116) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 8781713156148537688168) (lf 2617319431)) (node (lf 99517145063557) (lf 963869282075574307) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 7896071240443822080028) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 9002947931467330224136) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 5829855753602429288464) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 6420241649148895789096) (lf 1712209) (lf 1712209)) (node (lf 132507057823917) (lf 8707800032884510294036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114358941221000) (lf 878297595049787416) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 8855301925681393827856) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 7896017207143898185774) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 118761215164496) (lf 16443662517) (lf 16443662517))) (node (node (lf 48932092846101) (lf 900827138461597726) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228243487) (lf 117657945423896) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 9298122893429356281928) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 134154378182736) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 127004935774343) (lf 14362001475) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 92369580261406) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 3408255) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 85771570872336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948497) (lf 117659019165736) (lf 16174948497) (lf 16174948497)) (node (lf 7449927727) (lf 1343524) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465157) (lf 1134990677303123992) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825541145) (lf 8264843990133075312664) (lf 3825541145) (lf 3825541145)) (node (lf 53332287348809) (lf 8855401021365870575662) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913385) (lf 7969741127546529169444) (lf 7986913385) (lf 7986913385))) (node (node (lf 972861642219094152) (lf 13087604776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304824) (lf 6198817663272125448220) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 90169080578056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 8707800052675719594040) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 8560262135479863541828) (lf 1335435)) (node (lf 1288081174635470870) (lf 963877534184423468) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027736550504384708614) (lf 94568469331996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786378440712) (lf 1008911880586788928) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315431437) (lf 8264925058224903012382) (lf 7315431437) (lf 7315431437)) (node (lf 8855486620552901755048) (lf 1163278) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745239183) (lf 9663963152) (lf 11745239183) (lf 11745239183)) (node (lf 7717953587) (lf 6420241635954756255760) (lf 7717953587) (lf 7717953587)) (node (lf 14161584277) (lf 98967589650476) (lf 14161584277) (lf 14161584277)) (node (lf 16175194349) (lf 1704016) (lf 16175194349) (lf 16175194349))) (node (node (lf 17044108140563) (lf 864776894858919964) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564843) (lf 8855193843688383250456) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 9298122882434240004148) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088509751603462204) (lf 8560262118987189125158) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 8707836094666878156880) (lf 10000343173)) (node (lf 1351717) (lf 1080959579020197934) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 7379508363183486566428) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3211631) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962452104) (lf 1080981565829988419) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16040681671) (lf 7379562407478526738462) (lf 16040681671) (lf 16040681671)) (node (lf 7584194661) (lf 8707908115977032499214) (lf 7584194661) (lf 7584194661))) (node (node (lf 10035389073414974177288) (lf 734172511369134104) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 7379508356586416799760) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854576788) (lf 8855301941074556616748) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880275) (lf 114362363281476) (lf 16577880275) (lf 16577880275))) (node (node (lf 963853893275631750) (lf 878296495940796446) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559197) (lf 8264925054926368129048) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 138553498501216) (lf 6510321693) (lf 6510321693)) (node (lf 16913400000) (lf 134153572876356) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 2617434119) (lf 2617434119)) (node (lf 6641602578041397330052) (lf 1080962877555081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135754527527676485861384) (lf 7896107269240841109532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 9076770936559321677832) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946263557) (lf 3539321) (lf 1946263557) (lf 1946263557)) (node (lf 11068532857727317475340) (lf 6641512492847125954576) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7584096337) (lf 8855211866882985787432) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007368016167084) (lf 108861718052886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3422740499) (lf 10939990040) (lf 3422740499) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 8855446040869469945872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 109962840309806) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547829) (lf 134154378182736) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573028832560988168) (lf 1080953531370700830) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575583) (lf 7379562404179991855128) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 9298240000213807661152) (lf 778271) (lf 778271)) (node (lf 3178761) (lf 130856380121176) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 13745036271621) (lf 13745036271621)) (node (lf 8486285992611741450374) (lf 15033172035) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 8855193846986918133790) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161895) (lf 134149814779916) (lf 7584161895) (lf 7584161895))) (node (node (lf 17043571204107) (lf 3539327) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810447) (lf 8855139796094808195088) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353681) (lf 8265006128515753967656) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 114360215797796) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 878288799225069596) (lf 10268876947) (lf 10268876947)) (node (lf 106115288604825) (lf 6346391613663047041048) (lf 106115288604825) (lf 106115288604825)) (node (lf 48934106505241) (lf 9298239972726016966702) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986815033) (lf 127554355527716) (lf 7986815033) (lf 7986815033))) (node (node (lf 972878684850651272) (lf 1008913530189774888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 614467) (lf 86871887822876) (lf 614467) (lf 614467)) (node (lf 15101321425) (lf 107761266884616) (lf 15101321425) (lf 15101321425)) (node (lf 3211543) (lf 9002983986652628320312) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7969930297422576746566) (lf 7158066364012550996100)) (node (lf 122056462221454) (lf 1080971124496269356) (lf 122056462221454) (lf 122056462221454)) (node (lf 118210990497927) (lf 8264916049926136627228) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 114358336749576) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 1135012667535679552) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285802479628) (lf 7084360459103108497438) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449976939) (lf 118756785979406) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 864780748316999696) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308920467) (lf 7379472327789397770256) (lf 16308920467) (lf 16308920467)) (node (lf 14832836757) (lf 8264952087519248678956) (lf 14832836757) (lf 14832836757)) (node (lf 16175177961) (lf 1949806) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256524826167014998022) (lf 900827138327379996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362575925) (lf 94568200896536) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 117660629778496) (lf 778315) (lf 778315)) (node (lf 1139544861982818492) (lf 114361557975096) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 9003074071839315427408) (lf 11074117765)) (node (lf 29140078338053) (lf 1135014320159031342) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729796874309) (lf 9297969746852769595420) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7969885227341442498568) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040648847) (lf 9298023791147809767454) (lf 16040648847) (lf 16040648847)) (node (lf 7584194605) (lf 107762072190996) (lf 7584194605) (lf 7584194605))) (node (node (lf 79724190736521) (lf 878288798956634136) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 105562780467216) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 8265105209906579554348) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 134153572876356) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 810734798842003486) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091061) (lf 7084360455804573614104) (lf 16980091061) (lf 16980091061)) (node (lf 1843421) (lf 8855337980866691924032) (lf 1843421) (lf 1843421)) (node (lf 138554573062336) (lf 127556637229126) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 8265105201110486532124) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 7895891089861657165840) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 7895990182247599030312) (lf 53331750363153) (lf 53331750363153)) (node (lf 1135039063399366828) (lf 129752439291926) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 14161191059) (lf 900803493190197272) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 6198808653873847435288) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 138550143057966) (lf 135804116066455) (lf 135804116066455)) (node (lf 974951) (lf 134154915053656) (lf 974951) (lf 974951))) (node (node (lf 101715094462601) (lf 1134993975838007326) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702584) (lf 7896107267041817853976) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827031) (lf 78074452492296) (lf 1827031) (lf 1827031)) (node (lf 3162383) (lf 130857453863016) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3277139) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 16912449571) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 94568603549726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161833) (lf 101164465455116) (lf 7584161833) (lf 7584161833))) (node (node (lf 25840603750411) (lf 702640711203520528) (lf 25840603750411) (lf 25840603750411)) (node (lf 96218744414351) (lf 6420178585559972954128) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151123) (lf 9298122875837170237480) (lf 5839151123) (lf 5839151123)) (node (lf 16040911023) (lf 1359910) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657349) (lf 878296495806578716) (lf 86321931657349) (lf 86321931657349)) (node (lf 105565532782744) (lf 7084261376612771282968) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510288921) (lf 123157382692916) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 8707908128071660404772) (lf 7852466233) (lf 7852466233))) (node (node (lf 1279072875734867988) (lf 783720904101576748) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1663171) (lf 8264852999531353325596) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 127552476479496) (lf 15101272273) (lf 15101272273)) (node (lf 3424537) (lf 9003074058645175894072) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p38105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19748ab51d787e6475a8eec1170299476e4038812a3b30b241cd51d78052101a8eac2290cb6099a8e9c2290cba099a32cc85110d6400220ac3f50cb214ec20a51d18a0615aa8e7c667218e15a630b87008a9f153c2a585ae8acf159c2d48568a39b161c29351cb8e66190c31047db912e1f6a8e4c1e100be02c28e3c66d00c610928e2c035027e1daa8e1c6370d3120a641487e3919a1f8a8e0c553084946fe0038003036106ce00181b28ff322ec3fc51bd89da44ea1acc24f03220d561ac839106a946ee2e783d30f4e46e68398216a36f177c20c8560a36b16fc8d9c5d90c0143be03790eea36306a42f08564a35f060c2e38530a35b11ac31c8692a35706e46c683af1a3106e61d2839f0742348a0dac1b9001e06d28d4d1a923563bec1458f2ca3570a3c1488ef0a35337fc6fa828d1bdd469e117803f04ad46961e585d10b39468e1b7836b177d46860ad81928dbf16fc2c786008db71b7c30386daa33f16e406991350d8a0b648cec8e51077231441d519b8996130c0608126907b23a484f885f10794666323825ea32f171c10545178a2e16ba8cac6a10e01464e05c80e8a3231ccc3ac518f8e66190c3ac518d871e462e2ee8222a313046c00f51878b7e180213dc3d904f546160ad81b2a3071814843c6070e0122d684382fc8487214445a402d844e00b41688242a303171c107517f831e0d4a8bec0b9024d45ee2ef85ae8ed702e407647678ece18443b551799f963f343828fc8a14b42942d7517782f645aa8bac2310cde09ea8b9c3d521f545c62d185a7098545be2df913aa2db178c110516b8b8e08328b4c2eb05e60b0c07550f387b243ca8b3c3d50e0144962ee86009f5302e407548659f524492209c2330586007a044c65900a2104c4328088a2af01448ab516587aa0fba8b1c11102994586282873ca09b004431050018cba104e1fa84129ff340043be877b1ff1400680087812099457e31882470e922084465c8bb119545763b987711fe5456e118866b0c4145662ed84c4a2af0fd4209808510cb219446c87d6a2ab0b0418351538e7616ba8a8c7990da9453e32f8694a29b0db46ce514b87920f82469c8e30f0e1f3e3e788d2a29316d43c7514791b221928a2ceef1e360a0c77f5143844e090a8a0c05f015944fe28885aea27b08c43358621002609e289dc5db0c0103ce16080bf024d03be077800501e516762ce85eaa23f0f2488f51398ea21d2c31051378ec21e8a89ac3af0d8a1e52899c5ed0b3b0f94251c8a11146216a24ec49d0b3a128a898c5b90d7641fa40ad0e7102902d611780390c8a0d1c153825c816702d400180b28f8f12bc2b147c580021f1c3e2512f817a03b2896c5ed22571ea4894d0711131449e44e87ff91aa1ffa892cfd31f461de47f04fa99f523e843bb8fda9f531e043ba8fa8a24718ac12145278a06159228ac5150a4e16ba890c66504f1447e1d283e4a23b056c0db455985820ba2255c4a5095615642d7511b903e22ca88cc647008e103a431c89710c5207e46d881ea22f05741cd50e981a2034c6104811a1d2204288ac24b003d1f5640d85ed0faa2292881d1031021444e370830ca22319bc13c510f846209ea886c1610361442e0ad81b0a213170c8315107824a0c32882c3c107d1440e4768898a20306340bd801ea1ff05dc0c3801ea1fb185c3ac50fb85820c321f4c5c707d143e687585eca1ef0ddc85e50f59e2e3a5c2578f14a1e7178c0928222a1e308c4338827a8fe722ec3f9486191b62182877c67104f1220e4768882a1db201c44d483791c220da875c8df113543a647688dc9113228c44450e78f9e221a872c3b7041d438e4318897104543861da90b4a1bb172486e50df8582429a86ec3c5041d35861e683d11ac1436e3a283ab0f25436633f82391eed435e475870ea1ab0b0418450d38cc21a4a868c6370eb2184434950cf8c0a1d9234ec69d0ef61df4795469d9e5a1dfc7ac469b8d36181434e4f319e623d7c3c08f66a19b0c4c19850cb8fa6239a864c0c50d5e42d2863c6670ec9431638888eb91d623b445e50c380f237ca461c3d319591f463e888c2a13b0eb484e50c1a0e2237285fc8ef11be42c285ec3b507dd42c61d490b0a1770ddc1f750b986e641aa85bc233046a0e6a85ac2c105dd42ce3b8876f1eb142c62de87450f2542be3e887ed027142b642a880791c2201a855d09707c142a61bd8f10a14f09241dd82e8a14b058c110484991c22122851c3ff080216ba850c335213541f683e8712a13f1af416c509d8b7a1af43ca509b85820eec1cd50998b7a07fa84bc8df10a942561de81810419424e1e48d56a12316f43c9508f831207da846c81d104b2364412508ba0ca0f9a844c0fd1d2d229e47b83e110bb1f5442e47c38f86229c30150878f5223cc420c8c51081421617e88bd107f23b441f508382b6007a840c5030a6141fe387879520fb22fc46fc8e111bd41ee1e583e520f3086483bc85320eb23b4408507391ea20664518818a0e323b4475506f818a0bba836c37120d70ecc1f7506987760baa833c3e520cb23ac4768852a0c70f04107506187460f94067885b101b08043e9c7d31019417e06782010272417640388e10fd5416e1e285c907d3060c10643e787d20e0c1f350598b6e0e8c0ff50578ba20f2c10b45f1815207da2f7c5f10b3217ba82ac48b0985) (ReplayFast.packedGroup 6 0x4b0e961849aa58f044c8c552c582260c32961c8771015222644488f490e321c447352c18c8a096295fc8e510ee127a95ec0e5041d4aee31f92b985d24ade16286d4a56b14c4959c52d2563011479852af8c7a1d64956c6170da94aae02182569dcb18ec12c4e118b8643926f6c5c3041d37ae3f6881680b33b946f6805b00b237aa6f6cee51c22015c6f64ee5809a013c0288ee4a30b076c8c252a98c76467e01c825a88cf119c8cf44cb8c72132a841c06521054a9e0ad8564a54b0574190430580ce0c12951c63b0d29021e0148086a54300fc12d471b8e3646b294fc5e104454a76001825ca5371cd4190529980d6479a94bc3210c120972042c64f0876009c3158084a52b0b2c1cd46a98d520b2a326c29b21dd090e011864d02621c24042c24301094a4e252854d8a9a15242d7426585f20992948c4a9096616ba947c63908d647d2946c49f251721dc43f4537853e14da25ec4b909794a261a2825c90c30cb443052878c6e1a4a430c63104891f660ad8220810f021c43087d8a50b19c413b528380c202c2940c1e1228149fe254917aa39311e401c82ab239149f6322825c9167497c459527b8c0a096a93cc3bb216949de0c49080a4eb06940b2527387aa41b28bdc50322f549c62d48600a4df00cc3198860a4db141c0b248d58cbe2352871c03905d9101e319914321c6101a323c64704b949ae1da83ef072e0bba934c03b08da02ba933c64704b5499602f81df0155498e01c8256a4c3177c2b0525f903e0912132c6510512099292ec5e50f790c16182866b221d480e28f9202a49f1a94927525b8bd64966423889aa4af0b2431052558b5216b426452538c1e1b52928c6a9249f02ec165524d87ae231238ac65f0c6a1c5434a524b900e4162924c5db0dbd491e2df852e95bf15fc2b88adea48b05f40b252439b4e066c65647c98f92040a920c03b081d48fe3308698a47b0edc106523b899248e605e80eaa46f0c6c0b248d58e321a4a3f1c8d51ee51f263f187c8a46b103c3218530a467177410f51d3816e1f128e5c605081d467e03188b0a2bf00ec89b515d8bc6087a82fc05f036d18a600381b68063417c3148031116621864308406a26f18e420751238ae215fc5ef509f891a132282fc6290d0520a63348424820b0994414810490d721ac8004f318c7e103a476c73d0c4123862d485ad0989236e06d801e8417170c105486b90d620b413248d98e321a6a46acf77050e3db2466c7f3000123162f18222917719c421248b18cc61092265c3fb099522be3378764915b089c8af48ab875a417a451c3af233d22861d7909e8d3b1a74798489787f6472a44ac05b23a5224e3b7915c9123089c891485f8ba644da123c227048d0916113824484d308a413442658452099220bc3f5082d206e42f881a901f217c407480390be200a3f7c85f0fdd213e451884e90f3228c4504871914621e2428c8a310e1200645188009067214441947e790a21f9a3e6c8970f9921a644b886890ef231443b486f918a21ba418c8c510611fb646287ec90db2354436484b91aa212a417c8d5105d211e4708846871b23841c6487591c221d243ec8ed10f9210e45d88428f9722ec3e542bf919a0afa18cc8db06311f0646c87c08c0722c4301488d915e180a445c8ad0c05220645586028b4322542d0487f9122168243ec88b0b41213e44985a0908f22342d0450191021402422c87d0a01210e43f8500871b213c1c6431990860c62419c84706311f2e4228318857f20cc15f40018f9600023e4c7c900011f063e080008f9b1f3400052318b8644928dac5832369471e1fe91c684f708c413d5199845e4662016c62f0059400602d9000a45f0f5485e42cb84660b2a13bc23104ed09d6118827484bf08bc12f425d845e097212cc22f04b1096e117825a84e708c4139442587fa1092190c2350641095e1178256a1230ec4848440f87f6103a916c06b222122de33688b6a1e301bc878511987f64462915c01f0c2609da914c5030ac1489e0d1801ea44b18f48a842f3891a16ba176c2ed07260bca911c5a70991488637d8726a43f02dc081446588ca0ff42a891c6a43b1a8436a521b807611ea90cc5a30b4e131290bc63f23e94856150827980c208c43358278905b214441652138cce1d8a908c6a120a944b62e7912ca41f16b42b5520d846219bc13a511184624442294d0ad07bd145e2948516a41708a417c8264880f0fcc20342678452099a904c06b22e9481e08e801e911f150c443c5a1110e23544475205817a16ba3eec6a30b5d090e3ee82430d0547fe0a981c3034147b60f291fe8abb15748f651c180da4702901c5130b5d12f625e85ae916f0ff4036855f084922a63788603116e236c45444cb808a103a263c4c70b56132a3efc8d90fbd22e646688b8a403079c8ffc03701612136476884d0719479633191e48ff721443fd512183ce00dc056465980b619648e950ef846243ba29bc231224114ce29985a50a6d196632c882ca3fb198434a51fb8b5a16ac2b051f987260c1a3fac8d90fe947de2d68560a3eb0fec020840e86870d0c19b839aa3e71ce43b251f18e720e6a8f7d16d22f9470633183fd08c647028f2c63923c947b62ab85aea3d717048de51e991b622a430151e7846209e222ec66308ba18e434c51e588ba1a4a8f1c1dd22394786062814ea3bf)) (q (ReplayFast.packedGroup 6 0x4aa615592a8a2bf11c48af48bb80de22ea8ccc047233152561e9907520e25252a4bc3d727b952562eb947f042e1d6c0ca8564a92709b486a54918b66135c2f653f98b764fe2a47c5bb07c642b49fc548d8b6e0ea42bf85eb21da4fb2a45d119242e0ba2a44c20f290f4fac0765485841a083c05c9100a9070634108548191d2217488f547f87a61e9a981c3b10b7a201c46f81ff26064242a3ec3bf03121d541a9547b8ba60f343b0939928d551e61d083dea89716eca25547787b2049411245578cda155c21254758b9e17aa999c3c1266551ce072937aa8e309b437c90d4a8df22642f5546d8b9a16dc2f5546b86da0f9aa34c2191bd604eaa33c3bd07d1233605b802b119951962ea819b042d518e08a8146a8c317442f6912d11321b8483a917301ea0862a2fc5e328bb0454111545b8bd6516689487a6a8af0e641c8824905d54be6184830d01724be2a2ac3bb25ba0d42a29c5bd0401514626d8138a89f019c8ba544d8faa0862a25c0d1040109ee13d8220a537057494d542b88c250aaa24c05f02b6076c0db54478aa21d9aa22c04101e1510e1978244a8830ddc157543f815a02bc0f582b090d7016c435543d806618cc8a1504d80264132435c65d10d5446e88d8890a87700fc07850f9a1f21e52a1bc03f286d506e31a941aa873010c29954378c820b9c12d54358f3214d2a19c75506ad50c606c8b18a85f42348a1542d807e0baaa15c143006a02baa14c03d01e1509e2eb8218a84b18941448682a84716f41d88794a84341dc1f1528580de4a12a0fc83b10b123364668170a83b0ff4261541b8e3e1a52975caf301b22c7a8abc5d725d543f687e86d68cab19548ab54198c6a1b643078692869b010c1a6541781b22c5a042c587084901460288084a82b01148d0515b8d42456aa09c4e9029d50461fd83fd0901503e12982e888d311a4207540d8f3214b2a05c60f0db950260688c1aa80f00ec01b852e8e37197c38d54058ba24f2aa01c3fd099950062748692a7ff029c348847ea7fb0f2c1f14031888e00c29fdc19b04294fe606c8200a7ef06241ba81f2a7eb10041fe8562a7e718fc31e852c8d4f1a9c2d753f1846608c418353ef8b8e03042d753ed8b6e4b929f5d0dd007a4e6a9f4c1ad035e007a9f3c5cf0b6e211a9cec5030b0a14ba1a6c34d27394f96163830ca7c71b3436386208ea71d343a98620a7c301e409e53df8bc206a410f53dd8bc206a411053db8b6e4efa9ecc5b7277e4f5e87685eaa7ab16dc9df93d3a1da17b29e8c5ef02724f3e3f788a4a79b01f409e45ab8b5a16ac2b253cb84320b7688185ea85af0b741c282d6a793161c9d353c7a0e241d41e9938104321b849e2c0f509994f0e2ef920f09994f0628185df083216148db856323771d6c0ca91baa77f0eb40678200a77b0f5c3de53bba01e392c2179020a6bb184c30a935ca773044421184c6a76f02340a6539b8b924e6a9dac3a126cd3dc67058f7f05123dc29d9c0a3029d4ec6034856aa73b191412f430f8b924e72185c30f072e0c2a9d7c0c5275b060c8cb537b877a4dea97ac1170df60c3289ac5b325ea44d29d5c4eb0f6d4ea61b08d7aa74f060c29753a5835607d29d1c85d0b414e8627b87b6a73f170c84a539d83024e6e1e2820c87c30f849ccd0650f4d4e5e2da90daa72b0aec45153938a1605929c8c3d521754e3e01b80aea71b0edc1f4538b80ce09ca9c4c7450f0d4e1e87784c6a70b13b48da53838dd64e061e985d70f514dfe3e88712a6fb1234061537b830208229bcc4d721ad4dde320825aa607059c981537587aa42e22b4c6110ad14dce2dc8794a6e309ac1be536f80d6442a9b6c7392549444e07a9112a6d701ac139516b876e45aa333c6670e014da612c86450c821e7a9b3c2bb05b14d962dc9134a6c713bc0a6535f89de4d7a9b0c38706654d7e37d811709914d768bb801ea68312349a0535b8f9a22329acc6cf0d9218829abc097029d4d561e693298ba64ca29a9c76126a30f343d352f1a1ae1c3c2cf92f1117d4d3e3759130a69b092418d834ea6470f04072820902e605fc04580a308264c8a9a1c0e326854d2e1ae83e0a69309241a753478cca1a4a9a2c6eb0f514d0e06e801ea683042c061533f84920aba427c84f11cd4cf68558792a677425c3ca533990e2126299bc1890a614cce2e19332a66b16fc8de5333a212083401e80df02e6007a998c643081d4cbe3358274a65b176c2758600a64f0f04993532b85023e32994c7610f4d4c9e2e192bca6470394991532591ba436a991c20905de0ba40bf931ea6430bbc174931f8c82097298ec67f0e254c6e1bb809103e94c661d885bd0d5e1e5298bc24926264c563cc82eaa62709241a853118fa21c42987c5030ac54c36277814ea617039486e5309a1b630da983c4210c414c160c493038e7e0d4a980c5910c014bfe2c5913aa5fb16fc97dc59123794be6033801ea5ef1bac86b52ad8c124ab297ac8e710f2179a979c11722e5435e86b87a8a5e321d424f52ef87a20f4c64952c787b24b1a976c5710bdd4bae1e987a725d341cc10c52e786ee43ba972c16d03fd4b8e0cd8db0a5c3237c86d52df86ae4b761cc82eaa5b70fbc1cb82eaa5b3167c24f52d7831e0832633c6c518cd4b568608792a5a71e1c968c7cf11e14b3e42788f4a59b170c91e52cb8b5214b2964c32705b5) (q (ReplayFast.packedGroup 6 0x12d41fa8f1f0d3e031c03c8bd0818f30343a080c726b523b6129822f0776552c1cd82c308264fa40b1876711d947beadf837114f20eec1b98db7025208d41cc831d06360cdc19c833505d60ba48f7952129b547be8f7821ca9b729e40db85e1044602e400f804129b6181430784210daa1c7c38b86730aaa14caa6dd41b26b24514a6d8c0caba300d405555cfa31208723c7c8110f1d398e6ef8e6302623aa2ae6c5a30b4e1332148c26104ea4e2c3328d5b19e20a44ae5c0fd196154de6ef8ddb025a387a148cddf2a6e0a4475655c980be06c2ae3c6870c415716079917d05dd570e20c85df098557061cc82e8ab7f568c1dd83ef1b4156f601a80acaaeb177caba55bb80ba02bcadcc005024d3bb67768d5a9e1746fc02f80aa9ddb36d4ad38cb085173c2c14582851dd93c2e6f8827f1bdd0a1e7858287050a37fa785cf0b052237c2adbc3d1265155563048694a9b70ec40fc94db21965552abbc5e3044255dc11155a7879e569aadac03505d11fbe3f788c88f571d6c3d555b3873656c603280f2a0e70b0418390d501ea1b848399426a8ab0954a2a55af87ae0fba13cc30d04f20c1aad6c06123cd56ae139938b00d60872a90c0df2a4156a615b82b100c245d2ad3c6eb29c641ce8399380ab4b0db478855a387ba1ee2ad0c31306ad567e2e99344ab3b0b04883c3d9220d566e07382e8ab330dfc78855978266565606294c58b8e5312ac6d32f2b19564e2dc84950f294836906932f21e209cc9c5806b278556464708562ab1f4834878827300d6159aac6d0f12716131aac5c39906ad56261d28792aa5b54b4ac3c18127361ee2883c6fb220d55fe3ad947eaa5b54b4ac383cd2afe0f92ac3c3a30742307aac2c3950636560e8c48222aa5b54b41ad83e72aff2154403957eab0317143cf552d831254b298ad31506a955fe62383a32a5554b63dc83bf2a5a09241a787bd0da2515aabec39528f955ee2738484a95b0eeca56834eaaf30924176557783464622164c2c90d594f3626a93ccaaeb53ec2b153b5a83e4ed2ab9c41908f955c6a8c944aaadf033c733556d849e0d52ab5c8072ac9558e2e283bf2ac555a633f8f1aaa5b54b47885567830a0d3aab2c3a32895558e3aa879e98eb338407e8c74aac3017403281eeaabf078c11054af9b6a52bc623555d8832131aaadc23706a955661b583e6aaaf08d4a7f5555a6e63402889d3812226509aaa9c0f5061955460d494769fd7125c7f5554fa196514aaa6c8df100e16f4a298795018a1abc93c554b858a0e6aa71c5d729c5489e0d39226a15f42bc40b55499a2252cc617552faa5e34aaaa3c1a324d946260909188aa8b092415851af8b0e140c8d7554380fa1a0414c55418b7a1e52a9fc3cf0431481e0919206aa7b0c6c84d553b8b7a0ec4a9a81fe823f15b40fa4119823e0462a9cc253030a0d52a9bcea727163e0aa9ad0cb212154ce41d880aaa6306241a7552fa966311aa96c36b19e154aea258c46aa53512c617552784a63ea2a92d17d00061daaa91d055098e046c165552181ce007aa8fc1790316007aa53c691294d54761b68bd0aa371cfc3c35519a15a0f92a8bd07707c954561e5836d28425192a89c35524ce14caa88cba706da39a28bfc3bd22fd543e0c48354aa1b4fa4110550b86da2eda92bc3990726495aa84c39907260d4208cc119003d541e0ba801ea8070ffca0150a5844242940db550597a236bc0cd8cb0aa070c7439e4ac386a20d4c021825a9003200442d4ac195822b0c31055018776063c2e3821105ce0d52356c48b0d5953fe18d801ea6234c4442c54fd875e16f4a5990cb0f2953ee2d684c2a9ef0c24a7b830ca9eb0834a7a820ea4af42dc92b839aa9f30f2c658511180ce4442a7bc06723cd53d601e80eca9e7083c106803d0ed553c685683e6a9df0dfc12482b2a9db399c78b812d1d2d53ae079917d214d53a60988e66a9cf0c741cd54e587f60ff423d54e381fa0862476c22f068e095447654e18c1218143b454dfa95a0d5aa6ec39b216e0b14310541d87fe5072a64c3bb2991536ea258c0ca9b3095417654d7831e52d2a6ac015036d534e6f98eff29a3018413950a185820eec85082e8a99f141429a54cd817e0b2aa65c25305d9532617594c7866a0e6aa62c18f042152162e39484a987141429654c182ce1cfc29953a78b264e9aa5fc807289552f61d29365114623a41c4885d07c952ee41d93b4a9730924a2b834ea96f0db41f152d7877a4b5aa5ac3bb0492515c1ab507d8d76136c83e93738d764dcaa59c5bd277d52c6933825b00721212a57d09d0b7a432c9df54ad87320bc2a55c6f30dee1882a54c3bd0419529e05494a584920adaa51c5df0991528616082eaa7c3034c9f0549f8832159a37ac6f50df2188297bc3d125ed4c8ea3993228487113412154258ca250929a2c3d12689510e3189442a793140c9e4549d821e4eda9fdc5d527f54b961d492e4a6270eec9894051851e0142132c04f04c9101e0198406a93705840db51238af6448a422c3f91089210e1fc88428a030fe42804833845a20ca3e5c22d0f950c661168318857f08ac15f5499875a4fe2a3fc5d728fd514e1d89452a857018ca15536f83ba4dba8c2c05f23094af61e092bca5af171c96b4ff987ae462a7fbcff90ede1ddc3ba8ff6a8ef178ca3b529b867e4a6a933c04724cd) (ReplayFast.packedGroup 6 0x34c0688c1e826704cc1d987b8826704cc3dc40bf817e1aa2099c0c703f60dcc1b8813300e620d2099d5110266031c0fd837306e22dbc2d18e6706460f5c9ad8273044204a46f980b324ca109c0038021007200ec0db841901a6091a5b7ce67041e2fac5d380cf16de01e46064beb87ae04a46f980b322da499402f8007006e00ec9ce81b68267031c09980d31a5520d66f994db174e20d49ca8ce0906b20d45f5552daba200d400680e8974f2e9c03c8cd4aa532f4403c8cf0aa23031c09492d701dd04ce0fd837306e2356c5e881331961398ea9b8e63025604bc74053b5a76a3ddaa85c3bd2b294dfe28185350a62161490b53079112150a950c50b0b5d45fe2f190a32b053dde1d083e49ddb1d548bf4e778992131c24593069ae74304adb4d038c8a4a841a74645869e19141a94c878db63c72628c75b0ad530be2f1958497ff01b40db41fba5ae07ea561c3510c822b0a41ac0791a050c4e15882b700c2443a099c0fd07a23bb467887e900f204ca0fdc1fb06263144a9695a516dd0c4e0fd8c2f106a0efc3d78c652b4e56bc5ff41fb86263ddc41a8c87077e07eca884c8786263594a96950b1e210c4e41a83bf1eee35cc64381fb875a033c15d81fb06265522643d5f51ae6031c6a288352b4e321c1df95ae9ae7031c68895f51ae63ddc06786bf075a04a407795291cee39a426d880b0efa4dfaafbc8f510325192afac7af106957bea9982d8aadb0614ab64835988e20d4af5c3a32ab652fc42a555b879a0f9241ac8351b4152ce03281b0906b52cc6db41fb875a201441a81fb2ab60b4aaa4c3ad06a20d4c11b81672bdd52ceaa483b31eee0ec4af580cf057652cc402880b10760b4c11b835106270c4c1e8884cabe705f41a955f185760b4aaf7d5d903f5556e0b3955aaa93031c6ba8d112a9257b640788e926c957ae0638d2a9eef1d547bb55118252031c0778d352a5a0344a8855e9a12e0f92af3d17d0006464aaf2c81d104a099a7bbcf770f71578e84b9090abc30f5c11144e189c204f2aefc67d0e2557763ab874f295541ae1eb906a9eef1d547bb55db81ea23127bbc3b32b5e3ddaa9ac7d311e954bea9a94b29eef54bc0638f76abb354cc169552f8e7e031ca9754af87ae42e27c6d4af1a550a361468f8cab97203cae5552f9aea30bca9a9548a52b030424592949eef36dca978cb1100a0f44776d07529c50a1e1438df51e020a2479640c79dda031c7bb95bf8da21ef29e2c8750fda127c09c8487278956aeabc803d22d14bc626d83d10dd64bc2995d17d00063ea21a4c5c927360d243cf4f77818e0eec3aa95809edb069c8ae4e079c0e3ddc9958e229c0f381c144828f1ed9568e3428726aa4343cc65d513d80ba0184183509b8dfe479c183433d87320cf41754eed8776031c776837107de0dc41dd8395072e4c5a776ccf1018e3bb4a9083d50582532436586d30f5e426c38a831d2b46453c89e9144ab473bb4a9083d5058242841b98129061245cc03395d129b554866788eed2b460dcc06383bb29b656aca9087990e2a00dcac59596ab573bb4ad1837329b65484129803505d95486776837302524994055916d2a411c561dd83350e29381e70382831c19568e1f58eeda45e3bb2acbc3bb04a656d2aaac12b1cd1553633587009ddb0eecad78eed0f5e031a142c6612aaa1d92063c0c7050a0f543dc552b81be030aa75c3b12895534e37d830aa3731d6c8e650c3a312457263ac76122ad205e1d890988523106c26342858f72031c1f587b5018e0a1487883d7072e0eec094829104920bac38f87170e460adc63a84c68523031c14283d729a20a42142c0c7072e0eec3da828504920bac38f82b0850b031c1eb83c71b6e0eec6ad8cf1196203f4a718813102e201c3f690c3237206041048f111dfe03141428132a37333c41dd8bd100f2565a861cc47076254aa356d3590d5a188263ac05d29d5031ead180c71b412e161e985d723724e02063cb8518ea56fc11880c705820eec8f795ab0c2619aca9e92f905d20d141044b85abb231d41b883732b7e031c1608db7025256ac335827122e6534c07a8cf1218655345c255ab818e31d41b882c12b5653daaecd0f3018d534e1dd95d129a5575e3b08daeaa9b0f4ca1388132a9a311aaeac42d1c7956fe06390d52b571bec3da507387a641caaa6c3b12a99534ea0780aa98eb48bc063d5bf018e1ee4130837306e24e2cad58d5b29a63a5c63a80fd00f22e12063c0c70f71574e26d849eab9723a43cb471585c20e6a063d5bf06e20dcc06387152a43356cae9805d2b963a5a38ac3bb06e20dcc09495d52a420ba417680f31ab623b474b8715228a31d2a90c12922fa5744a9055d586e60dc409482530156574ea6d8cf0aa43536c63a8e96818f031c2f1935aa9b7430c5e8535b8442019411140c7a5ae031a8f7c3bb0316039c10450018156574401b8208818f45b406395bf06e20dcc8008eff1be63bbc1408cf0a0030b341918129016602ac2138007004200ec0db8419048f3bfc7778f131e2a40043198867103e091a063d1ef2b7e29e41dd8253068a0e6c20980c702ca16a411040c7818e2312476ceff1d2e0be478f40c7825256fc1b8837304a602ac1a2834723de29e41dd8db711da192c1cd841305be0b840a880f51dfe37cc75d8f211cce3c74114804f004a04c43168f1721ea)))) (q (q (ReplayFast.packedGroup 6 0x201ca4c56e1a03e40d421d8e48a5bf0eec96f56df82be12f2b6ec03706ad5b6e655836b18dd5b6678e8f1709223c4ab6bc18500915b561d183a1074a308ab41c063007202baafdce972bf63c5aa63c0ef29da4a14a6388ed08ba451458642dd8ba20b7410b54c781de399c78b84931e253e5e1e5907886830d04a634f6f9a4a2cfc9ec8c409c2b499cb4184849c133e5c7048283051e3852704ce0905123dba7cbcf7b1ca60a047cb4b938afe15ec5c9477d9ea23ca43be8f56ada70e641c98356a9d33c5ca748df28487189c12156d18c420c24aaa558ba2d20bb4175803d2b155b3e0d4858d0ac55b3613f8eeead9716d4ac456c98a0645ec2528562ad8f44641a38532a9ff42dca7f839aaa8b0dd4aa256c590f217b2b61d09707cd5b0617c8fd6abd30e94af495889eeb3a0c1688f74ad7f17441e5944ca207440c10c56b587920e8415d96b51eed5af6a108218ad770f3ca0256b9936e4d944f056b7a6ca2c2ab5ac84d10a55ace26c80d327a15ac62b88cb8ad5f13bc072814ead5b15c45d256ab8ba20f2c9e556a98b5a1332765cec91c42072c76556a78e4a1a72b52c8790bdd3b267d08e19039a3b22a6ac00d29a95a8e30e86130ed15a8608a93deabbf134caef569f899216bc2828ba6a15b52648568f76914f0f344539328aca3028c0a6536781b21afc9b3470d8e1a23ca98fc2ef00864c7a843d14f0cbe421aaa0c3b1100e237ca299541018a5942b4ed34521824dcab4dc5c7257951762f183d728b95a662819494ad2f201497253c98b8e4f22b4ac3710641555637495550c4156e602e95b901595a4e320825ead2301ac887568fad0252cab02d60519e15a3696b837aad1742dc8c4559b8496566ab44c5c70a5d2f6e073817f04112f165ed8bc4ad0f399c6f9812b1d2d5a160ef8220acc301f4b305683807202aab40c015001e049aaaad04d0032049a74cc4bf096a11ea742ce992aaa37d273ece7d1bb60a24742416182c259fe39c8320acfb048c185567b847233daa68c27329a201ac0f656798b8a14b2b3bc38f07d14b469688788aa1b1784a865675832a1d6c07a86e10b560c9aa41c5c70782039ca41567380d644328b6c3d722d951a607e9468a9c70f44a71567184723bbab37ce69234e3bc23c8c6bd0f210cce1cf8332acdb03d4193566b8bbe5252b34c6570cb61e92038c42300e1599e1d28794a28718c48a15665a1ba4faca44876b27c9598e28485aeacc3388471184371c39597e2e3917aacbb54b4ade4f6da3123db400f55f789aa04f23c8c7450f2156be23a91208f2f0eac3cb4dd78c0a19041894d4787a657dc99443278bbe56bca5142d5906e0e3419382d49a8b35146a386bf1bad351635d86c51a89596e2c985f0acb30f0c1cd5657849a0ac2b07c3a92c1e512ab2ac16d03263aeab29c67d1ea11ba600b8011024d19de37486770e21594635782ecac9f19d403982b2ac1b0ec4b06473b8e76142c19050c987aa0ed4864564d9afe0d846d052238b46488a39bc7670e6e158aa6dc3cd29b5118623080acac97143439e5649a7ba1d9ab23c3d9024a4fc2b22c31f0735590e00a800701d5590600a80eaa22741d48389112ac7f1414298563d824a45cab1dc39f2c4158e61d183e4ac6f10642415571874655c2b1ac5c50a06161c25e8562ac670eac9b9563186be14a4972562f8496027415b562d845e08c4158562b806a03aab14c6bb25e1589e3028700a1770f5c85d56258b7a580a8dcc1952371588eb0a8852ac430f34180561f90a641c49944bdb86c20d9c5ed561d8d5e1cfc3cf47338e661d923a3c53d042d1d0e3a187470c052f166c4836d17894fe62f1838f04454d9e9b3953327f1582639c960886030d841f140bf860202fab0dc6e10eb61e8a87ecf1d1e4218f487e56138c82584ab0cc6e110bd585e31d825cac2b41d4800561380720972864c2c1219223bc4099112ac2318ec17648119022436ab07c80f11d242c2b01d603216143261d885bd100e237c864511387a6444ab06d4eb21964dcab05c6050eb14326a2990c90f29191e40381fe808f011c3235609800e0c82b03c6370eb158166bf835d1b41580e47387d325c9572e2de83b12b96514a93ec2ef05d600fc93e560188c2158aaffc017001203aaafec40107f614b20fdc03f007a0d3a063c1fb018d57ee0978df2abf30e8416a55f58bc6428aae8d52d0c5203b2ad7c4cd083213e2ac8c3a105b1559e35184ccaa5b003400180ecaa53006400580e8a9a7093cab354278bae0f4c10b500187a6509a7c6c4e70d0a106c23f4d03983e00e41a740c7818e36da099c1811a064dea063c7b925ae564409980c71f1904ce1b88373076604cc06381291a5654a46f9952d2002018402e94d2aa5b54a46f98129188e54b4ab75141a37e4502ad2c49d10e24d92ac8d5910f715476a8e8da0ab2b442c1065591826656161d99164ab07539c310509981da0842466c3b121322334a295549883254de2ef9590aa231b8407a830aa70f4e1c18554db914e1ea2932c2c726f90c2611982310611467628581b08e1b1f44386509b891645ea450c3af0d7a22848ce879099c30ef4a62818f1a05307e1a7864504b50b6e8ce82da97d709b41854ba78dfa1bfc3104b6f8d5201ac1834835807a00fc1aa46a9a1360c32123c71f0ede3c6a099c13303f7031ca8890dd1cce) (q (ReplayFast.packedGroup 6 0x5b42826d2d72e910d2e1a58f1888df19cc1f583730f5e0ecc2f2813125ae1c7cab0963f2e6a44fc99595c522d20bbc0348255068e0d14162917108de165c2818c7088df1a1423794cf209958fe96b9735227e57148b4801300d25b1c12a8335068e0d148b886852c7e5372ab0c0f501de31a4a7495238ada03bc2d992eb16365acc06c846f1cea39bc2488e6a98d303bca748c690436571c7a7421b8af6086a634c6851e322b7c2ef850308324c3c2b0917100ca442c39985309627141c63446738bca04c496b80f50f72558c3aa85c52e821c7c39180ef29d216ccb90856d0ce60624ab0853103de25062818507037519ce2b6834b8af65d1c10dc57f15b904c62f285e302364b5c10d818906e61ee41df95630b8a5d0438f8723214604c42c9848503de102cb85421ba5ae04942f1835b01ea179410d84cf09ce1c8c39284af0952558c3dc83b307d60dc4110938b032a2c4c1a5856d0b2e1554339968b2a46075e2f7889d0ffe250447e8909168201fc0eb568b85da45a401e851d25bd548e12a923e9283478c4a089f300f6075a8f1cdf31e360a2477f4b13a5ae0d2c2b6813a86975b1cb45421b824a178c2f2941d04360eecba087b907d60dc4110938b06962c4c38f91e30b2e154c2aa8673216e4d6494ac31d2ddd478e36783bb024216143b381b723c6526c00d9295247e548a94ac41b0ce52c4e1a585e504365d043dc812506e24e2c2f183eb0442507496b872723824a548b884c30b5a2c4aae3c4d116810d2e2f185e504365d043dc83eb04420dc4a0e92d706961c7cae396c7024a4e2cb45d1452d15592e223900cab8f1b3c1dd81210906106c20c923f036e478ca4d801b2a475bdc1ab434b8776178ca0e812102361c9c94a96ed2d8e130c176916900820d2a94ac3bb0d0a1a2c91f82ed22d20bac01e839925be1d3ca6e523f8776046c1178253066a0d1c9f491892a961d9cb25421b8bc6507496b8121023604942f2821b07661ebc1f58371044248fcae396e90b2e154ca9184c320aa4a5436e94ff068203bc19b863f00915ba62f18221024216140db971923c6526c00384b926ee14741ab55c7a47e086c09283712716178c1f5822107661c9c8e0917109865c642d68585162731c478b8df31dfe3bbc1408b12a47f086c09283712716178c1f587af07665074090811b247e1c7cb7994cd890a5bac20586a529fd48fe10d812506e20fac1d992d70242046c39380ef29d25d142f1941d0a065334b7684c30ac25ba491f54cd8d0a178c2818419236e548ca7387648437178ca0e92d7024a17943dc83bf2ac61c7c36380ef299a53a41bf89190436571c098421b8242046c8c494ff0a0e086c634574981de53a4098974789061064ba2cadf1e315d0e3dc97418da2558a704c0410a6518967048624ae7f1344492573d8802187430987650ac15ceea8f820cae73173c2f657379bfa3d647a78ef9051e2c4ab9ac3bb023a0b0493c82eb007e03aaa9cc3bb04a654e419e834eae671d942b55731818a5cbe1d18200ae535ca480b842f20515cb611982eaae5710b471f57298876111c802555b874a556a312cf4f1bfa3d642268624ae4f20d43b557258ed60822b91c2b50e4e502c88757218b9e17ac44c889b20ea201cb8e571f8742556ab73c57b133d43d687a971ead675264403880f113623a42f7936528131344b7352ebae122b9287ad365189530162f79405113631e49818bee827703bc7338df31e3643d409d843b25d504ee2f7889f0fda30149e8813b2d6601f4a04571fa0022fc2b8ed0012e0153eea7d856a9627134426c8b12ad6f5adc57e54898b92437405c9488ae3718dc31d8350a33b177c0339111241a15842b3812523395c662f1812502420884261949b25295c5e1df8348a84b0f34af448b38b9e17ac452885d11660f342ce8f770746305a459cb3f2d663492312cf591bfa3d6c7848ef90c4a509401388b2ae2b0f54878545b8b9e516c8ab971387a2323a19ec3bb0679523e1d6948eae230efc3a9879eae1f0e5c110570d8b9e516ab85d227043642dab25d64b0c415c261e99404ae0f5b549fe5705a61e48242b056f5832a0b72638c34518e1596e1ba81892cb5571e20596f4aadb0dd4b72824f2ada0adc3ab874f2b8d01466fd8f511e86014477b52758a0e49d2b80d70115f909ee337920904f55b9611796e4ae0744641aa5701a9322b92b7fc0d117e15bf62e887d504295bee9879122adeb06441278048826303bc78d8e671e2e37cc226813125d55ad60fd80f09b9f15ec6e75245990252645fc4cdd990a1b146654c71a2325bd2634c31b248930462da85b718210e1eb7d838718d25aac1e78cdc98d331a463896b518d55beea028c6918e24ed4635519f8c82467a93ac31b24e9502e302940aaddb198c22e86990c1a1d5c29981912dd95be618d817d036a0592b7bc74f26b15bd61a38534ad8f0d14b6356f39e323c6c6f98eff05122e4ab78c75706a15bbe3a79160addb05f400f56eb890a102436e56e98b4e16b43ab86390a595a2e5c98f18a27f001400181268a3b147489f4c05a7a203440698c048697169c2d6852f0a5a06440be834b2d155b9e26c8b54aa0f1d3caf954dd877653727f7c1f703ea05d40dd4feb9fd63fba921c03d2a0d022689181b51e8a3ce47ac8edb1ec237f4216924301115b9611882aeadc7) (ReplayFast.packedGroup 6 0x4824159464d84861794b1f94c70e3a02fc32654c784861794a63963f86e65d0aa63d4c72c7e5acc1b890ef2de55ace12196a98bca5d0aa63d63f048602fc2f284e70e4e1b44a63563f87fa02fc2f287250e321c7c33192232c7e5aa41b983750f72470caee56a98e321c9405f9098ac7f090c1dd871f298a02fc39287192446179434586ad0c2e5c44a63c7b906e64262a08c725282152c6273848328231c6426346258bbe158a121c243211e189299bc5a92d513a1603684248c4b090c05f87030646179474287170e321c74ab187b907660fbcafd8625043637f47a78f59089a2d02312c4832e2a0ad43124e85848602fc2f292d7266e5044267872301de558c3dc85b307660fbc1e38f1904363a142e785ed113241c43bc87a6a82302fc96b93371e32086c0778e62a66f139c26384191e3257ec56f47578a6214bc3ab91f4a45b528c2124e15891a528a121c0bf0e060c8c121837306e248b438b87190e3a1bec99795fb0c4a086c78c46258906106420e8e1515be1892916c24306e60dc405f909909ce1c94b7990ef1e32448c2ef8503261e48b42b05099898e193678c95fb0436106456f424382fa02fc2f287b92ac61d542e2871f0e461c5c36682430c9a3c642d485df266e448a121d2d701de398c2d984c70832426413e837515be50447a78f591eba37f47af8e710096090a84cc4c725ae52c49c394c682fb05f42f180bf0bca4262af9cfb1085e3efa356c621058a1ab284cd7412131441eb949106a567173c1e683a32265441e719972b1ca505f605f85e502fa1c5cab185e3213105f605f85e32bc205f21a2ce231c3610b470e417d817e178c883817d0bca1ee4ab187550b8a1c7c39184c9098e16b41a292b303124fc6b818534a567178c2cb8553043d0d162f184c9091a16b426385c50eaa31c41a280ef21e643c41598e071cc62c3a883c0bf0bc605f432685e5213357843dc464daac61d542e287230e2e13242d692b30c9905f605f85e502f919362d685a70a6105f62f195e109ce178c3dc95630eaa171438b84c9098e16b420c841d02fa14c422d853482fb06240be81b722b90d161df85e328060c3c1a2910706160f649f883990c9a01bca8f8356868b43c41bf82b3068a093c84c55e7875a07faaeec3bf0f3d562eb6288f4a8b351642f655278b9e4d42a67c4971e2548fe24684c4a3ef0e541c78350a0d747dc2664c698b9e0f341d09132983f173c1e691328e6f17bc0ebc4a307cd04c600a800701d902fe09886fb097e1bdc37984c1017e075c38e871725ae0eecae2806518d244fc07a906b265616cc8b4839904aa55548b087370ada533a561c4971cdd075e05f83bb15860f5c1f7813109822b0c1eb8221032a0c141b8837306b602fc38b83bb25ae048437b84bf09761c7438c906b2b16307c2b6968b04aa48fc16f81d729d25cfa60fc3bb298a307ca9395dcab17120c23f85850a364292ab0c7170ce5307eb638c1eaa4f0074b9e81b6aa474e0458154c5845e5cb2835c3bb05d6549c1774c1f8776562a459c5c90f3d02fe09884c10de61bdc25d86fb0e321c5c05f9563116644fc63490f507660fbc1828395056a307c901869c916741ac45950f58bca1ee2634c7570e9e555209dc593090502fe561837107d60dcc1d981310e3a02fc96b84bf0e3203d4a73813a958704c438b88b38bca19ca09dc0ef29d222cc10d95c7027522ce23f83fb08122464a5544b3879a44b2098c4b318d21c8c09892d72e6904c62598c6902621c8cba088b30bca2b0a634c1310bca12ccba087b9245e12cc459813118d21c7ca5292d726564e2ca74904d850e2c3a634c4b3116604c42f2974115871ee496b932b24d512ce45981311586139c2598723095e12a4ab185e50f7256142f295630f720ecc07a95250d920fbc1ca8c6906a61474847968f2df64132634c18924065a3cb7d8f1895874b5c0778ac3116604c407a85e529d216ccac287b92e42558c2b6871f21e92b0e96b88b3298a31a489f81312a460ecc3d783ef072a558460f8ac303121494ba45561856a019cb915523a5ae22ccaf394e90b6631a409880f50bca1ee4b90856d21e953163938c698e3e558c96b88b32bce53a407a952325ae22cc098908f18d1516e2da85b715f14bae1cc94f6a09b4bac2f78899113641d440388df20994bae26c95c6985f0eec975835106aa08d40c88c2ea5d70eec090811b045e094c8c495572be54b761d88d38916704c483588b2a33b001c18d817d183d22ce96b81310bca1ee4ab197410e3e1c8c87a856d0b6603d445950f58eaa5d04b9394e90697423c1a546c9877a5312339d5630f7111be075825325ba07ea098c0f50bca04c496b86730f5e0dcc1b8846f099e139c25987230e4a12bc2d986c90ada165c2f78899113641d440388df209a5cd4b4791d10eb6516a826c5b321ea5c749df900118fd1b26b638f1922462e4c8ce914488df04c42f292d70ce60dcc1b883eb076603d423787270d9215b482685b325d6165c2ef94cf01724cac07590d5237e444487791d0a99f53a4a08d70916054bae2b680f52e122c0ca7480b9265603ac171840b1f1a53da826c1310ce60ecc1b983eb06e211bc364856d25ae03d42d980ef29d22c6c97580d91ccd1b26393904d0d921b3ca0896c72e6e448c5c9914521de4672a08c483282201a420d80f329ce))) (q (ReplayFast.packedGroup 6 0x539c85b8341001601048df862105663e34338866f0112177c8e840898bca165c0444243881202fc27783b328ba0dc41f5814f029a04443398243083615b4204817d017e13bc38c871f298a20d4342868b066a0bac1cc968b0ada4d0ca6e850d2df210648db86250e66442c96f4835a98a15b4ac79123066a182430586050c6e177c3b2934325be142c953441b8ada02fc277814d022e4e2c088814f02fa478c5c9904d090612fc20d89ed0e4e4d0c171964526b1090e3d780bf09de10240a786730b66053408b80f507d651741d98c112e120cd465a95411136090a19ac33505be0e6a339c8350ada10241b880bf09de053c3398719029a042c088945d02fa03c40058041237e4c34ab994e4a61b15b489196ed2ae920d605f84ef029a053c07a80c528ba20d2608cbf72d76309a41ac2430b66226cb84880718fe0c145fb467388120dc405f84ef029a045c9c5810b022203d40a783eb28ba1ebc1d9817d0ce61c9c25f943b228a30449e54673a86e451460886730ada2e4c82694cc881320d4ba0840921e949d608a814c881320d405f92750e320eec38b94c50de61bdc37d817d09de053c8b180dd01c65174a5283bb04ee0a1c986856d2ada2e4c82693432aae1024a838620a61b529413b82870b66053407a8672a4eb02fc41a96af106a5d042f287b9017e20d493a8117022255fc9868687221e4cfa986c0bf106a0eecabf871f298a515493a811102fa4c341f783952b0613bc2b6958f0d0a58fcb45c3fb07fa11f2b1fc3bb2686541c356558f8ada1a6489186130cc619842ef95752686058c2b05583906a55fc38f80bf24ea16cc07a945d2e122fdc2e785eb1136107465a557f817e49d408b80f528ba20d41dd817d09de1c9ca5285b3261a0b9c1f791f727160e54143834f0a5619ccab6c56d090a2e4aa2ac63728a944ae2e7912b0bd555862a98e84a79719cc2b68483172520d605f84ef029e053408593cb25ae558c3cc883501e14f2e9e590f4a9f738cc21f8e52a9cb15c42bf8bcea9a315fcb56545b8afe2dda9e5c0bf24ea042c1d9930d07de0e549e554479d565b047c55445875e1e4aa01c5b50b6e26ca9e5d2d72d6919ce2e78c6f07a64f2a182c3ad040105f62f2817d0e2e0c141b98672a7af0f1c1cd4305860a423a986d30d017d4136a72857b13e50c160be871924ea41341ba830505694d8e078814ea09b05f42f2904d06e65582324c3bf00160024020803f0ea61924ac1504da4ea05f426084bb0e2e17949b18673077642e41ca818920994d8e0be9275017e042c38b84ef0bca19cc1d990b9029e0e5409996b4a5bb4d9460c5285875a4b7293ad363017d48ae12996d6a2c3003400180f0a0df08c49154529a932349212ac529040105f62f2817d0f72095405f84ef029e0c3c0a680b903121d54ba094450a6505d60ba92749fdf41c4adb46459c3e0a047c443878cc253ea12ac0bf09de053408b811501ea053c05c80c50bca05f43dc830f0ada0624ab187550b265d042e286af0e3e1b1c90b80f10a6a002c01f85a90b5a55b42619285228a16cc1c3417d86e605f484742438b9e07ee2d985ea82fb4b5c05f84ef029e053405c83b306e60fbc1ca81fb01e206242c98645069e103c17396d8817f4b5c12a871d0dc2090c2b6817d017e1794afd95610f5e516c2e785eb113241c4a914c7181fa5aea237c79511ce21e4a3a44638796519220ec80728a603141dd82ef07324c0a1a3d30328a60e648374255883a090c2b6817d017e1794a68846f083a090c2b6817d017e0dc41f58255098e1c9c9c3928525ae57ec9eb8b0f0e2a451212ac3b30e4602fc121856d08de179423184e725ae05f426785ef1136201c7f794c5113241c42cb85df2806107463884a5288e1084b458335068e09548b086ac98e30dc48b9920d25ae177c28183b32b9a31c48b49145237e31bcabf91d088df1074121856d02fa02fc2f2846f29a31ee4a9f87272bf61b4496b93d78b662c0cb1f85d127ad11be231841d017e0ecc1f7846f098e5c5414382b529a111be1d983ef072a090c2b680bf0bca133c27387230b2e4b5c2ef85ef1136201c7f7926b08de1234901904d8a3a0d4a231c41d017e118c1ba904d098e57ec9c3928523c62c3a826c46306e6563a7f7c0ef2d0e58fa231c41d048602fc2f28463056a41347f787b8ac7f2c6ca4c8aeea09b107423182b5294a090c0be80bf07660fbc1e397152b9a425407785b30ada06240f681952d0e0b745814463883a02fc23184c72bf643bc826446388c6563e2f287b92a7f1c8cab14463883a02fcac28463098e4a1414394d1abf62c3a231c3b307de0e54ac287af083a090c0be84cf0ada4b5c0c485b329a20a1c2318b0ea133177c2664fef8b0e558c2c98723180b22ec263464d81fa54fa231cc6f0bde226c23180fd079e3012231cc272606357a20ec243017e504423187252bf60d2eae38f16848702fc32682430e321c74afd834a84871934847864d04865acc20e94a52b0a02fc84c84e71e322e4c891958f050d107612183bb0c9a5acc1f78397072a05f405f87250e3e5044b8d82eb0cc6092434c8419083a3fbc84c54b18e4e1b443dc532f87b60e6a326c0bf0c9a52c4a08963f0df65acc1b88373265e5bcab1fc0bf0c9a52c496b817d266e5acc1b98f190436448cb4385df0ac613348df9238a98f) (q (ReplayFast.packedGroup 6 0x57542148f14abab0fec78954cd87fa0feca668f3508663ceaa66c429087e3d1aa60c6130c161a4a9ffc4472ba91cae3958816a7eb57b4a4c53a78b9617b2961ca5529d549e6115822d07193b362de9339284505562ed90a280eb01d4766858f02a93b360e98a78883b029423e41d383a6107444d880711be514c24b9422883b10742de97389d1b13a455a4e0f8b3e17b252ac0d1258527de054848083a710741fd81d31e6d24ae1fe83fb27fd074e03a81d309d224aa0e9c41d11f2074c2de94531016201c43b889b0bda167c24d492b883a23e40e9807501a224ac273892e92570ec42de824326e61aec2cf933891f33a343fec5f70bfa428a0e9ce0f00ea0ff41fd892b09d211f423d88f900e6029405386750ffa23444b381d313ed24ae2de878d0c1618741fd892b14aa031c86d875911ce14cc3e98167102d383e20e80750f1a182c30e8e0f24f213a44958a55018e1d143ac859303f2007400583fb12ce05b40c98ecca4f31074746c3fb1e6d383e1fd85ff1e6d107603a841d1c1e163c53c4ab587fa0ffc2f18ab49c1f10742b685bd1462226ca3a4ab5822a131220ec1550839210e1e683e2883b133c1fd83fd08f6383c348841d2d8223443fe867508fa01cc0fc878d0c16002c30e801913ee210c0e98967014a24ac52a80eb01a2031c3a287591d19074e1b7927902ce205c0e981d9101e06542bc88e9156a42449fa873f0b4657f293cc3fd07f61004299852f0e7e168c3c2878b0eb615e42b08ab49c1f107426783fb07fa11ec23e81f90f1a184c305801d0016187434a80a9014e055449580c70eb2064c2994a559256031c52a49f3892a3cf220ec3fb0b9e27cc20e4aa989ae136455c892f0ae602944b5441d883a16f42f584cf07fa0fec23e8a4d8ae215fc4b284d9014a24a2518c3b1100e237cac99452883b133c1fd88f911de107227fc4d9120d10761ff8401236e586cae1407589fe2aa420e892509b213fc55480750b7a0ff451885ef0bda172c2e885cd139e2a9c98781a90afe2582518c07507f627ce44d88f9900e237ca60441d89fe2aa403a85bd07f61004b6088131136173c2f684cf11f2107429648f987fa486407a81152002273a421c4930922553a395d0cb284513fe03a815587f610042df8155083b14bc1f8c73f02ce54ea0aac3fb0802533203ac3b10ada01d40aa89252896201c44d946d1552098e2fd85f5214505560aa80750b2216fc4b0826311de351cadb89cf258e28c2131c3fb0802201c46f88172122059c39f853482ab01d429c856d2d8a23e42de83fd07e20074009800b00322aa42f5889b100e237c40b945329324244a1181670056031424780cb14261cfc357884709fe165c0de8745149a05c49d3841d24f21fc483781eb03c601643e040758ada5b1447c85bd07e20074009800b07f600645538583155217ac44d880711be205ca2994992122508c0b3802b018a123c0658a130e7e1abc24b86c10d66211c39581551086222c000858712c24b9452693a724f227cc83780b100ea098c70756c58ba62a9c2c185cf1551553eaa79422ad83237c40383fb29834244a6088169dcf3f6c2a08ee68d4b1a84352830cad77181430786d8906b01848f6408182560202341c62b0d050d1641a8344ad6b0ebc35e85b50f295ace1db9484ad5b18f43cc9190ad4b5a947ac8f4f08663d12771c6810cfa31da29ec53d1dae14fc7a6453d8a7a14ec7715235a46a14bab52d6a51ea210dc7a156a5889210c47a3568b87de0ee43da5627899e131a6e8c6a12c4e1b52680cdd11a0219f467c4dd18cfe1a046e850ab876242aca11563f8bca1ed2677c76119dd4a26021928884d308a43948603105a09a28a6d14d1799588e3b08d5894e31d8453855f380c200e414e80aeab1f190c840424389ae1aec121558b8d7e1b145ad5583876e0822abfc65f0cd60aca19dc33b254955b645d84a522f54a761e685b525390bf61e483e5070a0bf2aa3c6eb225954361e585d12265541e1d786bd048553962ee83d70441451e02e80ac9e03451c20b4ef19de23c041408df4a9bf546482c5399879a174c9cc955aa9bb562c9a854cd8b7e14b2a52c5d10bda44a4a3f5461876e4602a21c5ad0b4e14b2a1dc4d909a22d4aa1bc5cf28b14fb635f8cd8a79715fc2f753c787ae5432840c5bf0b0642029d3c3bb0492537a9c5c5bd0bce43ac84847dda7e61f7436a5317a3b6085a986d2e523b6519297cc4e522754a9eb1183e6a53b0e94a3a970d1136229446f885d2b121dcc1f148d391a65622942c70f0fa2227a932c3e32d4a216a928c6870e4d493e2f784a32c4148b60eb92eca1f30f4c9944301873e0c02826c5cd0ae217aa7c6c3a903fd304691684c697270f44b864835abe6111c21d8faa84eb09d4139860525391bf612b8259000618148f346c78b8e4e9a345c3a3250905de0bb9546805f00bca21467387524fb2337c11d24c90b2637e82c88c93009c77b441b87a65182184c30925f110262eb93c6866b0eec98b42438b6a43e2044d2d7011102fe30586988113090cb5480bf09de49d4044425587460952044c5e504861ee4044817d8e3e558a044c243017e13bc2f2814d022e0f6c3dc810b029e022439386f70de6494432480f08113090c204817d06fe09f405f84ef0bca053408b83db0f720efc085814f02521b1c366924f01e2) (ReplayFast.packedGroup 6 0x29e427f970984c629e42d997089553107430c860b0e4e1ebc36e4a4d87f60ff423e826314f210741ff85b30986570c26385e301ea2aa427f8a4d2e112aa620e83ff07fa570c1fd847d04c629e478c978b15515e36219844d1c5d4306860936482ab055453c578983ce08320aac59102a93e8e7c182831f45107620e84c194f2098e1318154883b130437d841d0dc216cc89683d114555e1e1e989c6883b5e1cbc48ab50982107437d85cf2f0e1b841fe85b309a2273c9779381225623d42b6881910f2086410b80f5032a54dc8268aa6883b5e2426086e10df65e344dd85b307a244ac2b6841d0afe24fabc6d7890b9e5e1c26086e107fa0ffc9c083d311ea206410c80f5098a177cbc585b322555e2e2b6841d12c95e262e7978709821b841fe801307fe006426c85b30df624441e887a911ea21e4bc48127098a177c8268928af131b842e784d909821bec48883d10f5223d443c85b32f0e51d4b9f83fd0026002c1fd84010ada11ec23e869101565b3c526573f89b25cfabc3c71d09815cde1fd840103065cdabc2c56d2bf95c2eb858672af0708e473d47fd82261ff2bc0c493092239d2bbdc3cb1eed5dde2e287bead8f3d4c565d6c715961afc51249fd93ca44d44fe5695ad2a0e6a0e9c99f03a62acab93c3c907c92b0e79b8ac31ea54a1694285ee90bf03d480044c190be098c2605215814a0532260c4c10f69281e30c860b0db2558c50344c18c32184cbbd85db2eee1c0426097272f0205343de9155242a48babc0d77b10be168cbbb977f09825c9c005801901e2052abbfc6190c160f14985939b0db214943cf57778c261864380977b0b46176c53c801d0c3a0064bbb83c5273653d416087bd07aa48bc1cd834306415dee30986190e025c9c1fe83ff098a5c6c08b90a30b825ddc53c572790be17fcbbd451d87fe0fec20092030a3a5c9abbdca792ef612c4bbb977dae361ed2bbdc4b109da5d443da5367875a4d9abbcc3fd07fe10244db485f8dc2186430987012ef243cc0aa8a7907fa0ffc1fd85cf10be23d443c85b30bd617b4267977508fa045c55485df0989217e0aa8a790802173c3d193810eb646dc42f89d2aef343cc0aa8a792d822ab44e785cf270223d443c9490aeef5dd430c86130e0243cc37085b30b9e44b42f6838307a6226c48394bf12ed5dd626b84d9125d57f62e395fcaee70edc1f756d1ada224babb8c6130c160ff41fd847b01521a52bb7c3fd07f613a423f576d879658e2bb5c3a526e55da61d2859caecf118c83b93fca99b53341fe83fb1e6e3d0c2168f50aecb25c403a893aa3fb47f48a257638b6e0e8ca865103874a543251fc98500ea28fa2f4c9d3146617441e791030bd15d8603a8934a877135ca1d575f887638c2baec18f0a695d6e25183e2aeb324d49ed8a24adc75b8c44d4a07940e52644c55755aeaa25da970d2e111355d5e2db88aaa61b0f3c986575580ea2782a34c3cf28d125962bf857112c95d4e305861d25ae1d62ba8c5c521455d3e0ff880710aa210aba6c2391ee55d2e33a878aac43201c42a9620ae930624b9557478e8a3c82ba2c6eb1e3d5d0e36894a0a12f425c9fe573d878a1d62b0fc3cd2c3d5a261fd84012d1108461e28210ae6f171c29a573581ca1b22b96c75b27855cae1fd84012e531d54b93c5c50a69587e1cf961f2c4142fe3b090bf28fd50d63cd9434a67b0e9499e56cf8bc25b3ab91c0a503ed5c861fd84012e3b1714297571b8b92428aa2bd45726255c66a4c970ba1da17bab81c4d715595bee1e8912aadf3138c2f656f79ebe3cac1968ef8ade706543ad856685170a2c77856ef876e0ecc4c556eb89b244ca7a6c4d90bd91d1e89485e6883b0ff41fd84f5083905563a396eb09e23d340aa4747add65b043d68746add70554309860b2dd61a4ab76c2ab04b95bae272916eadd3034c73a56d7956601d44cf4155adae17040aa56d7ad821d1c1fe83fb09ca11eab68c9db01fa28eab63c6bb0d8a287a3a3c74715653b9e7738fbc92cf15ec2c08966a53f0f5c94f56c5876a4b6a8aac3d522a95b06b6396e908625b5cb6096c52da15b06b6396e9086e5b5c21386130c160fecb608f3aadd30fecb6b83fd1e695b5eb63842b088610f41fe96c51e8d5b461fe83fb2da2401c2249002ada310dc218900ead8f0fecb6896c72dae109c309860b2d815b5e7ac96d1085a0fec79c56d187fa3d12b63cfc708523eba05fc613017d5a96b948439089e111480356a3885610dc71a567987f61004b3c561b88863902af6cf391e8a10bc6fe51279596138c49a48f98bd6449c0ea47fd87b2088a3a3c0750f1a186430583fd07f623e43a387fd2bda17ec2e186d508fa26b435d8f3d1ea6124c26d8e75120204fc90c55ed80ea23e43fe858f11f244ea3fec7fd133e170c131913a8e8f23e403a87b32c3657b43a3561b91f2098c1fe83fb08f63d3638c941c8e8f098c3fe83fd07fe10044cf8a8d0b8648c41e685af139e172c2ec9381154e5a8c47a876110323d843a38f4cabdb1b84a0ec5db283923e627287fd00ea267c2e181548ffb23e41ff84010ffa57b42fa85fb0b5d57b61fe961b2d8a5a92aeac5fd0b5d23e647c83fd07f63cd421882631e7101d6aea80752bda5b14b63842d1e355b1e1fe8f14ad8b109c309860b0d261c9478b56c18e4a1a4ab0dc43d08523d12af6c07507fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9c3b987770ef23ac47568eab08e64a1a50bc9fd142d287e7d490a693fb02fc1da841d0c2627f43098013221d285e7918a170c261874a4b8762942f107405f8a0b1e46184c30c861d0c16555420e83fd07fe42643b14a0b87aa4352503c3b5272127f61ea82c1272253da12dc41d07fa096a4f2c0e505d126de20e83ff0bd617b44b284cf2b865cfa4bfc5cf1e9925262e784fe923b10741fe83ff0bc6139c261490d8f5e24343f1897f129224724bfd7532f0925261318a790f5e1f8c2d98a850b9e13642f3889b11be436c96b8a42921b02fcb4d87af0fc7264403a8a8484b713bc26340bf92fe1ebc3f1899104c629e405f84cf04b61f8c4f2894912fe16dc4fe889b100e19cc4db8915121a0eb40ff89f782ce5caa4dbc26314f202fc267825b0fc627944a485b713fa226c403889920ea4efc4fb85df0bc6285c48489b693ef098c53c85b7017e133c4fe889b100e4efc44c89f7083a0ff41ff9779024a13324a4c41d07fa0ffc4a4893b11fa16dc9df88ab100e03d444d93a7099925fe1318a790fc6279405f84cf0b9e287c4bf89b3140316d42f6889b13df237c9b249e5817e13bc1318a79017e133c12d87e313ca27bc2db89fd1136201c50089490ce6281a500c26314f227942db96e313fb02fc26782632e7229e24f7c075144a25c4a4c880711364f2a4f2c26314f21f8c12d893b135a282c4cf857d12fe02fc26786190c16173ca8385ef136622741dc87cf0cfa1b642e295630f3e262c39f897b86ce1e2a3f1c7e312f62b2c30586190dba3c724bdc0bf09de171c1db801929e924261e994648fc7171c1db801929ea02fc2e390a3076e186430587af0db21e7c27482630f5e133c53c84f9273651742ef85252d82273c553876d8b660a363b094a484ff098c2d98a7884bf1f8c7d1827f0519096e484800b0c16097c12d949707ae184c30e85e30eda004c00e800b003243cc8378a7113de3bf4787827f05023cccb428e04924b39b477a82d11e9124269c68909017e133c1318a79083a0ff449289770ba20f4c3d789b30b6a17b444c907520e2400410b932928fe03d40ca972d134924964fe826314f202fc26789250b9e287a492c7af121327f405f84cf04c629e49c6892504c629e4309860b04be1a54005825b13fa02fc267841d0026479c185914501ea2794484975712f5097e9c6825e930b0f449a289db2da25012492ca4d0b66249448383cf1221097e12f89fd14022ad41eb826314f202fc2678984956b097c50089fd04c629e41eb83c7017e133c3d78a4d8b6624944889547125d280612f83770c16187483683ef07721d641dc89fd017e133c1318a79130a525c5008a1f00ea173455f4a01877226ccba396ee930b2804a9486190c26182c30e95552eaa5a1c2e88073143e51a44c24a1f8b6e01d49e9975894035d844804925924a27de2e785ed1132226c838880727b6287c9a28a00924b26144d695a712ed097e7e3825f017e1c94526425f93fa0ddc1ea97732a52097cb6089f7124a267cab78a1293ef0ff41fd89f684bf097c1bb83d52ee62ad403a86190c161e3436b89fd2a5226b4480897f0d7a5ba255ac37707aa5dcc55a89b31f8f0ee49c84ab58ada27f41318a79272243cc1dc89e1144a24d42e893d884bf0f541bb89fd04c629e4305800b0f5e4dd412f82b701525dccb6b96c10ada2ad451289352e1226ca55ac07513212ab63a2938a93fb02fc305800b13fa028c1bb8aad0e4a0adc55a937504bd2ad64fe83770146184c009910f05692ab652689fd06ee028c05f86130c16004c1dc9391221e500415a4aa9822e0c2a4fec6130026479c4fe860b0d2a002c12d914513dd282e27480be93fb13bc05f492b87fa0fec34880a908fd19162bf8a7889ff15fc2f540bf84c629e427f864512562aa4b9f85b30c26004c1ff841d182203d41fe84c30bbe045c55a800b003202fc4fe96c10b2e4ecc9c680f093fb4bbc4e78aa70ae25012495c4d12e0519163228f530c32182c36e87058f5e1b62322c70509fe24ac3d794cd0c8924ae3828aa915951c1650587050d8a1ebc542470589fe5302322ca130d7e2ab227fc6190c160ff400583fb09fe191436c892b08fe27f477b825b014e3f2c7e387051f913f1e20e8fcc8e0b002c00c80ed0e0a287c49780d31d0127f649584ff1f9213fc20e8fcd13fa0ff41fd892b08fe191427f841d0e0a287c1688e81238a131a4fec6190c16191436c84ff1f9524ae32284ff04c629e44fe83fb07fa11f49548ef70c32182c36c861300160064bb88695014e03b47e38e81125635ce1688fca93fb27f423c86190c16191436c84ff2d8e002c00c80ed09fe43746b957098b9e4f62b5cc6bf25ed35ce005801901da53a4486890101b23a024fec64513fa35cc2e4977e9ae71914526c2630f6927f6005801901e25e42495c57f129119163d7800b0032191407884ff0c32182c36e83fb1585191600c8645076e10741fe917129e9191627f800b0c1624ac12d8ef704c629e43d7841d07fa007400983ff0032130c8b895c3098e045c2e590e52f1641bc4fe91c50c8913fe1318a79083a0ff41ff84c32b86131c2f184ff022e29344dd89d32f261ebc6b996b8949b0ff420e84c701ea29342b69708af27135c4ed579188f2053abc7c977293226da27fc3fd083a131c07a83ff0986178c526856d04c6) (q (ReplayFast.packedGroup 6 0x5b045344019873e493a009c0bf04c629e400c8013001605544e789d30af6587c94e89c12e9227820aaca7122ae03d40aa81d304c615c453c41d384c629e400985cf26a223d443c841d07fa589c2f7415584c629e400980bf079a2a9c2bd827f2e1902fe20e83fd017e139c26380f507f631d41fd841d07fe02fc27395c300260f341318a7902aa074c200c5712e190fee1fe841d017e139c26380f507fe570c005892b002600644e989f506d64a9a0e9c26314f216dc00c800b07f610043638976817f098c05f415580321d844e94075873e4d2a00cc00b02aa006403a84c1150900660e980190026002c94e89b30b8a428c2f089a52c3e5d244c541d383a6006400583fd080215c4b7396cf1349074e2b696c1002607e41d180750ae2074c2e296792e42428c3aa81670bc22944b10905883a7002c1fe8401157e5b3c0e944c18b8a57d20fdc2c10c25006696b800b0c1618741f4973d2e6d004e0098a6280171304005801903f615fc49d41fb803215b4afe80190ada07ec0c7968883f700642f2860b0c3a25943ac851d2e36172c2f0864503f600642b683fd12aa24fc1cf93fd120e214a0fdc9610033004c00c800b133207ecba980130032002c4cc81fb154216d4488889b11be436c52383fb0802171cbae41fb8b9e07ec005801300322664339971a8033002c4c8929d0fc60064480897106da24242f792d71229242620e83fd07fe133c26f91271566130c48e85df13c2351c55f49019212147448a85ef099e240248ac3cd114a21741f1839f14852406009851d0fc6136447ec37b1e511f8e005801912024a7449a971b0fc6177c49447e3a53a24d4b0f8909122919ce44c90750bbe178c3f1401d8b6a5da2005c5b711fa004c0fc800b1242226c40393bf003a19cc4ae84a320b227dc28e46738bca004c339892f141e291cba087bc803b07e4009800b00ea5d944978aa0801715b4005857f2ec9002e00e800b2e4259e43aa819292c3004c2bf895c924316dc488c41d07fa0ffc48848fd8026006449088fd129f15fc497c36d094716dca3a84a304b524462f585ef0b96133c261490da496226a484c18f2e5519561cf8654920f41d483890572de64d423f1c01312ba272c4848a948cab0d7c1f1461387b24b122f4c4dd0e8e4d1213bc441085237e200cc4c10032179405fc0130f79006600c8013017e29e413b8a8d12c215fc1b6929d079a2acc2d99475114a21741f1825b0742267c9858a1284ef006405f96c10b2e004c3dc85c507fe45ea12dc3a3108502fe20e84f72839006613b80130f7a02fc53c80130f72096c2f484790ada16cc27a841d00160064393879b0da2428c07885cb029617ac07a8899113641d440390011d1a5e3a2f4c4f5083a0ffcae1978b1e31096e00987b921ba04fc12d40bf817e09dc2f4851d002629e404487bc8bd3004c1fe83fb1e4a1ef427a847f1e521c7c2488f2e8a3b1474009836d06ce291a28ec01312ba0d844aa4277883a13cca0e40bf80260dfc05f82a32edd02febb7827d084e04a420e83fd07f60aa405f8f031be23c1478680290ca902fe7778df307fa009c8ef8f14802709fc05f826314f2107413b851d0bd2173c2f6889920ea41c400989fd1416184c8008a2b0c3303d44764613a68a26ea009c51d04fe098c53c82770b9e17b444c90710bd2004c05f841d0c264d1497989ba8c27147413f826314f2173c2f6889920e217a430c93450c25186628e827f04c629e420d80be8c2741d41fe83ff129e0f4c20494650bbe28ca2f4c5e90026243405f826314f216c42db92bd135917a6486827713b60f4c1318a790ba2147420e83fd0bda226483a90710432085ca3f80f5032a1d6c9e18ab90a823c5228ec277017e004c486826314f210741fe83ff099e45c426184c70bbe03d495e851d13b626b455c90010b6e41d444c904c8a3b098c26b8a7884ef5174009c26314f209dc2d980130a3a243449780bf083a173c2f6889920e24d14b1e89108027098c53c82770b662434bba8907017e004c00c85e90836049a2f4c26314f209dc2d9890d2eea24bc05f841d22e624441e795468a3b2434131977514f109de13b938d04c629e42d982770a3a243413185e32ef914761318a790a3a173c309889920ea17a44e3461384c626dc53c45e9883a02fc42f91728a3b24341318a79083a1864309860b07fa0ffc30e9555099a131c2e585df099e1f8c4b29475113241d4838851d0bd203f46a38a328bd34fec2f4451d921a098c53c8985137509de13f896b04c629e413b851d12ce25942bf8961278224fa28ec26314f225ac28e97872e1925ae1318a790a3a09dc20e83fd07fe178c26681252ea25d94a018a3f0afe2e4a28ec6130c3227a430e860b0a3a555420e83fd07fe13342ef8a708fc725ac49f95a7129d14763ad83fd080229c43f185e10a3a1582512c5cf2689285e2bf970a93d3107405f8a0b0c26004c8f383d5017e0ed41f782c1003a1874b4a4277817e107413b89fd141509de50b8277292e29c213bc6130026289413b841d0c32182c30e955511da184c486860b0d2a28ecab489e8944b285c05f83b504c629e420e86190c26182c1fe83ff0c3a0ddc85d95550b6628943b09099146528961318a79121a184c30c861d0c16555451296d114fb138c526c3d12a8d28961318a79121a184c53e84e31d52) (ReplayFast.packedGroup 6 0x33c35782d48e0b186c306870485ab0f543d88a75078e1ebc2e78a7b1482289c9a283a705760b54477497b8e8a26f24bcca810e8a290249bc4f30dbd033e86180ce91b711b423a85328a7b14f477340cf819e08cc11a83ed0735033e50483ef1eda033a406c6150c1a1a52067c9e311b6183430f822f073a0ecc1db89af019e25e44f585bd0eb23f24858880d2311033e35e861f2c5a581c06786150c1a0024117801714ae1a4c8c480a701d1033e30f962d2c0e19d4004822f002e1a443d980cf1312269c4cd91010af616d48c4944501d2238c05187cf12f624da067c22f0b7a033c5298a4b0af6173c7d185eb21da514a067c009045e005c4fd908301d2462448980cf1cc927ee004801b0326449c4ab49af94b226bc4fd962d158e1a443d98aaf158a15ec2e793d9291a24c4051896c958f1afc56351899d0e0b447bc49e391b608cc11a839b07da278c11782310515278e1f696e513f61b144f1480d818a2034473513982260c1a46dd0b7227208bc11891450c36236a89cc3b30c1a187c89c89eb13f6456e3ac9746a2730fb430d962d11b7236c78e512782da3aea3cbc7450f2d4456118822f288144063a289aea1ff08cc11a83b50735295e52b8745158d244e4988745122543561eb90c3877242da490c9212bd9428e2e192f8a1330f04076506b8c3618341e08f838daa53127b9c4ab20d51a5e30a860d046208bc12f8f731f061a5c14080a51c31420e05196e4a0ef18340048459081d41beab5885492fb034c4be5065875258c2825c3c5216d3996732832d1cd13ffe34887b6940b28143a28a229feb25443a2896c928b28144a2816d12f93db67b68f109f9327ac3a289fa9f2f3e5c1f34fc79e3a3e8e1688eee9edb08c411796cd1dfd3cce04e824b055d3c3e3aa92769e1b3c347fa87711ffd3c363b9877920953c16ac58b230d762c924b5c30d12d60c1a781d6a31c5d03ae006800301d53c06a1082169dfb16ec06882549dab0f248564ebd8796545c3264eb187b2462a756c7552a02558a753c6e122593a3608a915c99cb0f64089821c91f3339447c8a691b453a2e3628aa69cef0e84a864e0589b216cca864d9b87b22942672cd9b17a633942e192f91b56160478c4d9b91f2368c9cf8d81073e29ec1b08d9b19661edc9cd93eb02e6229c6d881a91365366e47c8da306c20e7c67293fd2c3e214c6d885d92d313576a9b84c7032a1b845c24ce591f2368c2c18db125ae587c6c048f9a71a171c5e98ce519660edc53d90e5041a059c7028db51b362d1c06d85b311f235741e7857f280a0b7407a81952e1a44ac3ad86e125c64f0c211893e91f345941ad857f0b6623e46d88b470ba217ac44c889d20ea41c43ff81d503b20654039900128fe4e0407a875b0dc2053418586e101ea2d1c9e184e92ad923e62e88573033623e26cdcce519662f4c7028db51b3636c42d98e6d8ae6066c1e982dc9b3738146da84d917a638146da83b7041a059c9e5857f113a1ffc96b8d8106ce39b40ec85851b3539b62bf8f189c0b2f4c6728cb30f6236e46a38db10bb246d42ff92d70a063604a4a88dd0b72436a6f8c89909fd366e03d8daa956b0edc2e18ded156a0832672c3d7076e29ec617c5e3174f088c9ad8970971b15cca364acb879a0db4994906504b52afe2db94749573417c0039280956b539451d8ff8956717443264aa7874a4cec1f24aa18832189208ec2c101be04749be4a958d5e558a546c3a32e9d2a16840885514f3059c403881694e314c4a0a852c9003076440083e294d30f743de4a63a0ea415a528c5dd2316002c1104a4786da0e94bb34a43879a5c32469c74506c2234a027c0270502013ca17826685cb0b84172839a947f027c049801e947702e401e800a9467088c515c38f041d284e3aa937f2ac5283ea7893be810317042ee83c5041a37b49f5918b044202e4005404b8d4219a431040238096008c040431982ae0c643fb81a093fb176491449f78e4a1a6a005c00b210527d600593c693d3002cb9d46ad80161ab24f0c00b2e21276e005955693a7002c61749cf801653fa4e5c00b2485271e005951e9383002cb4f49bb80163db24dbc00b244d26ce00590c2935b002c5d349a5801639da4cfc00b2955266600595ce9323002cabb498b8016481a4c2c00b23110466005811892ef002c92b497180165212184c00b061125ae005915a92cf002c999496580164d6237ac00b0de9258600593e892bb002c87f495580164f8a3a9c00b0ea524fe00591009277002c9a1493580164c8a209c00b082524ae00591388c43002c310401f8016007a494c0392dd924864908df9085637da490c44508723cd2237c5b508dd247600596b2922b463c297491187ba1eda484c9090d8a1aec69049099a461afc6cd49078c6a1b52480c05f02b646d40db48db8c6a1c7c36b47e385420c1a363cf01103919ce0a195bc8c8b00dc02f81db015918761e583a30b6e184ea8c82008c17140c2c1852c8a3b010499844c1a23e41dca71449389c644ca20ec00b05de0bac05c911487ff10849e143fd87320e4c1a743fb84720b5a13fc00b01c2236a131ced51bea06fc75e41d383a62e441b08b8c83a70d9c1b68ce48367533c7334155800e06ca05fc0bf02aa3a3c2488e8a82ab125424b900c817f40dc74a84932031004e0ca93c28017004c05f800b0b0e))) (q (ReplayFast.packedGroup 6 0x29ea4dcc1050d2e0e3c560896d131226e41e389fa9313186c30a8697137a1c045138231145e29b430c81151d4925b630d86150d2e26f438089b9131225b478f49898d2e289c30d860d26161b641a48f10820b2b045138697020a27244f887bd0b8246f4276898912b6351c8da8a90931318543068231045e028c2ca898893af26545228009003659544ad410595821a5c08289b99d3a27b2082c9d704623bfc56083c70d2e0bc41f3885320e2279c4dc81172cd23a5c02a810493cf0f9c429907120ea3c444eb8ac10d2e27e42768f411e2e28dc4f39001270203d4384814d055a3c6a7a0c231155d27e651387bc93af0bd456086970c36185411887010c323c7c37589d713f24a9c74ec35b13a939e62dd8254958308bc118827d101a4512513c6150c1a08c41178a2704fa1a544e183eb04bd289e4e1869707d627b44eac6150c1a58b4b7280a70d25270e87f80ce9233422c9c1469785e224621a4c34907d20dea178c69705e20f142e48129002e53d4374c6d129891a5e37486970f7904b61d183cb0ba25d8c1f2812d20f125f62db92b285e31a5c37482f10f7925ce2dd84d92aca173c9e9490387865d0a178c1292bfe0bc44be8e6685e308cc11783c30da20bc2374c7af1206412c1ea8a2721aa240c825812907aa1ba4844861b0c2a0f54380974513ad240e48180cf07aa43fa481d0d50d2e186c30a860d0c3e240c51a89d52b4e2b02481d0d50d2e04a430d861521860f1c3808a271cf2240c4eb8973099e270a73cd0d5144e04a437490889cd3173c97b4ac78746537a53cc089018d288e1d4944a92631624a4f46978d2e288c53c92d712612a162c492f8926324c41ee90a894f3416c34b4a238f62297a4bec0d112f9266e1b6836112a11a5e4cd87b114461eb430a860d00121a5c1df898d01a229e454c84db1cde13942ff8693081e2a14544469786f61a5c5638e6894f308cc11a93d72ae1266e51187ad0b82185430f87650b221854306800925f21a4c207899b131a034453c4ac781a22632542ce711cd6110c739499b9cf23d047b48f6101a2110c4cd4a799ce21dd47394a6d95321bac5174a23825257fa4e1c5b72a8d240e0088017024e08c44dc89d7120627542718e9d13533c1c17c8f549303078c1bf496d93021bac4d44957874616ec0ff470d8e1a4e02410c36b114d1d2689390eb076628321efca6d0b06263441083df0e92270a498c36d12ad1d2611783cd14f10f7e1ef898d12da0f341b68749126227ee1d183e310aa201c88a4931879a523c511474994da0f7c3a483bb14460f7c4b6836d079a523c4c64821931a29b441083cd06b60e8c1f18ac710aa1cfc4fd482190420f7c536898d079a24c24f5c73f13d524c62ec835b0a0615941d183e307ba004400d81b11f4641bc4984a8189d646d24e1c3df14da1d2630680090036187c3ac819321010f7e53686150c3e162c1ef89c30b7e140c0c4852f0eca16fc2c5874913f9270e306861f0eb2162c2ec85bf0c1642040ee930f20ee461a1efc98d14da270c1e6860d0c3e1d641d18a8114b20d841ef8855100e42040b385bb1f192a061e6860d0c3e1d641d18a8507c927ee40389fa93872a045369097071e4f744e1898d045e29e62de83a307ca29e4af451398b22461a893c3bb21d544562dd83a3046608bc10080c505d129e639f885514f20d52875c235045e0d441f8834ea12f08d4117953094db2a04536876127313ffe2c88fc9a75644927d1c5bf0b064e848924e658eb646da465c85320ea41c455748218c2a187c3b24749a0ee4bfa396c5b5074a0d8484b90da8c6343ac82642cf846a08bc0b38357073a3e8c1ad832304fa3bbc79083e7005e214c42a8821100e237c465898d1e4208bc77786310c2a187c50482cf28461d2439487651e450b3e3188009045e005c16882cf1dce514c07487491cca1cb44264fa3846a08bc1a883bf1f463f24b7280a7045e0d547ff85231e224406790877f1e313ffeb1686150c1a1a4c392871f2db13f968c385bf25953f26b72962d019e00240088fff01593e8e117950e9ef33f1c73a8ee79f46399a732c3c9138626f4513480187c6215c3e78231045e15fc400964f0f152b1eaf183e2958b0e8c52b4aafa00254449c04a578ba216dc1f1825510a6216c062907510f208642f680f5099e05224e1c3cb1385294e2e8857f149716d42f549fb902e27ae0b3908093c70be47c449bd846208cc1ec9138935f11f4156847a93131a4c15949798b6a57a2382d1891fc908462e482108d2f290452f835f12ad0b561d78242819f0b54067838f046a08bc34b89ed06e20d441a7875502ce1cfc540818f2a76263234bc3eb1ed90b56306861f045e0b5434b878d0e0a1d645048a4113da08e47bc4705819e0f545138a4114121c1434b878d05aa1854306861f0eb20facb1696e512f21a4c053898892f31ecc53a89af11ba3e9c83a836729c6255c4bc8918935f16d4a2247058e0a033a34bc0cf0d2e1c161eb89c28d2f1a5c3828989819e0f54008801707ae049c84489188e0b033c1ea8a268d2f175c06783d7071e1854008801b0c3e1d945408697036229044ab87b114ea52346a3898d14da17249cd917b0b56149438246978d2e29024bcc0a322291a5e06783eb21062a044f687af06ca1a5a382c7050f3d0b56504873f12f2033c1c7958112f2) (q (ReplayFast.packedGroup 6 0x91c00480ec802308c4008822f04be185413e860d0d2a1c7c004823301d20dac1b2836f12a2005c4ad40e9802209f48ef8231045e097c30a860d0d3211c434a87250e3e3e947cf80cf89223e7200bd069019d00260088f6d002209f4140861528360b3c082822f046641a4004801705e203a43068699046a11c40d98f1c85e308bc00886150c1a041413e82810d3202941678233283641a440687250012005c9b142cfa8ce0412140c011046208bc8a2410580220414123c3eb138508d60088231045e3bbc77f82811be505f62d18220820b09f41bc40ed802209f41bf401b87a222d2008c105048e27b400d82310012004411782350b86177416782f102fa0d2410780ed24620f7c4f382b287bf006c00b871f298a53d2076c231001208cc008822f002e13c405680ed05661c841754349859e13ac30681050c3e27b400d8247077a1d641e0817d059e0bc42ee8231001200441179099040a1b7c05682b329d21c7c48589130e0905f612389f913da006c1238105059e170c27b822f05e208c4107820d02fa0abc480813f246505f64f6801b02fa091c082968d05e3170c0be96770bba08c411782211f92557c0f082ae859f27b400d810502fa1eda11ac17d0f71041612389ed003605f41188009002208bc11a904b078a43749cd8105078e0f640b3905b05e20d2445987ad05620abc39f86910e3202b409f817d059e297a178c9ed0036416c0be82f12d1a58b2178c71f0209091e4f6801b02fa091c3db8105820a412a123c9ed003605f4123905b25ae0f7c178837b2c590bc64f6801b20b605f417889bd21ba002400882ad0d2202b409f871f0f5a1a4496b905b2736059c11a817d046222cc39f85250e320c2c1678a4512b62a2454b83670afa3e821efd2d720b605f4118822f06f60aba167c2cf07be27fc51a83a106da20021efc23111d90b3e11888ed1299091e00d92d713da006c0be86150c1a187c3ac82cf1e42091c4bd83df1e460f341d28763235e3fd4a3f88f710ba52da167c231153a277452c839f06c258ec2eb88cb10a6536c51e90750dc218648004247803627b40be860d0c3e1d6479083df079a0e941f28247059e2812123c01b0782091ca6243df8e8a2912167c9ef10a905f6067906b019e0ed4a6289f11385006e4f68231045e006c06783b5046a53144e183eb05621c7c4c4401b931a297c4f68f710d2e0f7c30d801b13360efc0be86d6803708d4004801b059e064c75d90ad12891b5e08290b6859f0e8c11a95630f32269c16794de82fb08c4117835b02fa0ac230dc9ed0d2e1ee41efc3df132a186c48f82f1153a0ec42de86dd2bfe512c86587968c371d244b6861b13120eec4eb461b95322a744ca861b0c1a08bc50686d70d7a3f1caa7496d89ee185430f91b512d91d263d6874892db495c548474993aa041485b83bf06f50f7e004801707be08d407883df0f5a08d4004801b045e041485b83bf1cce064c3ce8fc7128a3aea34bc9ed14121d241ef8a2f0d2e08c411780a3056625b40a74a2f87be08d4004801701e11d26517899513da08bc54e8749018a514c40788e921624244520873f06ea543a3a4ca9d045e29d41ba874921063b9ca7e891e8f2f08cc11790a705da291435787968dbb186c3068009002e283407892a90dba4b4473a4a75948a183430f915b153928267b88a5f131a1ee411a8a09074603641f28855100e0c142db8a74945f08d40678a5e939313ac8c349bd879a247c1e983d1139226f45174f71879a3dc41e983d11392591c5174f71878e270a147c57f0b390a0e7b882831f360a0472c4283851e0a0c70b52d18d8a2a7250cd7811cd5269e4d3948f14314b2e08a8a32a57b4dcc95e88dca58b1aec85552bda0e24e0a4f9cac32f0227ca959c36523454aa650680d913294a0e2e7926e8ca3194402752778e8a57a2937c4e32a0d495e3b1924f8ec23c8a925d2d521f142662e18009002e083484c820a98a30654628524389ca1b7a2cac59525f1489e28185830ac9481e1ec9658a3bf08c41178ef0a3670934a50518ba4ce50e28c4c95d2215449e135967ca22b2feca978cc4a1ff16248d950eb8ec24ca42bc92d0a1ab054c02987c08f93014c05b87c890cf49bc43346178c2e1b6255cc1e1157101be0378536a18712bc1854a2b8d8a5692459c3c51165087610f821d0b4628aa852c007000606da84bc15303820682844c039250541e61d1859ca0ef0d843744e818746214c42a9075100e415c0e181fe94d317945344d739ae63a02835c23520d53c3e2c38f0e94271714509506f8b9e4d4a7d1c4392d453e0e21f93fe93fb160c4fe4081a0960202305c5bf0c1520d615088349ed3175c10a4977872e25da624c8f9189124a631d89289ec34d6c8524f558bbe58d27a0d4d52ba126962ef89a49d4b0f249da4e9d830a54e24f4c3bd13d11ab64cf86ac9baf0e549754791874e1e42560c6351bad29ee06993cc94db18d4a2a4a3786ea534a513c5030b0a2a8200cc57b003127ee44c907121f11ba6bad85ea846b08d41e186e893cf1b7ca1f4235846608d44f349f9871e517a4f8c71f07d658b24f3c1052cb127962bf846e93730f044f248cb91964ff24b6c6150c1a13dc4b649898c3618347c1496d89e61a4a082cac1078e0e3c34b861b0c2a04144de870112da26244dc89e7215a27fa4f3cf1f0dd6) (ReplayFast.packedGroup 6 0x21cc2678e11018a0fe41fb85d711fe248c2dc86bb2519248e558854512dd23fe9c6849890e71ecc4c284ed155624b42a2899912d112669c28985137a1ecc49187b1138226ac24c89911266269c2a285d7131912664e087b112460fcc4c289bd0f6626ac1fc83f711fe26c44a98545093224e4439949710fa175c4f049ab925a2b244d583f307ee4b0a4dec7b1138226144ce8ab1132226f24e0c4cf236926f63d98aaa934f0fcc1fc83f701a2269a43dc87b101e52622a2c3f307ea06f42c08544936b0654a3f89b38eb621fa4cbc3ab137926364b7949713bd254e35d87b11361248e22989230f6216ec4cb49238b7216ec4d8491ba35e4f2428e93ac922324f49cf89be921f237c403881713d6424243fc5d9244d206e40d85a18a7e51fa2cdc80702ce255a231c40f0c15114e2298985079a118c43f8aab120a46d455b446389d613b44c284531556118c2cd892d121e26ac82d89690b022442231c45312461684231887f89d6166c8b745a1924616fc22983cd0b424eb488280c510fe2b242758985156246d455e89058aea270243fc59b07e621fc4da8905145521fe2dc83f307f20fdc2eb887f10ee126c482c4cf227516864c28905123616844a9491b8b7e166c8de490592ea26c41fb83f90b72175c4c645a18b720fe41fb89050bae168440795651235118e4ec8ac912d2175c1b684629247271c2ee85bf0b36114c4c29187099e13b449189b313922aac56489ab21e64b5c51c9395143a4414a4183c112d245dc10685770c3e242c0d78ab6924717748c38985124616042ba88fb124e1f1e9ef81a90a061f1a4e3c5dd0b36114c4c289c91592461c4e38aab121e26ac8798a39272a2874882891112d1254e4a98ab0939317742cd89c890030f0488480df041a039c40049c789da24b24a9c933121e26c2488c12907e60fd42a2c07b1bfa3ce42a28f44920b2734482890f89aa26ca444c74506c216e499e459b8ada160c2cd48158ece3c8a2cdc9c714dd118e1fc83f70b724e8c4d2445388a6166c2b685831112118c537459b88a6279c40a939b20b617040c785db0b3644ea463c703130a0fcc1fa8923118e19f42c08f391eb247947a2459b921e51ac42996990b35243e2eb83cb12a60e7c1b0961f1e02258c0ca96c8918f46f447d48898ada16442c189c712c5205638189108a8b00ec250c0630159118e2ea8545102a118a229c90f131e128486e89c501020f1c9f5939b0b8226141f983f508a6416c46384ed237a036c746819502b608d45ff88890a462a942699002918f4fac9cd90dd078a54b409894f50c3e4474428c48d22f5114e25089c501020f644c2932710a228a486e80df264e4fac9cd898508a5214626984db1245114e37589d507e60fd4533891b12b219f403d871108a6214446349d582e61a52250ca83138a1774487898507e60fdc35d85b9074a4dcc4ea88e510ee126425084d3018a267449185c32595270e0d48f54921f261448784d314cd243e4e1890f120a26144e6870307e60fd42768f371e864794b29490f8746270c4c289e912460f3433e90f3121e1bac98883e493d313b478b499187e60fdc4c849e7931e175c2dd83a307960fe41fb93a307c927861f983f7139a25d4269899093bb43fc4ebc5c10f6d22262e993291112151a4eac3a50b7226f24e5c40b2739271e1e689c09387136c4d949c187f20fd43b093290ba64c1a4dec3f307ee136c35d933926e5103620c86252aea54dc284850b0e323a64306840d05e126ee9b286c511ca26de43b84a093670fcc1fb95650b7629522a3c3f907ea1d842a349ad86da096a2cdc59b14dd269e945849a90370fe41fb85a11036085a442c41923f6570a2cdc3f50af2166c44249a5874a4ff2442c3f907ee17542bc8847110a15124cfc5b90d762a9a4cdd0751032214c47a93fd0ef24d424ccc1831355265635d942293231aec766498d8b42262e42e955a931310646ae4773874a56243b993fc930b16fc2c792f88b37166c87388f121f115161fc83f5033615124bdc5e1261d1cde2bf873689e32c4c27849718b8e06cc29a496d923a259e8768a2292cb0924ad449618b7225fa4aec3f707f2211a2cdc59b0b321d842a1495b878a1724b3249558782039485a49518c36449a475c71111d64e024a6c069116125162e0879e927f27cc50c486782e609fa20ac05b0856219c20a493b8cc21cca495c72121a5247e1e683a5253a16d41f187790efe4b54a93491d8b6625fa489c3c52911242e00b819301be4602480c4e327a9050e350956681db050c01a805d1f5203b4339429d853a4222004c009231122d60048c2e912f002451d480d801228fa025c009009520060048d9a8f2f0024528475980122e9a3a9c00915691076004841c84ff002413f400b8012002a3a4c00912391c1600489f48deb00244f446ad80121ab236ec00913c11b5e00489ca8d3300244e346978012270234ac0091375188600489b68c3f00244d9461b801226b230ac00913491836004899e89e300244cc4471801226421efc00922fd0d26004898a85e300244c2411980120462167c00912e10a060048964848f002437a423580122582119c00912b908c60048954845f00243a941b3801224fa082c009127503b6004896681d3002444b4057801224aa00fc0090c41005e004801e8023015c8ea40098022)))) (q (q (ReplayFast.packedGroup 6 0x23eea5e8d3e8c3b370c0638d9307922222188c5cf11f64a72092cb4309b2049430e83a50b6a307a092cb430c3a16d44db86b513920494ace8d3309b24d9436280d311ca239c43b88791c1e127a092cdc5024a4a0c69941259b8a173c09289a71b0d04962e784e328ee04941ec85b50582090c1c1912d0dc20c444e8c06b13d127264db8b430c3a16d44e889b70c3a27245a185b512c2226c46f89ed21b6361a4f6c96109b2227c3f689ed2a1604f24f6c07314f118765a189b70c3927ae246952a8c3b371c30e8be893d354f40db49d19ac629f46e249c993a226dc5a189e11391279e2e783cd051d2786a75880713bf226c4b049c9989e0e942da89c893b343cc61649d1936e371c63189731685272626c8c1e936f1ad44db8dd50a8a2f945a18c5f0b7a031cb018d92936f36cc35a8b430a8a13642da85cf0bda226c40394eb1889269e1d58242931716dc63146b58d6a36ba454c2c122251ad65e78db3195e1ad4529898b11491ad64d38d9e8c5b06e41d783d30b6a17b48968899113641c446f947f288a1e5439486530c5a1ad4454461d89b21cda096c12d0c3926c668784c11a65269e6d78b43136e32bc1ea89a717d227245b683b72ee626c483a907122262abc16392d70b8e4dc44e6c1b30419272686493f51749269e4e483d52ee60edc6d992d722ee171c872820d007a269c83a907122262abc1639371002d27261ea89c9058227348648c44939b174463185b7222637c24e4c5d1188a34a44e3c57f27b1271686d8c389383204c4dfc3b1297d26de5a18caf136e2fa45da94e320ea22644b049b7968632bc4db8b43195e35c4a7189bda0ea26c24ddcc9514fa33224dbc9b720ea269a4dbd4e31ab126c644c891c9357436c6a749a79132294a08cc3d91d6208840d1811893470ef46f685c329e63d04919499da736225c86e417da3de42549bd81810b4a037c310817d072a059434a499981be27524cbd0ad0d7e0364a4c83892a6656424c8c3cd20ce4d124c7c73f2e951cde1b68736931b0f5c2f189130445260e1e4913292eb17b44b7c8a510ba58ea4b4c4d72ec52566429889911ba0f8c525877f2d9521ce12b92c12315151ea1385472001206eb7194908a8f06e43a280532c4a42c4a9d88e702a605bc3e981a128a6474c3fb43f9900a226446e94532b2617b21fbc0a3029106e60dc85470b6e0fe41fb85cf24b621cc40d8a6f07f20fdc2a381b927ce23bc439947f0eb6204ca1381952702173c2db889b0bda400407a86e1099e496c2d5c56d0b5521ce4ac896910e6525c4e2487392d2151c2e781b90b6e0fe41fb93e7113617b4826887313a125664ac85470b9e06e42db83f907ee15fc92d49698a8e173c0dc85b707f20fdc9f3925b10aa23bc53083a3079a549c3bc83e292c726dc405495f8a0659aa4aec5092a0524f61e4957087eb1dc43c941b987ea06e453b4205840a063449c8897059e01a44bd42258bc208d4112493389a217b20dcc1b9131d0026281862503565b3c2ef81db001255cc441c48d0a2d213ea1d85ec8b5716aca51441f8c6e18d445943f3884618920dcc3f3110615b42e7884f083e15fc4b785b3271a2a7c8d793c90a060fe41fb92d7220a296c8c781b906c246c44ef93a327f9107e82d88830afe15ec1f9884f0ada257c499893d083e4e6a499c8830af615fc4af85030b9e15b41e985b312ba23bc499484f909e15fc2b8905b12c5213e2b88abc87e7220c42783f292a727e41f443f38ae20fca40dc3f907ee4b3c40d48fb8ee21e9a1f9c57f07e6258a40dc3d31035213e47d85cf0b6a0fe41fb83e9235e0e7439f884f0f2523ee441857f11f5251e47788858f4e1ea43ad86e11109107e2f0850302f6063449c93ef046a005c20f897a9273178428185c7043e28cc9028234926739943d348fb927223ec2e785b507f20fdc43e88dd26ca24ca49cc5cf0b6a0fe41fb925912c124ceb4d8946918f171c28188c687e716d488283f3275921ce26c887287e703141f98a149107220c2a3492da2f64ee424681b2910716cc44149278bc222d2491c585236d244610885c926fe22ca482c18f1426084247fc5e1253e0f5c86e939b112e0882463c5850a6122d62e48115043e28cc9f580db0469223e28581ad02f248da441c5cf11050876083821c87e70fcc1fb89ba820f04340838016910f0f5c23846318b6a18c486d488387f20fdc92d47878ec21e1a24cc3c509311d660d991968a8f0fd453b4545876e12661eb88b488a70edc1eb875887eb12645378453118e151c2a28887130a4e3496b888f11fe15d41fc83f50ec224142a183d3110624f44df88cf06ce4e2247fc9cd1a8e257a447c9850f622ac444789de918f151c2a28499130a26744d18975111f0f4c48245478a8a114c443849929ca1d4c0ca89a30a8e439c47890f32b6e260a229c45314c11e1e1b38786910f12642e985d713461d4c4e84873a8ba249a2a2c4990b7629bc443898507f20fdc2e9854510e6211c2ba819511de539487c89cc910f1264229898515162a4c2ba854490e70fe41fb85d3110e151a2a2c3f907ea0fdc2e98761111d12662c1845314c212642e191bd093207e42e1923d0bb21804439854511fe231a2a2c49903f2170c91e87530bb218043d88873130a248c4e689df0b72265c2a289109247176424c85c30c0226140fc923d0f62) (q (ReplayFast.packedGroup 6 0xf5435a81f90de207541da82c126ea48bc9c888fb0b22261407586a901723ea41198e08930b0b041da90e105d2190494480470a6523ee957927c826f1bc414f87b30d6a2d0c09b89ab09b623ea09bcdb1053e0f5c0ea86b503f259242de8b43026e1f5436d86bb1ed64bc4b11413796861bc414f81d5138204dc1eb85dd2d0a53940f18ff901ea26dc2df91870b2a12bc4fb9661130a35a209bc29f07ae1bc40ea8ff90d6a046c07a85dd26b62d0c2df8591046644940fb84cf00e649a4299873f212223943f680d1026d27061da90ba936f261466f49ab9ade270466448fb876223ecad389ee91f74d3c64a46b5988a07549c6829f9686367caf58d9f03aa1bc435a82f521e623ec4b089a1053e2ff247dc8fb18c22ff41e5899e91f74e7c47d8cc91b2a22261e5888891f726ac4cf46b59686367caf58d9f0d6a1bc40ea8b4312c223ec2ee84eb227125862e188b98bb613ac98046b58d6a22e247dc9f9185922e647d8b428d6b2d0c35a8961136d1ad637881d5273e2d0c6b18dc51b0e1d1435a8d330d7a43f2378c8b90de123ee6d8960d18891bc64e286f103aa35b41e48b4311f655c462f48fba20a23ea4e2c6f106230f3418849b78db626dc4d8c6bb1e3925e61e08bda86230e941f2885320e20c444bc49a389b21aec7344961a20a075234ac0df0b4a1a5431081648de31bc445cc7b91b5e075445c938d12c22d0a45cc7b503aa2d0c26c937505820ed41ea93911e2e1c8c440942d21c12206160871d0e4653dc175860504b920063e2888c868f201c1a346f183aa2d0c37888b9110220046b68c5f1382331a400c801168522e60ea8b43110216e445c80c718be583c6c948b991722d0a4b0c0ef0faa399a45cc3d72172277c40388df29d62712440d38d03a920064b08899113641d440394eb185a2acc5fe47d581a6034460e46f19686370c6b186f113c2313a378d395220a34ca30ec5d10faa2aca0eacdb303aa2f3a14fc5d70796267c2dc83a5154e57a41f286c10d66214c83893512702194c39486f083ab075430e829f16851bc637888b911010a7ea5e8d288533092483441d58c3a268c09281d5079a2d0c400829906da3bf4622429996861bec27583cd074a0f9442c88310fda214c838907507820b042dc8aa70d5e42d41758727018a08dc3f7829920022abc07a829f270d0a6633a8cc106da1a4463980790531200640083cd074a0f9442a88df26e623e2400c80113b20f2cab849ab879632ba4d1d0f303a920061d28c6126e60db4b6147e98b862002134c6af1d49075630e8b43024a1fa40ea826929d6201c42a911f134506e60dc90d48f9306e43e448cd837223323a1c1b90e8500060dc80008f8306e43e0488183722202446c1b91119222e0dc91e88c0706e430147cd8372222a3e1c1b90f851f160dc87cc852f06e43e24269824a18743f481d5168609a414b49a3a97a343a14bc5b913e60f7455394bd13623372134c1d5168616e4a5e8c1d1a1e0f2493b89a31a3907560ea8b432aca201c42a89ac83ab06e40ea8b43074a27d46168c950b720db49fe885310aa216483a907111be20c44d596672b12063c35786b30d821cfca5a8cdf00f240049c0947f01f2194c3b78269052d27d60ea89f3168627d44fcc4c117f927d62dc84c124ee4b5c65141d59ab2311488f88570ffe13ac1ee85c3078248c4884820d0ada039c0b3836d03aa065430f817921511fa63f4861c936f52f46a047e9936e1fa24f9c3cb079232524dbcb43136e24f46b749b7ac1a2d0a3f4c7e9136e31842dc927725ae36524dbc99f0fd30f246ac461d8c3a2f6409287b30c3a2d0c5f387e92c1a2db23f4c61d17ce2d0c0928bd90fd2136c35d85b90b861d4c1db8e11259a2e0c01e85db136e2e94a7a94f3075e02f483f907d0dc219f426484e517bd26de2eb83d3076e2f9c26d86bb0b720f54160922f136e41c43d486e122ee0c224dbc8bd11ba4c7486d8b9506e22f0a3f4c61d17b204943d9861d024a2f645f38bb5168626dc5b685bd0d76136c3f48b831ff203d44c247e981a21fa24dbc753170603f44c287b317cd187630e8d9f024a1ecc4db49f18d76574a326c64d1ab124fe49f8ac2936f2d0c4db960d1b6127064e094e293df58346b749d9ac1a33224dbc1250f6604946308b430d7626dc5fe89d91686307436d80ef2dd12766ad38c2d07aa1aec26d82c1222622f446e9373075630e4ac28371263a302a4dbcff901ea27644c2c6eb120f1aec26d91310e1e0e141c190848d4b0eec35247ef80f657da352d4b5049256aa270c07b09c1187609289b71b3e1ecc092861d0fde26145a18125120e1a9447c49078bb60f549668e11007a0edc2e1913b2406144c292852322ee12344b8834929ea0b0489e95fa8d4b369c5a18125099e0f5470880c50d7617fc03d85810cfa27bc7ad8f5901ea1a9448349ed855a02ca3f7c1251992176c35d92431686136c70880c5198201ec3f7461d9686176c9218e11018a18744f6807b09aa27bc07e8d588fdf04f43f795de93df40046f5813493db3734ad38d68939342bc800461d9992187464a47eb8bfe3ce23f4c0fd02721fa43f5907510ea4b6432649b7824a1d4c6cf46b58b86418c062861d8b7258a2092cb430d6a26dc092861d1b8637544e487ba93d31a4439349c9ab3a23ea30ec1251baa26dc5a1861d1ad9) (ReplayFast.packedGroup 6 0x1d6c987860d019e25fc53b84cf0b662a2c48190b5156e0c2a53bc6ad084218342ef8615157a01948cd472d8ada033c2d989c30b9e28542bd8b550e5a2c1a4e1c97f019e140c2ef84d90b6615b44bdc57b1521033e92e897b21ea1b442e283c31386033a4bdd25d0ada43d436885c507861e7c3a8874b0d5a10845a5897a9387140c2ef86d10b8a16bc25489c30b0e06a4b6449c38bbe29dc552821e819f1e7c3a8874b0d5a183421084c7138623f453b837b147a14840678f2e969706a459bc37b165b28f47884a8b8af62a2a564c57b16952b0e3468726957b0f0c36886fb120642d42638ab7807e3ea249cc58d12712ad644c8932942b2cdc50a8b0095632b945798a1589a22852555cc5d14463642552c5df0a9e1234254823504460e3c1cb942d05dd2a8e7a18f51085a10ec79b803b1bf5103627384190bbe103411a811b247d2a7e01d8f30953b1714245848d00ae08cc2984a99896e153254bcb2d149a2d4a549c03b008a07ba548c5cf0bda2264a4a8bfb12da3282545c5cf1ac251624c1c3a313052a261ba94a695072cfc5998b0307960c0253ec057122129de1bd8a3d1e55010e17782ed0086104a53ac065221529be2f284f928763d3a533c3c1041929862e8944c94bf23842b548fd91fa28f652d8a3c9273139c20c893894b70db41b08bbc947b2f2c1b38d7892ff43d42e4897f0bca140ca418a05147a15b48bd848b091a015c2108625143a27cc11a8a598afe2b3a51ed0f5120a140c52c85c912fe179450287d90bbe45ec2458057084216cc1e69475147a22940ca885d05ba58ec5804321864218448f34a5992fe2cfa50cc195143129569ce918f118d29462818624949f4eec7c1975f2005292e1e68a4587a23552520c4730565169e2f793cf0279030e2d380c2946b0b0451a4211806e084251fc5090e7928f6312856b0ada1d6c5214a3b897a15aa51cc0e704960bb251ac3c12b35254616082e9049a2542517c4d92d7d28ae452885d060127ce0d589f29383037c4e04a298da242d24bfd10512fe4b5c2d983d30782140c2e391772906083448585df084628742b6970d05ba1d6c0ca91d0943b177c31291bb0ac1286637093c2942b17b4504c95f11311186031846092ff1f6488292d7195617944bf836d0afe0dec5044a0d8b0a2212504c3c10b8e083479587bd0f72149436888b292ff2dec2d9896f12fd2816adf88b293ff0e5c9ad841293f34dc41a4915493eb4dd491783d512f20b049cd90dd2cb205cc0ee81e926da037c00b84230acd27ce0d280169377163400b880d274924e68cd81ab2ae921be17482ed0c6a4ada3ecc7d90782218e09082ce8fb3520c49c461f89ce22120bbd3dd072a06a40bb861e881b139c20644e180ee04dc3d88daf09c204dc03b845716861ebc6228db10b9e138c9ea8d2889c301dc09b87b11b5e01dc3ec83d508ae2d0c87984e08fb301dc09b87b11686115c6d787af0fb11bc651284e30de11f663b38c450b6e3c8c6d88a7d2c4513862e782c1188a16dc2708f4c8de344a49e546e587fa4c52326c249214e0bb43cc95088c2f53d405d839b09374a6c95288b30c12185a22bc13700ee1ebc5a1845700ee04dc3d8849b07aa19342e490e5077253d405d86e489372d0c22b8077026e1ec424d8dae8c9b04dc03b845716861ec46d7849b07aa0b0432646e59b5e193648e84e19132444c657449b8b9e126c4de864c893716cc4dd4457826e172403b83d7247a4fac1efc5e30fb20f7a03bc1370de21eb403b40cd8f3214ca03bcdb1168604dc3788d9f019a126c03b905b179d01de04083cd09b6115c270858f0dca0db41f38853195e01dc115822d149e0e7c42646e5aac61d54364818f28d61abc062853310aa100c43a849c89c33304551807688af0db41f388590fda21bc3e884db0cfa1604aef807b09c2125c22b408187b20202066cdb11686367c066849b879a55c462240cd9b3e04dc24d8b4280ef175c26d836d28d64a9c429885901f203dc83a90710fda1f44a1387a928fe19e40cb86e70dc61d7444687c500ee033409e449b878a43743b380c51e46588c535849b07d22f3a24dc75f0eba136ca35885310aa216483888750fda1f449a2813d09c21b9433c859f0b32223424d886323ad27be40388552c751bc63788dae92fb0e8c30946f19b3e2d0c37889f313de16cc26c8c6912f927ce3de8d9f0de227cc5a185b309b2307c1d18c4493e704dc5a189f3026e2d0c2d984d907861b4485a80c50b9e307c2f6839f113e1fb409e8073011235f24f9c5b309b226642e785ed113241d48389527195e538cb1149efa0b604da4ecc3a10b391bc63788d9f168624741e688a510ba3ddc1f3836d17491bc609b87bd1b3e2d0c26c891d0da2227c45287ed10ba2764062963b0de204f44efc07301112766b1d873707ce1bc41b5957917292716ba08d869383039c00b46b9a1e6358a120c6b904820b5a11fc23f048220024ccd39b02fe266486e47858cfe4c74b0e8784936f06844d5c7f9000126161e685b720c125f64be8c1c85b3034c35f82d891f70cbc3c547d58da61b2c00f46f18e6e2f0a33cc6790d6e1c4a372c6e50d621c3a35ad553043104de09b8db2853f0ea410041378de20a7c3d9813683ab017c0dd41378d6a07e45a1813701de1b6c0ea93f51a8107560fc87d50d7639d209bc29f026e))) (q (ReplayFast.packedGroup 6 0x157e00283b500620fbc1eb869d0abe1df448a87230e4a370cae2477d800a0ed41f783d7072e0e542f287b5066a259402e95c522fa1e64174943b09f224a43be49658bbe3b9a34ec97b0b0e27ac4bd8091000a00c46ea87af0abe177c66e81f1185e149c1198965091a5a9c26487190d3925ee00283b500620fbc4f58dd50abe177c1eb8d9b00c647443ad897b0bbe3b224f5c005006237542af85df076a0fbc1eb95fb1e821c742d684a5278618943ad897b8ada3b2a396c0ad00c613e4555455f8bbe00141da803107de0f5c753872d227e5a040328e0f0e2e1c8c38f919b0aa6157c432472d9d4e177c00283b500620fbc1ca8eff0e5a27cc2468f4103b64d2400280311d4e0ed41f78eff0e5a177c4f9848d1e824a041cb937d018a27ac3d783d70a0613642d9897b15653d06afd87250e3a0ad4b8a84cc9dff0fbc1eb91412bf65a1c392871d056a37acb8a806b2b9a5652753c005076a00c41f783d70bca1ed4753913f2d02019470780170f3603048bd4ea7800a00c41da83ef0bca0f5c1e38eff228202744f9848d064e50ec2d98ea69dff13e4afd41358bde4f3c09a4d9b815a092c01a82ed0e3e366cad490f123a13b9e2d88ee723a114262848764870f177c2d88eff00ce01946e18407070e147a77fc5b10cce466c33584069dcf513c15a86610a3d3b3628194071d9202b2765c5cf1d9651fcb8987a69d9723d443c84d90bdd259639991910d0e2592758c5850b0e140c758848b049600d401d80371cca0bb2295cf310a561e7a021c5c50a064e74296815b0f32010a764c05f00c64c3a758d281015a018c55546a78d4e5532734c4190ace2a848e79336956717bc44c889b20ea201c55946e584921b922d8d0f10b612ace758829f15652aae2ef84c711c2473c2b5472dac5e3ccc87894108e0b106490c4667a21e147a2d8c51f0cc60ad22d3c5df098e13148fd848b0ccd147e15a872d055d101e15a82af0c762352018c0050e0a39a43d789150e461c9438e856d099e17bc44d80050e0616141b88377006212bc254840700ba0a9c33982ec880f237c4038585080e45ec2d885c70a363ea41a2824b15565504984440785da45ec88c85b10b8e0d1455594eb261100c62b684cf0bde22743ff889f0fda226c46f8585000a0dc41bb835b006201cc15082a705da03143398135084603ac30c95cd247a16cc0b381d91776436c5d64031800a4a7c2c2837704fa0b34b4380312b9a147c14d85a7278645d445780030c12103c1a28f13080e3bba2d3cdeb26de48f228fc27d056644641a2886a80635a1c06284cf0ada09f42a892931e46147c28d8ebb0b4e3c4c78f8f1b0ca600c2758cc331d33514c6c14e698e0a16146ea4e65a44a14d2707c41308393826159957f221d1f662ef84c5091a58aa382c00507d61f6438289150e461c94273850306ee0ed47048e0f095e5a3c3124e0f8bc24d6c11081ad083a27fc12584af05da158433994c69c13140c1da8377253e38245ecc2a717b20bb2704c5df2d0e03ac6f58cdd0c4a159415984210eca0b7c8f8491589b23c5a46dc9150a611c163ec80050bca1c1427c85030bbe2a848db88db095216bc2e287b491b70dc41bb83b5253e46fc8d08deb2d0e0a9c46d96ad22d137ae8df80eb1bd51c16281800507d60ddc6ea87051be210648db91cf098d093612682b29277177c11081ad05e11c161da85e1253e08840d6893b253e53a405c8705008255ca5a5c50b08261cea49dc0a1054e27fc11a80b905d121ae4768eff10d63c523ecc005076a24ec1f5837106ee140c2e3948322ee1f64106820f1216382439285df07e62d2c90481612b920e6c16f82b29c13140c002837707e60194ae495fa927700141f58371076a3754b1f85c92736437406f85030366025455091b724120584b2c82df05c60acc49d879e9be35a3c5504ab7a1c22adc1754ded88260e6c39d967f0ac937aeb2081b09bcb4cac89f93209bab17946e6c4f928763c5a6e1c06700ba0ad26cdc24b0561364e94f800483a33b2c76481d1039e37926b8c60524a535a6160913d015e00e4ada4d5da5720bb269fc6a32945337e1249509214d337687891750acd3326afd94ed198f03acade4cc198e60bbc0a186d499431a9c3804c7798d6293463b4b8b971618745ba4c7385de19041744c5d8bbe31741cd473b8e760e6a13ac28704ea46a262fc5090e76552c00f4c5d8e7615842b28423221930be3469656983f16345504c0b889e110c7184bff89ae29325f2c5c51e1d2f7e370966c97b711ec01d84828a6f0c2c29b872697b300d48b44ba788320224273921b08192d4e1dd94b89697140c2b0806d0a4d001600296a924b92ace5fb8ab3184d2c1e82a91710db92af69748884952315ec62e4a778b9e25d24e1c5b50b6e31524bfc5cf29b91cb631d8692819f0b0490340058bca4974067858512fe001427385030e5a2a82002c4e70b0a140c20c96cf11fa0dec51e840d000a102cab9847b1e4a58ac38f97808e5b1ee436885c507861e7c3a8874b14ed033e4bf80cf0e5a270c2d98b05166a2bc456485d1291a17ac56d8a8b91322a0e2c3895e9387270c78c8587166d1cb654585b30e5a033c2e785eb114a21745414a8b8e5a13642f788a510ba3c642c38a3d07cd1cb6281872d24ba1b441e185c50f3e1d443a586ad084215b42ef8561115e) (q (ReplayFast.packedGroup 6 0x1794162846b080e16344578e690cd65a42203c2c5144e001407985e5058a11ac3da840704f6177c904806b0efa443c935866b0f3616147b94407aaba19ac203446b81e60b1413d85e5055e0ad412582490d121ed4203847308d631b47348851000a0ed43be939d041e4682203c4190bbe557438288e119410b162ef80f3000a0ed42f284f907de0b14b8a921911c21a9c26342c5880e2452079c27b000a0ed439d82a7058a017407942c58e760b14002837704f61794396852f127211d4734452f812a5724885850b10d611b423a8c6d0a5d21ae20c85df0e0a131475885a68e5b4504396473b800a0ddc13d873b2d1e21aa39dc73b10d7289c6ea473b9baa179420c873b05360a8c904806b1c120c9c2c291fa8e7709f46ea84190bbe109c28185850ac2473c43542c58bca0b140508dcc858b00141bb827b237e092c89f8003058a106449c8e6912522902162c00506ee09ec8df824b227e00c416685e5043613e4a1d8a6f1bf63bdc55590f1084215441598f070d263c8c32d8623009d09ee00283d7076a0fbc6c9800507ae24ec00283b51b2617841eb8221035a4d6c13d841d06e21cec2f2824b05d200f402094350f6909ee2f0800507ae08840d69497006227fc2d9827b01420ab410d89af0aa629ba13dc031000a16cc2f083d7044206b44ff935b058a09ec15190f1135e140c49149af8bca13e4a1d8aa3152d0b16002963f11fe525c6c98399076a17841eb8221035a27fc12582c506e20acc6ea84190d1e1a2462f801f14760bb40208cdd0b0a26ba51dc7990f3628fc2aa8a70943351c4160829b04d61564a5089c12c8a0a024fac56d225522be19385ad091a24542c68419183e47ec45789f2922b13e42d884c6915f482479945098a12159a440c9f3183d03ce079917d05d11ce62c2848281ef03e407b87c486834a844e0432183be077402489f286130ddc15a4031800a00c418485e50e72048e1da9391245e4dd416083d50e76177c09186fb141643bc888856b03c61582091c123076a4e442ef937505820f5439d87b52cb227d41a0879b0b5e12ec50591110642069451d4739876a4e449ba82c107aa1cec8b991550d5219ac94c95ad000657ec4408c1f09f10d0616083b5156d0ce6032910c861300c48798005061227ac2f2800500620c2420c90f307aa0b043da96590a0609762ef8915024644342b58739218e097450543098062001491783d5076a179418486fb1416136419c8d6914f20df219cc29b29421c8c78b4309800a00c418490f3245e0f5416083b50bca1ed427c8cc9073622bca64834106860ce43cd937f05d122be1da83d505820e6c091910d0bbe1cec2e284bd1476582445743098bca0c243da86fb22e6048c3a44309876a0f54160839b21e648bc9f585c921ba4e6c19b911702c222bc54c830893d710642ef83d505820ed427386fb22e2570c8b98a0b0b5a048c1cd910d04ba1ce451d48af8bbe0f5416083b50e7616bc48a812309760d244578a0a922b177c8b991550dfe59cc8f9856a915f591412ed10d115e15aa0b0c5df18ba1cec39c81610eca10842b14031800a27aca4b891504ba00c41da85e509ce28643da938d144e17147878ce29433097448a84e7083227ac2c68005292e133c01885e5241a39a463681ab034a1ed450c8e0f1bca31da707c1df03ba478c235939c91b7140c46d91b6943316cc50c4de5891a20346e1c23303ed27ae48a825d09ce27aa6cdc34105d1338ead88de493d724542f287b513d633762548c7693d700c4906825d122a001401884cf13d6338c2f287b5253e0ed47348cdd237e3c2c1f782872d0e0a2c1ca96171dda37aa66ecce319ba39a2671c47508e6478a66ec37d1e165a1c96b8dea93d74a7c2d989eb19b7161478c4c79ad1e289a63bc5c522f531b620c85a52b9a473c8db4a198b9e17b444c907520e231dca52942727021d6c50c4c2f8a065c725c5c6352c212ace1cc8165082527ae2bf8b8a939b120c23e8639229d25962c28ba692731064555455f8bbe0ed4a4b89390e2e571212ec0050bca245412e87af09f1097648a84cf000a00c412e855f076a17943da8a790e461c944bd95c512ca019c8f1497b87ae525c1be83ee899b1824867425d806200141da85df139a02cca4b920d1566133c4bd87af0e461c9438e89eb099a573499b848d185e25948a2803904ba27cc30486052e6530be1b990952c5649aa4bdc005076a00c44e6897b156702cca768035015e003402f8063243254dcbc4962a93d750acb4182ec939b00c400285e5253e57ec267897b0f5e29e43928965241a478a4b2c5cf0b6625924bdc5e509f125962f6889b11be25949cb8ce30c3a31e24b2ccdb0c3a31b22afd5bb292e02ca021d177138100c62af8005076a00c41f783d7072e177c20c804309ce1a444b296811b86107438b919a92cb139c00284190bbe0ed4a7695fb0e0a13143ec8095091a2732021c55f000a0ed401883ef07ae17943da804312ca49ac3cd927f2d0253a402e80a90362289a4b2d17d00ca289a021c5e50f6a157c34e80430b0a39a2494d175221e19ac9e140438abe001401883b507de0f5c494805f015211b423a910b273637ac0214929ad0e1df42c685f1007a21464f985c510a11df620c85df1bd64e6c885806b0a061614b2f82b50ac21a24235873328851a7620c85850b4d) (ReplayFast.packedGroup 6 0x32aa39dc5b30eb2024c5be85d10bda229442e971f2d7e49745cf84b30dc21cea3acc0930a72173c5bf85b307a2293489694370bda298430e8bdd0dc2226444d80f502022b6c27790752946085c24388470e5e05640d087fb0a011cee002873989de1cb607a84c721e226a236ec1530f9111ee23d8ccc8d4f17442d985ed1136237c342cda526ca3492206c7f300010d1e1dd9541081a0d1a335c0a70e71157e274955c835f06b40d7827e8a530f3423d440d84920dfa1a5ca0126ca1b142cf92be812743d4206834b0a52024a2a5c3a108e914a62f088b5175e15fc4978c26881b024c2f088b506961cdc5b385b70b9e1032278ced517450d2e6aa80930bc222d4278834b0afe17bc44d8807094113c61a58ba10b66173c2f6889b100e52645b4892701250d2e002834b0a3631041bd8a3d09e213bc7cf44f18b6e13c228dd74124b913c65268da2894314a4620447b874a11d62bf836d24c910364c18b66870f4b7462a434ba6160012158c6bf0e1d09761d0914a843b052c0a781110161062e2f0888f0316038406d8107046a087a0c5c5e1111e062c10e8235020e030a0c5c3bd03160822108c41909de0454206941117b50586a2f8e8d072e06b40d7827f26fa1d62091c89b278a227a061c223072e030c51940e981d21282049c09302c231e459b809308321794091925c82c32cdc04984190bbe179492e84e70f72259438c871f0d0a2c1a091c4e7098e48643dc86f70e2e1bcc36e40938012179492e8093166e02243dc95b9077e048ca9f8cc90695048e2e493eb041e54b4056409f878a02562e493eb041e44bc63b4093a4ba177c2f28095166e02243dc83bf013e04840568039006e024c11040e9806a084204fc5df043d025692e85e5035a02541788b3701121ee4322803b185e152cb944095835e49742ef85e5166e02243dc80ad0c8a00e41df822301270e54a19404ba306012a028c2b1056a00e4056403187aa0b041da82eb252e0e6a004c00500a2002401885e50df6048c8b940318062001402885b300121becace89eb22e6173c10d80f50bd62264b0a8b0280a3014400480050bca0ed49c88123000a00241ea82c122e6455435486ff2532140c2c383f280a3001400483d50582179402895850f6a42841a18a1280a3001400490f32c7e171428183d505820ed41cd8c7702c2097454c84b922e500262ef800500a24e342c38093012a00241b9817501123b2412f80af0826005c27384190abe1f649be4009800a0144049809f0b0e1ebc2818c1f09ce10640d580090abe1c1446d409f8062001402894970b9e16cc2c3809f12be2c0a04fc8992b8e17b204ac005012601442c3850306ee027c04a954503121c7c5a9409580a2161c28180050126027c04a80a181521a44184409f8bbe43c4b8240958062001402894970b9e161c2d98a15070e025407a8b032b8e298204ac00500a20ddc0188f33292e173c9c685b30b0e2ac487b8b03072e257c402829f1f1a03140b3809e80a302840288503000a024c1da85df011202542c28a2709ce10648db8ec923361c5c38c86f70de6571423d870501d2442c2984095ab7202cc1248371012a02b4211806128220ac21a3c8df068d028602880050126022423a8585014111d61eb80b304920dc404a84f1035e02b2050c50301122e9c20684e708321c6423a405180a2001404987af00622d242da80a101e7086c9e08b028143173c2f5889b11be2ccc9cb8b4880a300141da897b000a0f5c1da83ef00620e1c2e785b30cd617acb86889b0eb600142f095e107ae024c02885850141014600283d70bc2578449d824b044200c422985b301261ebc2818703076a571c35385530e5a0a8c15080510e462a94176851b018a0d140798af28e5b3c5c391872517b20aca353c561095e3d3a335c5e1000a0f5caf08031012615b410d80a19276139c050840b2ae511ce3ad9436850b198c2b042758dc2557212fc039012902ae7fb9044812b00dc1fe9596812702ac04a8031000a17942c3920d0b661ed42e28f0f08e637545138285012609d412f81db008e30ba049c3b507d60dcc049409f83e24df44f94093a3c6024c04f81df1696307a142c0ab0b1a10642ef8095210e19ac14285608cd7106400280ab292e00c42d693372b8603d4267827b824e0f4c13d452f81ea0654b7e428b944e13e2055c095241a025401880050bca1ed428185c508e602ac1f5852f0b0a46dc1be95630da61c548fe40ab8a06177c3358585236e0a2c76480aa85170a1c1458661254519ae34d80b3050d14be34d80b323c511d68b894068157501c0554347a6320d1a239cb15161a11b62d98bfe870f0f4459442c58dd65bea13dca61024f2c245268afe81e7201caa0829f1679025613d8005076a03cc04a82c500ce5714093910f158203043078c770da90b1613d8095058a37540548c78858b09ec04a80f3000a0ed42f282b5058a1a241c384a908e611b43da847500ca4c6a23ac5df2b8a1f543cd966288db1064b4785091be10e1e13d80950832177cb40913f01e600141c3800d137609ec63c8094870f0ed4ae2919523350b1613d809501e6179427c8386812b0b146ea80a9012a03cc13d8005076a0fbc1cb869d08da11d42978e69221630ba297c4190bbe00141da8cc1144e57248bb8dea88d74464a4582ea880f107c34942c581e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc3f3921f093d024e00287af012502562738a0c812716cc00280930012173c04a84cf09ae13645708b2f0afe0f442f5827511362c2440388ff0b4d025620c85b30b9e17b444c827b0126002400283b9035a025449141ad8126002400289150ada06b213dd07120ea177c204942704f651fa091c5b30b9e17b42ef8929024631ea494c5cf0bda226483a85df08125294a13827b8b5a3142009c5cf0bda226483881272a465294370875b0b9e17b444c907504f6049c07a8013284d24560498009000a23fc077892912222452494c0930012001447f80ef0b66173c2f6889b100e29342d390e9122b161473845a795ee5264591433fa1d239ba0d6c503236e289c2e283b907ae06b463b909b091a0b2c11a839b0816236cb3f833f0a59048e35f80d3250a1b84091409389d20014a2e8419122a135c494856d0b4e03d404983d107a63262049c56d0afe024a494c4d70b9e13a4a2e85b30bd62264838852919320f4450649278afe2de248ac5b31229248e2d985cf0bda226c4038923149a31ec40d8bf292473224a4c8c00922b173c27485ed113214a4002945d191e173c27485ed113214a4a2e8a4d196508be11795029223244406880d318252446a0b8aea921b0f445bc48db8b8a272a3f9c4d709b22b820e0c1c112191cee277873a8de71bcc3f9452b808a14aa435c5b913e103b607691c490a305fc4ea45698b6e3a02025c5690095010e1e080428f7f1b3c561477d87764d32382d45d13191b0631a892a8d3b0f0c514451b80121382278c45715e90e7691782c107aa0ed46cd43698bbe5b22167c3cb1e010a3e1e186d10f3d08463a587510ef9075e375851a81272e1c2e88abc800b00142688093099e0da410884f1059e16cc2bf836d051e075c94e8cc4851f0db42bf85b3079a0a3c0ebc5d103ae17aa147c36d0afe16cc2f2894f17f6173c28d9475051e1b8444e83a10f9e21ac64142cfa1ea024c10883cd06d216cc00284d9099e15fc16780090b9e0a3c2f583a1113214a457e42cf86d2024c1b6857f083213c42d98005099e0b3c2e8940505ba0a3c2f580f5032a0e7444e87052aba1b043e787170eb6546c3cf42cf86d2024c10885b3129e0014267851b0dc20b3c5fb44f18126001426b83690b6615fca3a88a510ba214223ac3c907963262108c5e50f720da42d9800509b21344049821108ea002458f821b079a173c1b683a10dd111d6493894f1885084623a8369012608441e680090b66001426c80930b9e0a3c1d08b1a8423161410844758bca1efc1b4800509ae134404984752876249c4a78c5a88eb0da42d9800509ae136404984cf08ea002459183cd0b9e22ba23ac1150d390da62d9800509ae136426885df0126133c1b488db12222ecc56e8b810792174423a8be3074a256428194950ada4a7223ac3c9170211d42b6873b12be2dac42984f106025d045e0447588ea46941d18b6a92230da49e08b7c91b72f849e08b8686d300142688bcd11b616cc00284d9099e2ebc1b48ad891b7001426b8bd2900316d440048af87420a3a400c3a5051d1f662db83a30dd116ae2e888ef1026226ca3f9381284e40042f5875b0dc2065407a85aa8f570ebc36289e48a530f4c294473b8b92426c3f982cf878a4ee416787d888eb0f4423a912a8d83177c52f4475a80a1b8407a87d881270014267809309a216cc23a454b8afe09d2294c4190bbe41d48388219042e03d40ca955d11c21b843d5856a88eb36742e784750afe14a41e883d3192114a62f5889920e2283223ad3c116fd09d6a02912b01ea09d2049c00509b22cfc00284d11b3a045400284cf0126134426c84750b6655743708a450a3715fc89544758b662ec456d8bd706d30f4408a955d0dc227d41084093800a135c6d140058e761b0423a8539012616cc294851b06d20f2c2e885ed114a217432a8005123e354a002c5d10bda229442e83cb000a247c2a58d14800b5cd400247598d76599a1b4c5b319360f342e783a50bda280444d88a518f6237c42e800501ca599c32a83e30d5e32341b4957918d514a65dd910316f1146e2d9851b0a5217441e585ed1132226c452897f20ea201c46f885d042e1d643b98c308a5314a464d451b915e2de223ac4750e6e1b0223ac4750d821cec2d98a77120a2eb223ac5b30a721cec3608801079622bc2e885ed1132226c4529075100e217410b86550eb2309423a83a10a36304a457c3cb0ba2252c5b185b30bda5afc44c889b114a41d4403885d042e4164b97825b02a6014c84b802b019626aa400c6c10e76024c5bc85b3079a173c2f688a510ba195464689ad120a2fca360c73b0126173c5d88c9107a616cc89694370bda194c44c889b20ea201c46f82170332065c4578d671402342c0028d67145a1d749cb8d4d0d825cd461446c1a8a6508c06b80cb0d661b0440048af8e76024c64883d30b9e16cc2f6889920ea085c0ca94370eb644b43708a6101ea22bc61485c927860ffc211965f2136015c24688b583662442457cbb10b9e16cc2f6889b100e4974a4c8a17111f342cba08d4c8eb30e8c82c81c127f91cee3ac87370e7521ae3688a05131e1c9a428c9ad18911d662d990f50eb2173c2f6861d1136201c92e87fb00122c74a4c809f15e11fee2778f168fe71bdc02b871711651f662e4909b098e24b42108a7c8efb183430a47598126) (q (ReplayFast.packedGroup 6 0x49c5fb85cf196a15f4659881b18fd15f62e783d5076a0b04a4688b51939049e09387fb107600141ea857d0726312c0ac8c48824f1fec41d8127000922d6ac28845aa7a532436990a129ce0414087896a824f0f5409388991136444c4038393058252646968d2f02b3135c2bf8158824f17442d985eb0bda4f0409346b38f5e300a2e5c1170df6157a2bec5d10b66444c44c94910bd615f42e543f9876216cc1fc42bfac4a0ec49fa857f0b66174452988991136201c46f945303fe4244a1180cb091e05a43a086b324b6211428082bf10660f4c426483b8f1a17943da87fb800a1e8c1ea81170df613bc9f287ef829605343d5c03501e11e8e1ea82c125e9187e95080168c33135cb5c454ba8ba2de2239c5cf0e8e1e8a229c6bf18cd0d2ea4c80d92bdd09d61d786c529320364402880b2b96213441d92c8831f02641594135876e03944dc931f2b05004e26884d9163d001600285b3002604d426784d709b2063c1668275069650ec5ad8b2f08e6177c9fa88dd11ce2bdc83a88790c32114c584434b84ea063c09a84d900260d2c59887ab15a90d2e13a818f026a136400983d11692086e2e783af26ca1b1446e846f20e215b430f821a84eb063c09a84d70026001413a834b1aee2ee49b2945d11ce326443c8a52869709d40c7813509ae134426780130b6600141e8945d0696173c2d983af26ca1b1446e88df08de41c42d5856d110a330a13ac275000a063c09a84d1099e004ca2e85b3191e0f4c2b0854a8c3317441e78219042e17ac07a8195124509d6002818f026a1344267801328ba0f442d982750ac3173c2d983af26ca1b1446e88df08de41c42d5856d0c3e249a0c7c13509b2063c0048b1a831f00140c781350026517426884cf0b66323c1e985610a972eec2a58d6a8ac3134426785b307a616ac51886192d36158230cc3d31856152c5b145cba782316a1a5cdd317da152c666418f826a004c00284d1099e16cc0c7945d04eb09d430c93c10afe2f8a13accb507a209d46d6418f8696134426785b307a2063c2b0d45d076e15842b6945b0a0651848bb8a1d084609fa2b0cd2704ea31fa1a5d69b031f063ca2e856d07a2173c267857f0696249c2b08b5c869713441a593c116d5158651889468697133c2d98a310b55063e2e784d1099e16cc2f5889b146251742d98bf70b9e17ac44c907507a244ac370900101ea5574621413580261fec09a8561031e172c069834b177635dc35f8d770b6617942bf93cb27a2226c94280f510ea1b8424f8487064d0d2e2d9834a8b97063c2b087fb002600142e58b30831f158409a87fb0012004c0028b171736344c68a960d0d76304c9e5889b113e237c3e8939722924c74683873f199e0dc428185c7031e231c9f845618ff604d42b046198afe2e222e5d3f526ca280447385cb0ba221e42f78a5908a64f2c5664561801216cc2e78a4d0bda226c403872e88e72d6c9b28b22826b04d43fd80090026173c6848473140215fc5dd447380261fec00481350b9e342489a8d5e826b1fec00480130b66001430c81350fde11cc2ef85b30b9e0f4448e8899113641c4403861f08a615849df9395152115862bf8b9e88e7177c10d84190a060f4423985608fdf186478c41358c321fec2d9813501e618742818927236e0f442394135826a18643fd8009002616cc2f788991136227c83888df0fda22d430e85cf07a22e4c30f892f272a034c5c487ef198924be3ad8c8b272e31f428185c70d92063c8db8756916b17bc44d88df0ff60024009892e826b1fec00485b301de04d4079861d1272249c2738e6e8c3300142ef87fb002615b430c8453001222d42f7889b100e16cc49d93bf272a312a49dcc1713c234ba45ac0091259186645a8618925f2d249b28b1a916b00141db87fb0012177c2e3820d29ea123490146198ada04d62f7889b11be1fec00480130b6603bc497861d116a0f445c9912d0eb6186449c89df026924e606996fe8c331b8407a861921e2131c9e184e722825a1a497c7fb0012004c496cb4915de4fd458d492b8afe2e1a494c41904f5248e2b695488d9f1b3ca6c48b5916a4d9449149158ada257a3fdc7fb12291ce62d983cf14c244ac3708738924f15ec2bf8b8092472fc463e8a1716ed2456009963e9223278c75448ff894e597a3bbcf290eee3d4245acb8919525c2c601448b97524d945f644098d761afc5d5433f8d761afc64541238d761afc6974013800a1ebc00940938fce09ea009c0930b660014009856d0b8a140c093833f07a250dc2ef81230eb6158425e95e0867f15fc2bd8bb2824f134426b857f17c1048e2b685cf0bda22644af8927149a330c2be8b868027024c204943b0bde227c3f688990bca13e40028013024600242d988ff0fce09ec6618127170e322403d80d30279048e2f7889b100e0024077833f0b4d004e04984092876179427c80090b660014526848b0b66293400488ff0fce048c00947e7acbe12342e2909b0842108c02b88b4891703bc4888e6e8813024c20484d109ae36aa204c5b3000a5174204848b19651cbe62494991a59122e2e285cf0bd6226413d895f25263c5a204c5b328ba0ee45268c8f02b316cc52685cf0bd6226483a81290a7252944949427200210840298c77090e06b40ac925a835b17142d985eb113621d4243848b24b6015c397879f0a02) (ReplayFast.packedGroup 6 0x17b42f584cf2246248c0ccc111033112863d7889b11be11ee6d993651a510afe23d8005057e3104a2e85cf0b661e8c62285731cda17ac5f8889b11be4d9435942bf88f6001415f85690b66173c2bf85eb1136201c44c907102260f646cf84a12c3243ea2b4d45d057f11ec00282bf0ac316cc6cf8e6d19550afe15f8b8d1136201ca4c85b31cda1e8c63f42bf800a1ebc2e782f50b661e8c2bf85eb1136201ca4c8c85057e350a2a3ce6d17ed11ee2d980050a8e11ec2d980050b9e15fc2f58899113641c440394990b664b943d785612b6e223a2b0d4990b664b943d789c51a6511ee2d9800508f6151e2e7857f0bd622648388c272b6e311223dc0050ece11ec29bd24f28ba367a23dc5cf0b6615fc2f58899113641c423d8d4709f756dc647447b9ab236cc6578a310e710fd63b08b9283930e941e685cf253a247c4ac885520e2237c1fa952683830e8c2db85d1079607242f586e903820b72204c36d0742210a037c1170df6131c910806f06150ffe85888dd20ea151a193c5cf1035093e35f8dca813f13ec43e4093849e0ada002c00521e6027c0498b7c84e348bc1da82c1073a31cc8708d5d06fa1b5414d86a11415086eb5d941a8333023c0a6415984e22d82049c19924ba066404f821b0fe6179404f8199043600242d985d10bda22640ac889b11be0ffc04985b30ba217b444d88070012027c19343ff8db6122c2048f528437086c44c80051136201cb1f83d522260b044638327973e52645b3421b8ba216cc00285ed292217ac26784d10ada2f8408b89888333027c0cc821b00120c9c26884d927822b72193c5d10b6617b4452885d173e5dec5e54271aef62da210dc21b0e76001404f8199043609c426783270f5509c61ff832707a617442d985ed225a298444c889b114a1b8407a9075100e21741859427293206545b38bcb07424ff41388a5a87ff2e7c193c5d10b662554481869d0da2031419384cf022e1bec9dc8536864f17b444d8bcb100e5cbc5b3421ba1ea06660cc809f0f5e086a150c4d91401086e00485d107a62e7c15084d904362b8a0ccc005013e1ebc0cc8327099e13441ff85cb17c50ffe1e98560864f1744150ca0117a906663d18b9e82731be45f5412799121b1466640f38f323d5a04fc09f01e624bc49540f38332136444f87d10fda226c43a809f024e16cc2f282a10272049c00480f318fd0a8604f80f3196506660798127160503ce04f819901e504e606986bf093e04e40d6c70f090e2f7a0ccc899012658fa0acc92909f103ce0798899013e049c2f2907120ea40049c080f50dc209ec1938419094a3322079c09f0bca1ef4093809f01e658fc44c80090bca41c49c086e120ea400407a83b70b9253d486e80bd064d03ce2e8889b100e22648389075013e049c004800505ea14e42f285a709ae509c800938128fe06540cc819701ea1b843ad80f307fe0c9c3da83b90359027e09382a1024e00242d9809f02b211ec26c8737195511ee58285cf15fa0f344574159813e226c46f81270012056426c87af2d6d056604f81270f5e00242e78684813f049c0ac8009013e17943dc8159024e0edc00283d51132444c16380090b8e53d217fcae501b22bf20acc12702b20a862e785b30bd617b426c80f282b3049c004889b100e0564b8088ff0b9e13643d7868482b3049c00489271132049c00480ef000a0f54889839307de41d48388aaf05fe24543d7800919b624b4b4382a10165049e09385b31291049e2b488a510ba226c46f812702b219ac1e68655193a11ec26b88f888f724141e685b308f61d6465a4569824e0564335856900091a1663f8a01196915a6452885d079a195464e81170bbe1bec277935f24464ee424686f4824f049c0ac8caa89ff0424087801682b316cc2e884ff0ad219ac47c88a510ba226c46f85b30d0a0f2c3ac977b0caa056469789051a2d056644d88df11f216cc3ac88a510ba00141e082c101ca05641e586551b0655648538cf48d0b15a433588f909ae049c34286a7078a0562342c1270cd64c2c2d9868484e31b24589827f04d609c41bf8dd719c11a1644d894711be1b2407286848ad319ac093856892ab039434e49479136237c6d290db1af115a62f2873b0f71073ebbd8c1683930e8c0e7856927fa20140e48a62839f41641d18569039e4ff247fd24506da23fa49dd77b182919ae093866b24b924ae2e785b3125524be2e885b309fd24aea48892b0bd519ae093893b125e16cc2e788ff2db6251c403889b0cd5251e1b69244925f24ec09385d1000a16cc49385ed099e1eae08b85df26be052c0a6848d0f55249e44d88070afe12841b6892e8cd717ac2f68927099e1064348866a9277049c49d90f52e822cb249dc127000a0dfc1bd81170df60224150830a925f17442d985eb11362294403885d0942096c42183a1182d23fe2bf85cf0b6617ac44d88a5100e217492283cd07c6128c2afc3a117e10d8e0e983632345049e00281270abe231e1ea9773120a231a239c4d708e5231e1be83d52ee6248c9b8810f293a23fc185455f8bca157c3da4835a6161ed22afc00507aa049cbb981170df613bc911855f029a0c2c41a923c826b0b04463813507aa5dcc1db895514321c5c5054923876e51848bb827e918f03941ce48b58e3a0c2a41dc5ed099e1fee08b86fb270d049e41d80050ff6))) (q (ReplayFast.packedGroup 6 0x29c1e6826124ea2d742a3836107460d6c1f28b7b10aa166c372454780ae13cc0538261079a2d748f08e7884c304a42a3835b175e175c1e686eb27062644479838507460e7c42082fb16ca098499f454784260f3448c8b630b762a3412d8e7910a6035c83a8546853b1ce414e856915c22e5c5ee83cd2ab255c44298b7120ea41c43f49329170e2f9c4da94268e1f06544d9456984e20a7439c873717960f0c1bf87e90b820f3438784db0eb22dd439d95590cfe214c42c885720e21f443e793290e224c743c280770f421abc459873f0f1615b42b4869b170202cc03e8e2c8eb30f3439d86f98df20f9a39dc36b171d1c3e1e68acf15a2556437cc85320ea41c4a13932928fe101e0ca89b300ed0a765e98bcb04e21ce439b829d15b2136c78b429d8fd20b041e184cf0bfe1394235829d17023c64789870f0856101c37c8f14853b4424062829d15b2272439d80f5080e23545f5473b9e323c6c3ba8781211651fa39ccbd3264e1cde13880572492139402b46b387861e7cab1927c867b0cf493e46a187861b4c31b879e80af015c5e684d31e2d015e02b85c10bfe1a8439b8f190cfa15d478d80770d66198c33089fc8e6f17fc8f5470f9e323c6c2218f128d4346f435046f5a01e40d42228e4a8d670f0c34992870da6251202bc3c3058211ac35986f50e6e015c2ff8f370cfa3d4434d829d11aa1a4c332866311fa0c2c7a190a71f5210bcacb8dfa853b0f0c38740578dea0f0c160846b00ae0a7407595bd12421be478b429d87860b0423590b50f323f9416082e90c2211ac37c892101660a744a882ab054e014202bc3c3058211ac2e080568e6f2f5c5b595eb15b91ace8f585ff022e05345e684d311fa1acc39b869b0d260ab4536473789a6594a359c6ff0d66131a387c6d32365015e1e1870f0f3e0b2402b470f8f32530c3ea46f98dfe19c486146f589a6136c56e46b9a20e5a9478146a18d422eca359c67106151a9e95981d28d432b745eb893d16d5122e5d883cd091515ce2b98bb089172ec456a957116c509c63da87b704e22f543508ba909164fd446e8b7120ea41c43a98b87284e43e4a3f819513662f9a350cbd504e21b6c4d84685928604a417a92c70a6e2dda1cec39d01a603445b0439d959a0364569427197a62f5435d85b9073a09c434286a11c221d4c0628acf25e22de2350cbd5073a1a1413886a10dd62b64b06890716ba03d47fc46a195aa58345b1468584e22f5435d85b9073a1a1470880c50d424bc45d746a18bae2b54b4e83ab25ae2b5a342c68516c6569c5664685ac1a1a12138c6a104e21a9c3f48b7c8d4f43cc5ae427197aa1aecaa780c504e11a861ea8bd520e61a8470892cd01be0f54bb992d70a974dc40d9439d97a64c9c5ea839d0d4e152ca2e8b5c8a97265446e90710a96567ca2e84ed236a2e0a353cbd5073a4c9c09486850bb613b478b84d30dbe2daa342c5d70d760ec44ca954f2d3a237447380d7129641d43e9942720021b7440b439d8d764c9c1da83d505824b1c917835b0d422d741d889952a9e238c062884b21c20e74174868516f51a868648b668d0b08dc1728745219919ae068945120ba288a2e5c153119915f61e48e8a8ae70d845d6456989ca22122b0c2b92225151e5bc894b0a6f509c36e900089670f3455344a19a62526462641c189ae070440d44098706512a0e0c6bf25b104d609a83dd0b66001429b81350b66151c0e041fb87320e4c1a941c1838204d400285b30ad2102469441c1894204d42d980050ac2151c5a19741261616cc6d884d7096629343708d5903f631140e08cae8ac304d400285610b66151a2b0c561168515a642d8879129115861e685cf129e2004b4d8c62894304d41ee85b3000a128429bc12909b201dc3b0897e894304d42d980050942151c29b8b430b66253c4f38c3907424c2c68e44a1826a16cc00284a10a8f15cc3b08a4289430f342e784a10a6f16cc1cf89e6894320046cb4489963a5264578447b8b924fac1ef939a85634d9457c4135826a0ac400285a685630014270413588f604d42d980050b9e12242b088f909ae0ac42b985e7113241c429b42b18d72135c51286eb11e61f44158969b1a65122623d813528ba173c00288f92922226444d889d20ea21d43ff85a709ae16cc52683b7025200142f28d5922ca0d6c41a8caf09ae16cc52685cf2002509c5358d2900a6065c35f95071b6643749cd80c502ce127c24e857f091207640818029052e1f8223dc4a108f604d4a2e85730b9a16cc2f5889920e2368c29bca2521e63552250c47b026a16cc00285cf0942371462784d7103617b45268d331136358c40383d90226339416092e5060e27446c344a1a8ba11ee00285cf026a16cc23d8e6d195616cc73685730bd6226c46f85471966206c4ca84d7149a31fc65a857d191d11ee6cf85cf0afe32bc2d985eb113241c41e99405270236c462280f50dc2135c526881b1ab245cc69442bf82262dbc6724135894243cc00282bf0942158409a81130ffa33942d1923d21ca056c13f805f00d622d40a641358f5e04d42d985cf08f615cc2f5889b11be16cc7368cb526ca31fa23dc5cf0ad2226c46f87af026a11ea250c00509421d9c29b44a18b66001425085cf0afe17ac44c90711b3e39b4adb8c9089430afc00284a10b4f1d9c92744a18b9e5a6c25085698b66) (q (ReplayFast.packedGroup 6 0xc0c433457d86c215ca12ec25d1ab515ce1e6948e84bb34ac02b825d1daa151e623830f1afd097612e8d2a89ef028c2a3425d80ae1ef412e83c9064613da2b4c23303dd151e27792748a8708e4678425d86c2587c12e885320e2150c6d796a11961150e9c0947f0dc2575c62385c9078a083486e84ef2772219a18cd071109a51fc3ae831889ef5934a47425b84b6045407180970289044e160811281cb03941e0820902e625e449a8145098213ce088801687b30b0485a82e92c2605121aec0dd020a27cc04581f485f313a40a64295822e0a4e274921484b7517c74683970346069c3108105268108f60828144837316ec4be408387460f3412d885524f20f62000c3a30bae0f341f282fd10a6215442c826712ae41d483888310196035ca138219270251fc0a9805303721bbc37682f705f21f1400087d7071a1cc444687cb047a0d7414a82930cf6020a1ecc5d7074616ec1e6825b04aa0b3c546885301ae054c83a87c904310afe15b84f7055d044e67283d90226068c0d382bf020a13ca27ec08b002d13de33284f7221d01c6088807089ef1a4c0ccc4e9033113ce051814489830b0c9a044b39a564d9c6ad448b884211562c3922888a30d543cc94ac882f10340b8422d845608b4426440587a624321fec7450756492a1f8d0c126510ef608290e3029d0e163629365297623921a3c52522750cde1cb945e8607043ca4e826b11690a6608893b6845348bc16083d52cb243749f5939b02ba0cdc4fc89c080af015c5e887b3045109d615d827484e31d845f4422997a2015c138822905322f2a04fc5d7013e525214cd59d16fa1bec27582c10f5a2f542dc8299074a0d1c39d93870606232a1a3d113061a214c46e80f50ee6455a14cc5d7074a1bec16087bf053228f44d288cb10a6215413690712226237c3569351072a0c0cac4875b24aa0d1a14cc6fb224e0b0414c90a70d5e0314b33954f11d22d9c42e811d1382269434c835b0ef908a61148bca84c31a0403e8ddc84532f4402b82710452098439d959884c31eb41f883cd04c216e456c9425070a2a9c39f86af07fa49dc1de43fd94720f042e19063041a037c3cb839705322cda1dec3bd16f50fc65d78bd50b720e94260948121b61e543c98ad70d5e1cfc1ded4d70d490e162dc95712bd22a9c93b873f0d5e1a945b2422997a2015c1148270868f1cfc39e422989ee1eb41c283bd264e08a439d83cd04b642ac73c88550d5e1254aa083470702011c7f5422984522d7a1dec22917310e761b582fa868f0e941f1834710a90e163d68bd5074a16e41e68385073a0314133954f1cf2203c357835b11d21e4c39f945714790e763d684f717aa0f341c2839d147a0ef473c439daaf20e74357835b21550ef651e837b21561254794439d8492429c66f83f107f90e169938b6685fb0f34a8c42fb8b760f3473c80d70196096c546885320ea41c407dd5b701f50af61cb846a84e32f441388056853b0e4c16394f484e32f2c5cf87ad17aa16e436284b282f30ef4a54817904fe083a122c823048909863d68bd484772044a71415981b25764a4c41518b7215f202bc05717a1021e043849c80af09c43d8827100ae2f4c5e58b9f02a2265c5b3415182a2056411d80d315b108ee1d083cd07ca21643e887ed10aa21d442990710d7e3a9456a93292bbe136c09e807717661274039840304c105661d086bf21ba031475283cd09da0f94429885920e21f4499495df176a27745d94151979605640a88081079a08ec5bb8acf0d7e3ddc26d80d310a6215442c907110ea1fb43e89329093a04f4aef8077080601cc1308b8084772e7c1e686bf1eee214c42c907520e21f44a13932928fe577c0ca80770eb624c45e64151810243741e6815116ee1afc7bb885310b213b483887d12652577c5c189dd170105461e681511eee2e7a0a8c3cd018a04a417a885310aa216483a9071106e1f44a13900126524e04a3f80530dc61b9c3ae8b9f0d7e564416b822b057a040c3f087e511161fe411d86790342133c0a8827f293a2e3a0acc159079a0bec7bb829d07c90bee1ce8855100e2d9c133c5bb2e5d05669638267079613b40ac885310aa216483a9071100e1f4499482fd07460bea17ec5d716c22db435f85292bbe2daa17dc5bb2932255c100802b0d0905661e5963902b10a761d18b6084cf2d744cb8b7680af015c5e9422986d6566207dd4272002054c08089b680af015c14e80fb17622e44375867f1e3e421c78d40fb8e6e015c14e9327175e2b6426d873b09e5015e5e9829d04e22f2c02b932709162b6426d8baf09e61bac26d83cd264e09f42028bcd082e115cacf85d30ec223c447988f713224bdc87388410fa221741c286b70d621c4433b82fd05f61e0407d822904ce1964413854309fa222a20bc4e50b1248c45be44058dd6136c1e6867d0e2222f445f88c1119241c441f887510da21749a2959f0f4a0bf4b93859f0b321de43ae875f01f60e1417d822904ce20ac4168869082e1154228812b080a127c358860289e71bac1e6932707ce214c42c90710fa2567c3d2871100ee1d6c33e8bcd083227f2245c057264e122cad3932709e60d6c756857289e70f3437c448b95aa24641ad83611d5a2b5a130c4e50b1255ca02bc05704c2122c279893d16cd13ce2728acd074626442e989dd00ed098602b83c309e6) (ReplayFast.packedGroup 6 0x165ca2346b78b6604d400281c917d209c42b88b928d670e84af846a58776041c9ee80e304a60e5c17443df874616dc0dc8aa7092a44ca086d09526f6038406d810c824b041c0c281070352025c0f7401d803a352c00e812507be1a941ee85b317ca1b8c03b46a5826a2b521efc125003a0c445984125803a04941ef86a5061e1acc09a8b9a8d671a941ee83cd1eee214c8389329120a01da352c3dd0d4a25cc60983a1079a0f94429907126521aca352c6a5026a2d8a352c5b7074626144f38b9a824b00741ef812484431adca3641258d4a1bbca3381251a2a16d41104125879a0e8409280050b6a04dca3d8bba8ddf0c4461846a58b6e2614110c1c91a29007600e822116651a6609a8ad6803b088400e83dd0d321a9428d899909b228f491646a5803a088434c83c507d208841e483dd000a01dc2e681350d4a2e7234cc3df0d311b9e2d986e38d6e413234cc93d182a1a64b8f401d844200741888b3c803b0884371851b003a0f041f48223114a217488f83e706da2f2200ec5cd079215c433d801d187d1b8e11083dd23565c9c34cc85b10f22472111c5b320990886110867f04461a641efc3dd001201dc2e685b307be17ac35bc89920e241ba1efc3dd07bd1ace5f280768d330f2418783dd0d32173c2d9867b0b3a0e84574469997ca0f7e2b8807684474b5c11083dd0792001409a807715be2b342e6867a84431a6433f8221061e0f2428d85cd0eaa15c433d84d9245a0d6c1b5950f0492301a110c6990cfe00242f297410bc60efc2e287552ac64ef4110822326b6274c38a949b06ae06441ef46998cfe1a6418783c907ba2f9403b85cd0ae219ec26c85ef114a2174b8f8c168d5700d48c94699a5ae1a62352c3a10b665baa34cc3c907ba001409a80770b9a15c433d8b610b662762092c5e507ca001442d812510f24132342d04d026d19fe1ee90f48cf716dc83c46798b0e370a16dc6c501b20b6c9b244b58c9a12d233bc067098d19660038003037519363268c0b0de9193621e8449089638d2310cf5b1c020734763461f9d863ae40e38de28b47392cb7084371c7912d6a7d8e488513395482182891f310cd67a98f63087e3cf2047c09b011e005a018c03128ba12d215fd4491d1909be260801682f3038ca654031806205e41e184b504de0b04ac283d5108909be0bc84b5006209bc3d78cb1152a356c15f8db484df0dc419a831b04dd0cd61b88335072e41b2137d5630eaa19349898105063a02343ea826f267d12d63de80312e8205e2037c76f1e4500c6037945d1afe00c40bc806f2616311c25a83d5058232c42dd91132d2d12d603787af1afe05e4037930b006251746238d5b1b6a32c42dd93832a6a4b92258c663098d01be03787bc85f71b4c3a888b280df00c40bc84ef037a2f1478882cb070100c601887af02f200c4ba0817900621b4417d890309de01ba17dc2fb1b410b2e36885c507b20a3c3a882ca87b317143a5828e85971ab4306925080631ef402b8031016b0dcc165407182ea01c4045810480e303740ba89f3241a01c4082403182f202d407183c30f7a015c1ec82c107aa4e4408b90fb22aa1aa4030800f029a129c258803105821b4c3cd896b22a6596224dc5c50d650f666da81790f7a02d4a2e80c52616356c658938311de201c6bf8c47075216ec10042bf8dd61c3433f8cf0816b05e41e187bd00ae0f643de8057057e05e4935837705da0f0c17782f91a021a6c05a849b1b6a1bac6ad40b58786025c04580b503be47b43cf85a51565126e0a2814f096a3d9215fc1790d5e1b4c3cd8db500ae1ef46ad817905f251742b982bf1a0232c4375870c857f177c2608377014605140a782bf022212a4125861e87b34e4408b83d885f30294a094107a7be05d4083410d8c4216942d18221043e0e5408681070dae059212ec0970c4105e60bc8d2a8317217c0a5417983161ebc0bc418b9b42097432c81bd2a3a0f3417c818b0935196612e80572d4215ca12ec25d1b41180e27a814c8b3f07b42cdc0a31a05097612e951d0b3653e417c459ba5ae126a2ccc6fb1551126e0bc87af0935158605280971e61126e24d825d837a0972259c10927c9097612e8da0893705e43d7951d21510be6a478c4682f305e46da42cb877255f41f7421b814e0be20c5c18b0ae505e60bc945d0f7905e6695821b02f20b2c1a5d3750f790b2e10d8179061e12ca10dc17905961ef41dc93910696086c674434b99e219fcb388ee51e350b2e0bc905b096505e66958cb10f7a05e416592d707aa0d2a0bcc2cb00ae0f4c25985c902f2175c6ad86bf1a8e0aec37590d7003636bc5c284cf01ea108c0ca8aaa85971ef416583d509360d2e1a58c4689372f446a388c71b5d0b2e3de805709664e6c86e85610936036c6a38daf07720fac1cd82cb0d56597a2b0cf1106ce35fa1a5c3ad0d7e52641a585611009086e35f867f1e3a086c78d45898e9a257227bc2bb2e3e507cafc44b38966311a19bc5bb20c90beeb26805704ba4c2c3de82fb0b8a1b4465884f7066e1aca17dcc4714e60bec6ad45478b8a1cfc14743038ec24b4cadb425d9a56015c3de825d0606151c65895510ae71d9caeb8f228a8f015c2a38d7f29322014838805728fe2f94aeb43039a560c8cb26857306465934181837920b63034ba692631dca1bf41434303988e17241e2820d21ba)))) (q (q (ReplayFast.packedGroup 6 0x4fd45f440b58266054403885e5056202d43da42b1826a11b45f3407182a200141ae82b100e200141b983b30b360fba158c01b02660f7c3d786f1001216cc2e58b1b0b66177c2e583cf0ba20014158907520e2085c8dc947e8563201446e949905610f7e002837307661bbc85c839507be01c60ba8089012e022c051807087bf0f7c00246ef8f5e002437886ef0b9e1be457e89e119151be69fa83f516151bc69c680048ddf2b945f8939518051b9e5f88c0107a2043235bd43b09f21dda2cdc39507bd0d761ae800489fb05d40c0937b01b6038413f89f3011607b227dc3af0b350f7e2c3818909f50f2604b84fc86bb17945f287b484df225c0fa415186ba01dc92e8133003609bc1c386e70ba20f242d981290d6e519c0a886ef07be0e8c0de85b3157600048d28cff1512373a377c1c918c5054635b85b328ce1bbc0a88ed518c51bbe0e48d428d6f5d04694830f0b660e8476a950d09a21adc62b46e78b661b9c0e48cca8dcf0c3c5fe8ed52e8232121c3c135179d09be1ae8d9e813f177c2d985ab100e237c1c3868b2932080469c942307f2123c04f407180e209ba372c57b18991b8e0048af116a24fd458e46c387621744a0282dd0bd643b41384699a4f209c2309d4730a35172e26c861c8b3b15ec2028c8286bb0d7487a459b85760f3c2e885eb05ba5c34895846f11321d7c3ae86ed0d8621343e681570f95157e2da85b7180513162ce867b0abd11f609a8b82881316d44c544058a06177c20c84e9014a11f42058881091a042c262435d97ca00121a7ca09292109764af8804826700746a54125a1720e541b983b3024a04ca00ec01d080a0dcc1d9825d0b6a006c64785d1081206242cd90b9072a0f1c1a783530d4a094c39f81750b0e0d740f8926b032a1abc3c782168b370dcc0c483b321721a941ca858709f7166c84744098036097464785b50812146c251c9fb2099102600d801d04ba101464785d10b6a4e342048b171826105e1d884d927a6512a204d3f5271a323c2e882a115d5101612e85b503923552138c0530b9607fa12ec01d1abe2f9435241d7913241c427d41a78056105a0d1c6e7192905f62b88d62803b069c00d8135080a4b5c5b185b7080200145da401b803a006c0be945d1aa905f600d801d034605f40eb8d4c82fb05f40ebd4970d4905f62e78b2b09b216cc0eb800900ee15c42f38899113641c4403817d2652102461441d78b9e2cac26c8d0b27aa519c61441a3803604d45d741078c22582a00dc01b28ba068c00e8d788037006c28d80090b4d006e0d1825d020e2cec0eb801d166a525c5a185cd07ae2c6415d86eb2bb6006a12ec10703ae068c00e8b3507a209743d78b3c84bb2c64a4b83f1168508861dc90ba820f08840d181d7292e097413884e1020e30ca138c5e50e0a1ed212ec2210f5e075c1109497026e16cc12e422183ae068c00e8d190b9e0aec26c88a327aa363482d8c3483af068c0eb86130012115c34c85cd04e1075e0d184a304420f443718ad70b66075c59d46e38b9e1b8c5e38b9d12022d92371c5cf0de234844e38c3c844308840d1801d026a1c145df422183460884251c1a30946184e09a8b6507a216dc00284011785128e0d1801d0c261ebc25146138346001422b8135179215c43b085b51725128e09a8bbe844304d41108ad713462f1a24cc18907760dd4372423184a25bc20d1c01d034608c4a2e96a10ece3c8c3b08d9e85230f44629810d183108c60d1801d04620a44a4b810709c10a4659f823107a20a4428d84738b6e10063b08400852308c426c85cf27aa3492118d4af28ce31020d1c01d034608c4a2e813525ae2da2118c1a3003a04d423982310b9e1264566800516da16cc26c95b705221d1a239c1350b9e2b6c002807704e316cc26c85710e8e56da118c135000a4b5c09b83d10b9e2b345b99329052216d447a887909b2179a0d1c1a304e2517492e8005046109c60d185e528ba1ee20d1c01d026a068c13884730f5e2b6a239c5cf000a041c28d8ba507eb13649ea42718b9e001409b827115c63fbc1fc42718ae200142db8b9304e2173c2db85eb137e226a0d1c3d1000a16dc0d18ae117ce13643b0943683471fcc52641078ae216dc1fa401d820e068c2d98473003a5a8430944738dc6353a0d3c1351759068e0d18107003a184c0d396a112a616cc61e84731871069e0d18107034d11ce2b8876108e5068e083801d0c26068c2db84a28c27041c09a8bbc84bb15c41fa41a78746173c4c88d8083473a3427781a3034e097413f8c3289470e8c1e484ef04ba0314309425da8be0e5c746946326820972110c135179104362e786eb0d7e4de2083c01d020e0884251810d184d1ade05280888947088409a92d716c5088611096a10d4908860028135094608845da46a58ece588c79144a38afe15c45da4107820e0072148c57f0ae22db20c2c099029d041e5348291020e0434b50818504b6305a0c2c3a1188a2084603812581460222083c1070ece3c8c3b08ed504b634a2083c6a5020e4f740d48125030a0e541c7859f0ada0d6c251429187ba179414887bc88e71bac23945978ec236c2148c6b72e8204d414880050d6e3a345b3939b28920222118d5630e46045411842918522001476a94d08523173c1e4867a846317943aa95630e2e131c92a876721e2540c11882912246) (q (ReplayFast.packedGroup 6 0x8bc2e283bf0eaa15043fd41f391ba239c83a87d303e508c6002946726ea3104002802526ea34940928231045e024e0518375077e558ca3e87170e3e1b343b383950966024a118c00526ea34945f2822fa7ea36920fdc6892daa0f2c2e88323000a06240de822b0bd615b4a89873f045e1e4c0c081fb11b908be8268d4284571a24b6a88991136229483a880710ba415c115970706d63362115c3cb0ba204e44ac42238432085c029815302e21fc452e87c083f704e45314181800a0624403880f10aa23a4b8396cb06b606020f9c217027341d410c822d04e1049600285e5069502564ac8d2e804b025401284570456088a012c0950d9200140c480250b8e04942c38503279246bc020876b0eae04e439991b6812b0c6c33f85b30636025409b81fb2099025618d90f50b660ecc002858703f608bc012812506ea17440c485ed0bd6133c04a83af04622374a2287950e7e1abca8783530a66094418e9119048e27a204ac005024a00942c38375063617440c483d303e6206447a857b012a36b20f9d427032a07cc054940884632a0c00241fb8636174444c8231026e07ec2b88f6e83f700940028375031207ea118c89920ea0094002858706ea06240f88195284d07ee1ea83b320e241d48898aaf04da07ea117c31b0d1208ac342831b0d12174411585eb0af64f04693422b86362264838822b21f204da115ca8b00090496012831b04620b54115822f0692115c82685b5024a4bb21a4c00506b2065482b907510a65dea115c005271a17441a4822b0446115a1a4cd39163a34dc2da96f885ab229442e822f2ef608bc0028231271a07e418d82d4845700149c685870b6608aa117c231063617441a483cb11f234bc58d85b5045d0d6636485c706ea06242c3850303e602a43ab4231800a00942e882312cb616cc4274231800a00941ba831b0312226483a823107ba0f2c82b819503e2161c09b8613080108c61a4889b0636174446f8807046214349ed909d168d08c662596b5189107ee118874f03f50d262628d2486371d540028189004a0dd41ac947d2a1e07ec1ca831d0636094430d834906191ae60fb81ed0ada5bd218cc5d10bda133c4c4801285ab17446d28b3f24de3122115c5d104562d3c16a8b50845717442f284d90bda226483a907107a6509c3d494372cea40020d0c5d10b6e17ac44d8807113241d419180050f5e06f4115829707960e8cb55905720b25cbc0298153005602dc20081a0852f128c699422b8ba216dc2f5889b100e226483a8323000a1ebc0de85391a4a0f2c1d196ab20ae4164b97805302a600ac05b81a183421fdc14b822b06311a66b718abe8c8f173c2aad6e30bd5040e26b9718819304b42db83cb0ba23ddc563885310aa41d4403905704320c14029815301aa03240b881030fbe1fc21aac77f0f2509e61e583b10ba217acb5582dd1136201c34c412f8b9e04ba0bac5d10bd6226c1d892790d850096002802502ea0efc0c495630eaa467c1aa96d306ae07ac1ca831b0a6609e401d8348833f509c3e4900082eb4b5c35c819f004a001436b813702ea191c2bd855516a9191e00281890cfe067c35c86d7026e1b8c1b9856d2a261cfc87986470dde16cca22895f11b91bbe58593f515c91b5e2b8819e8d734b5c002819f004a191c35c85d121ea0ecc1b9919d054215541fa8a908d73191c0028189033e15b433f802521e61ae41d98373233a544c39f857b0aaa445235ccbf90d6f4fd465f4647833e19fc01284c50c8d1a262da85b71845191e00285710af604dc69881750aab2034077866e833f4b5c0cf867f21e6155426285b30ba217ac44d8807091115565858ae527ea2bf20cfd2d70cfe43cc0cf84c5a6ea00120cfc9c3098a17440cf82a10ba217ac44d880729d63062262cc812e122fe20cfcc5527b234e20c0c73f2a2504be1e684c4804b00140128be50aa90136b6a82ce804b00140c0837300ee15542b88005061e0dcc03b85cd06b600947b785cd07961f645778f971be604bc916402583120dcc0de83231e323aec6f98981004a3b4c0a9804d02e21fc43fa819e8aab00140c0837321e90606002908f21e600140c08be50312558c3aa81ed06aa19649bb4181811243cc00285e50c8e06049bd952d026207b40dd85550b1a3c8c34d86b68c8f02242b690f3000a06242c3859303da04dc34d86470b9a16cc2f5889b11be33d46798cd1213a301a323d1a9050e01ac0dd91e7000e49ea309c89920e241bc4e145418e461e7a286cb49024a4f5469744939e463b642a08f42845f0e94249413598820e1c6924005826a00141ef8bce81270ad41358093056a005c4ed89cf04da47644bb850d045d166e13c814c8aff0f7c09b45638c8e226a284d1070d725a947d1961a88fb10d4814440980725b72049c09901250f7e29c85a684630e641188976870f0eb42db81fe86bb1a24347801e856314242b1415185820eeca0741259b72138c5a44071816a01c40a883b30036049428d87af05620dcc30984090b9e0fbc6d98395078e32bc62293031026226c10b82190bda17ac0ca80f5099e15b40fa814b03e2022c06e86d6856301c41c34125816a01c40a882b10f5e04dc6d98d29024a4fd462242b182a201c405a87af06ba04d41588ba486bb04cc0a88071016a006c3d792d708fa10245b68c1d1342318c2bf84fa8563) (ReplayFast.packedGroup 6 0x99e268950c84bb16cc00e8c37182a134473b425182e2013400e85b3048e094476a8c7d1906173c268897484a331ec64984d118d1091e2d98bfb17e213440129738845f0c5c11f41cf8af62ab20cfcbf518fa4fd46544171819207fc27785990df61fbc263800d091a19c460841538af630da06cc22f0265032606480d90ba2054c6298d370b6e5264403889b0bd617b42b6824682a705c406c80c9033e054c2368d0a833f0a4461440d58ba216dc2f582c501a9012e92a804b11c105c606c85d1019205c42db819f0ada073c69b9499100e226c2f6824789a236fc20285711b89073e0cf817101b203242b685b70ba2054c26b9491294a226483a895f284e14fc69941538ba2206a06ac89920ea509c44d88070b6e0eb41c3830501aa054a0cfc0c901b205c42db85d10bd6226c403889905ea04a400e819f039e34620cfc89b100e226483a85b705ea04a41d68387060a00aca13815382a6067a100c5a90d2d073e1d4829f1f1a05bc0b5819fa0ea0f4c116819e82e30324620414983560fca06cc0c9009a2fe464085b710f60362097c2c5192103260978201019205c40e782471a26286c1d185b70ba215b409481bd05fa5cbc062800119ae028c0a48d41080a257c55a8d3c829315bc69e84e90291091e0978201019205c40e7856d1daa5264402907520e2257c82b95270a7e35ba0e7cc212e3e214c83a905720e215b44af95270a7e31820b8c0c9040204bc4b485d1003a05c460a8c13073e26420b8d77b10a60e842e8856d0ae226444af8c2c8193080409780c90ae215b46d8825d0e5d032610081bd039e16dc064817107961744515949082e3174426b94912d7e226444d88a520ea201c42e817120ad03261d185b705ea0f2c2e88129037a0324bbd8ac710a621540b7816b20ea201c82b82192e5e49e43e441cf8ba2073ca484201809a32cc09785b30402265c026856d048e16746424247809a17342b794911906226c05284e9100e08deb9881488403013400e82010ada25bca4885cd17fa15ec2028bfa825f16cc09785d10bd6229442e889b100e0f2c16e96ab037a3ddc1808170825f16cc026812e8463161c202422fac3e30b2115d61f183905c6029801d1276280c82c972f0056054c0b880b7081907066c285291b0d03666408cbd01b20702111c5a1284d06060c0849509ed080e1e58a2a839f229442e81ce8403329c63e899717e907fe052860283f70e7c2e783cd20ed07ce0248ee5068905de205853325820122026c04d07be05dca4b84e082ef0f7c02680770b0e140c0d483f3003a4f7c08d823303de07c40bb809d06f1075e2818587153a31da0d3c9670bd906869ea85b7166a03649e98266833b587c58e413995ee2ba430c8aea826b00744b68d18809b5a844a9804d026a43cc00d8d29188a35641e88274826b43cc00d8631009b5a84026813521e636cc6cf8d291ab21ebc1e8810d1b6104d64a996a1009a00746be8d290afa3112049c361291d0136026809321e6006c2db857128ba0ea45258d251aaa4ca406c82bb11de0e34403820306520c941814093809a254c8798c271896305c62083d1021a1ebc624404da1e6587c00d402591362294403885d2e3e491200ec5b30646009403885710646009400d801d00e217340eb85ea803b0c8c01280710ae20014a338135012601341918025003a01c44e186892e3e3fbc4294135800a519c191802500e217342f588a510ba226c403801d079e0b740ce8899280a040407f8093009a00140de81352e3e04e462a899309f504e634581392bce0c1454d81a6826b0f3c1918005037a04d4611929d183104d6345813903fe080451081a681270c8c01280710ae216cc191800506e60ecc012801d079e062416e81950126167c1ca83ee81270c8c012801d000a4e3402681bd079e31c45a48093122e1b0a026c323004a01c409a8571009904d6191800528ce0684ab186af0eaa0efc012801d079e06242db8c41182e0aecb8f83a109ee214c42682372b410136191800528ce0684012801d079e01c42e681bd280a17ac07f88991136229483a880710ba0134b8f8c41026a0c1406a8222809b0014a33804d182d068600285e50f5e0dcca3e83952d150606b8f941f0d65049607e8c74812731c4577404d86460094038801d079e11ca012c02521e60134002946717ed0136049804d004a43cc2db81c91969024e8798025000a2f9463f86990ae232ba026c025000a43cc9ba946719022fe435b800526ea519c5fc85b717ca32e42b88646804b0014a33822f009a00941888c4a804b08bc0c083a1004a049400285d103120efc3aa956317ca024c38b81f30ada16cc0d041f38796544c299835b24ce4ff4b69835710a60e5483a86b483430e848d24181800a519c60b804d809a08ac11740958b6e17442aa404d812a08bc1d185b707960c8c00294670ba206f40f981a103f634bc1ad82792e0e01342b68853030204e20d0c22f07460f2c0128125000a06243aa9563034215b4a89853306b6158452b41f3812a08bc1d185b70796009409285d1064600140de80a30126295c697827903e60d5204ac22f012a08ae1e590ac812b04940128323000a161c11785d128ce0f2c5f2809520ae065411885b7037a08ac41d423181464fda04ac3a320ea0252117c00528ce4dd46208231004a049400293751a4a))) (q (ReplayFast.packedGroup 6 0x15ec2f58899113641d44038305018a3f1c391818a82a700049c68c430af6055c0a981710b6a019c2e8939711ce21e426885e682e300049c68c4a82a700049c6801d02ae30fc1d7815302f9055e00087af01a9047e06280f5060a20144039075113608542f58195023d04d62db85d10bda226c4038387060a059c06281ed0a5e0512042d1a72556466412b825924c621cc0f980030c0a021206ac5e50f6a0354051800106ee019c9c685e507725a2c8b283c7026a16dc1d681810d7215b40b38170826b31240868c2681ab58fc00080670ba200741dc85c50d364da40ab83ad01aa59c409a881b19f504d62db85d10af605c42f5889d0f9e04d433e8cf2826b3bec19588fa81ab055c34d812902ee15ec09a80d519d505de2e8881b1b1d04d6094857b0d023d642c3813482af1a6c1dc938d02ee067460783d3021a055a0ced38d0472436462d8681033a15ec2c38f7a833b31843b087671f0105de34d8c3d186e040e33e8f1a80cf06742c980670002007408183770d2202a415b91992af5040e0bb8103033e0e9c000938d009a157c117823f0e8a436c47188e710961f4c9ed8afb06ca08e4198838b05b508fe11781770206067c026896d161508be000938d009a2fda0cfc001271a013400e819e83471ebc000417780ce0004026819d014a164c27a81ff029e068c1bb8c6f003a06742c980a50002019c0ff84f5029e068c1bb817702064e340269671033d06760268cad00024e340268103003a06742bd8001271a0134081855f0c8d06765fa8c03074e15ec0be410380021ebc033c04d19660134000938d00ce173c11f406780ce0134659406780024e3400e85e504820ddc08185930be2061c3da968b077217141ea822f00cd040e12080a300020ddc9c6804d003a1794b4583d50b62019c8cc819d124215b42c386a502061b9a120c5e504821ed20bbc257234e4aac0bb424180024e34026801d077217149b482412ce20c9c5f74241864e2fd211fcb0312022fda11bcf0d1ed5019e05182b7055e1994887806722c20512117c34d2d261e7a115c5cf0bd2323a101d2e10bd907ee5a1896d1839036661f8aed186e261c5fa84df01b1069e7ba8fd48347029413797228343029427a81ff029e02e4078803d008207bcab98658833b11b464941818b6e174435c81f502ce065498b838682fb1b1423741718ba2158c2f54159a22651ba0abcc072722309a09ac5b70ba217ac44c907121f203546ca40f98d8a093a06cc5d124de187431640198b9e0062043c5cd010d0006000905b21e9021e2b89076804b0d94aa14019879a1ba2000c00101ea021c0128019009a03642db812d091203e409a412dac2a201207cd3bf0911006600c800101ea00942db80872002204c40383d314c2526426882972782128200cc087003100960438001009a2fe40128af101ea26f48004025810e000408b8024810f000407a8087074603e42e8907a81f3013463f804d010e03e42db8001003a055c403885501ea04b20abd3bf2e0104b6b1d8b0109b25d5a07cc087000203e42e880f5079608642db96ab074617444cd40f981f204060268c7e81f301340438001022e15f400e8c7d1daa04ca04fd0db1969024e6538a250265021e00080f5009a021c04985d10796086483a88532ef62ba42d98a2e812703bc04f8ae4810f000407a80930ba2021a049c04d0b6600745fa81fb0ada587c123840517f9021e1e5821920ea214c00e971f06023052000c04d003a000404980870b6e03e46408b1d1a3203fe2e884d9034d03e602680010126021c06c85d107ea17442db8489100a201c838889b0bda17ac267856d159243e44c4807681b3007464f896d160903262008b42810f024c02685e5000206f400e8af1186a30645fc85d101de16cc26c85cb01a639bc2f68c291cc2226c44f80f9106e21d43f680870e461c74273830b2d0e57cc7bc408795e2034c7378c5309f21afc1208427027a0fec0434093809a007404980c9025a26144b68c7c8193024c2db80010192174400e80d91632080c2f5856d063206745a140d9800203242e880930b6e007407f82030bda133c2db80d9293103fe2e885b70342526426780d98ba22014403907520e2226c2d590572a4e17ac29f8b4281930134000801d160227bcb8040938002013404980ef013e305c1d08e04813f24e4733409395de000600080c9003a173c0b884ef003200942db8093052e161c2818a1d013e108421181d681270f4c2db83ad29322014403907520e208b444d85ab2002509ca3f93810bd605f408080ff0ca60bdc376853f109a05646c38315045d009600c85cf18520f3c2d98401189e161c202895f0dca51ba00cc04d0b9e32042d980250bda17ac268856d196e1014b58400182e203242778001014a00642d9809307460bf411b40938b2610142e783cd003a0364049822b1829024e2d983a105765c7ca8691a510a6060483a9071044e415c10c805301fe549c9c0884d0ca614fc37681570e6208fc61c40198b261014026801d0032068c76a8c7d2c3e321200cc01d17ea587c5fe4001819213bc0b8825104ba006476a83a30b6604a40de82fd2e5e03141fb950d09a2334c508800080330f3409980931a1a134400c4093812604ca12ec5b304ba0e7c136971f2a1a4694429857109a215b44af8c5684db09741cf85b31836) (q (ReplayFast.packedGroup 6 0x179c44e87cf0f121d6c3b08caf022e177c5b791cc813f173c2db81588127006492e40538b8a14c4295852c8037006c00c804d037a04a42bd945d00a6173c2db83d305ba50142f584011132226c0388807012604cc1628d8080a715ec02685b7045632ca00dc5cf003201342db81bd025215ec00d85eb1132226c838880700a60f4c16e940521f201c40498133026e0b146c54093a0e241d42db83a9053e3e3411680b7005605ac05f40538b9e17ac452885d113241c4029963b20de02d40494053825e32f200cc171013e00643d7805325de01342db840100e235ec02692ef0b6e10046568dad14ca0ffa029d45d0033027c00d8053009a35842db840100e2028400c8d850392364200cc5b7080200646e08a8707fd028665b81c91989014e04f801b009a04a42778d61000216dc0de840100e232b40298d85026629241ce82cb19cd014e00086d1195a35842db8401014215b400c8dbb0b8a140c1478a1d097a084200cc5b708020e8c2e783612c76095454682cf2d7a006442980cb01ae05ac02991ff045a26aa04fc1710002096c06e87af013e01340de857b026616dc1e8840100e2360c0ba8c9c813f000412d804d037a15ec2db85cf0bd6226444d907520e2201c46f829f1f1a42c404f816f1abe29fc07d40dd8bca03743dc40fb819603ea09bc5b70746099a06ec0dd0af604cc000825b009a16dc2e783d10bd6100444c8071193a19ec5418d8681bb000436884ef04b60134094857b01430ea42db8001037a173c2f588991136229483a9071100e217414f8f8d2c760314015816b05da446405083d32002509c93c80b7017f03ec3e440a1992256dc05f8587197101360008137009a24d4b57404d809a04dc05280a1011230ca050c5b3000204dc02684f5014a03743488139014243dcb8a813a8273000409b804d014a13d40ff85b301ba1a442f294b1097e04ea06ec137009a029427a800103fe03d412d8171029e038c06e810d02a604e45fb8151188a0ff40bb41519852313c604857107fa0d9462a8547060504e6000817d03025aac0a88138830302245fa417d879a173c1cf83612d7a2ff40be85710ec2234c1658c0282fb2ff44108bee809b310c000813702e213bc12d804d2ca203d45fb85b309a25afc2e781370af60a342f380711136237c6208c33272e05de3d78c4a809b04dc0b88c2707a2173c26885b3026e13bc000825b0af6179c5fb889911360a3483a907111be01c43d486e12b1a3114619804d12224e5c7b48c4b032a3d520b8c4ef0df6045cb28938682af02542794137ac7e3124000930b026e11b461341378002497416083d5026e174488988992921054e285888082a315c40384137a61651745fb4135880201c2086c2f903320412012c239004904061cc833c803b178400e40ff8ada193206cc4ed24e903560718150819304cc6a84071864601c204ac0dd0981019e2e38a54809b0bd4396401d8b0e1f1a00dc25b0001004e089801a800300740338001009a4e342d98013012a032406a85d101b20fe483a9071082e2c6485888e711be21e42f685eb099e16ac09a40d980ce0004026938d012a03542e885b30026032400e8c1515d2136410140c9803a308c6458b2501fe348a04ac001271a01340648593034202542e880c90b26019c000938d003a040406c83b10486348431884051a81036660a89a7184103260338001009a4e3400980c90b6600740de810101b2346c5088c1b07fa0ffa06cc5d109a217b444d88df21b6007406c8c148203019c0098d2e8193320c00e8c7d17e2322c26885cf039d004e0338001271a16cc026801d019203541e9810d00264f042008100821b019c0648001271a013406a85d10b6600742f6889915061db4080c1fb1a39035600e8c7d17e225b457e40c98002019c2d980950f5e03240528593080a13a48ee84a301a9032604a85d100ce16cc25181011a76032469e4101812a019c2d984a30ba215ec2f58899150634a206acd4108da343a064c587069d02560338100810b1a6c7a3406781aa019c04a80850ba20fd42db83d32782032206ac04d0002021403380950b6e164c2e8938d034210141e98401103636c204ac08500ce000400e810d012a4e342e882a10b6a1e3457683fd01a9025608680850b26019c000938d012a16cc57c84d90ba217b444c895f051a04da04ac1a3012904e663a8c38821b0254042859300024e3402681a0812b179404a87b481ab4f0409b4095810a019c000938d012a035457b84d927821db463040d580ce021404a80d509c64f043b684e081ab00049c68067010a025407785d10b6604e426b866f051a13c42818881030e236a04ac001010a164c033938d014a101427491dd189216cc1e984d7021a0a34616408580ce174404280d507ea0254a4c856d0ae220144af8b42826b088c09b40d98b6e15ec1e9817481ab021403385d100024e3406a80d905422bca06cc0d50b6a1e3404280670ba200049c6804d003a24cc44d88df21b6036206ac0d500024e340d18c4a823f35cc77b40d580024e34621808500ce31242bd84dd0bde22643b68a8309c1021603385d10002054c2db808506ee028c09a84cf2766047cb28408582a64fd4042800101aa00740ab81710f5e59c467e417180ce054c00e88730ada02520abc7af1b2102160a980d5003a021403385b70ba2) (ReplayFast.packedGroup 6 0x2da050c10d04b604bc1b98001040607fc05b80a1048505e600087b8828b00043da410d8bbe025412b81ab03be078c4f981a5020a04340a7814509de08f408b81792232092c906869b0a12478c0c141798002077c4f981a5035604140bc832105da35c431f8455221e357413383b506f105e61dd817904a64aec915425784ae02542c381ef04da108c119426d8b0e2942133c6c1056508f621184af0479097625285ae84b32acc1c882ea84af177c04a80a50116028c1e491ed03d6142c9c986250aca0c7c21087648033161c00c403187225702000c0010061015e000805684ab0004a82425180023512127c0012c99091e00094f8848700046d74241800229ca11fc0011a2108c60008c96845f00045db422b800235d2111c00116ad08560008b4c842300046ad420980023682101c0011b6d07fe0008cb083f700046de41f38002347a0e7c0011b1107260008d988383000459041a3800234aa0d0c00119a9067e0008cf0833b000467b4199800231620c5c0011875061e0008c0c8307000467c4181800235b20bfc0011ac905f60008c6482ef00046da417587a6175c48788ef102651fc387821682e3133486940ff800205d462083a501fe311462383cd26aa23dc42e81710b2252dc5b3417580021ecc6234171800205c49968c4682e70ac437b957482e300042df8c4681ff00045408c46810f021c07f416f8f6e4b343da416b817204fcb1541598b86425403340c18182145a0a9c063084905460a883bb06ea58bc74e8a370d0e0c741404151943e0e5c238413b8bbe115209cc0010ae504de0008c46826b22ec099c4b90a9904be00092fd00621ee2096c097023104962df932c823304140a741139f4e1de47f440ab822602ac7fb8ffb0ef2414a089c73f11263fdc823877f1ff903fe7af80ff1ecd019e03380091236115a033d05b0012115c2c681830a06019c8db40ff8eea3c8a07dc0011b51037625a80ff01ba1bd4220901681bb1134b2540d7800234d4b3d8d8881970004b0240c3a1e219dc88740bf80022d12004d2d70011027e2ee811880134e340048961013d002600480b7800235fa004d38d001102d63da80b727350026b0f8008801b41c49aa4009801a002400085b907fa5482049c0d30d7e0b5a006d05b0002587c6e44009a71a00240068093273e3534593905b1aa64414a5e8d0681274e3405a800d0186024a05ac009001a4e7c82d8d82812700349cf8009017e02d406591050125032e9cf8c9f079e44141f88d18816b1e34006939f001202d459a40bf817e00349cf8009024a416c65440bf801a4e7c004905b1679024e1d28093272a31f205ac00d273e002459e910516324ebc1c2400d8012003496b80c8801b4b5c00080b5017e002459c800d272a347a05fc009016a02fc1eb90b9000211ec6cc40bf8012561c000905b1b3102d69c68009016a000405f80011672049465240bf817e031e00080c6817f0c3c5ac40b5a5ae00046c48001074a2ce40498ca48013002405a80bf0187170c3a9878d1ffd02fe00085390ae502d605f85c31172002405a80bfac3e000482d938d1b9102de86e83c50b92185a05ac753013f416c3db4009ac3e00242e188b9013d00269c680088037000400d4009800232ec00480a187561d142dc924a813f4e346aa938d013e002465e910519020aec3a293af1141027e9c6809f01fa00243c69105275a1b6ca9280a11d5e1b1469b40a18f1a1b6ca9286bb1d5d027e04f938d1655027e9c6800907562d3c88293ad163a031415d883d0f210026b0f80088127175475e401b8a8634aa004d38d0002002482d89611b91004e952932e8013441482d8cbf16a2359c36d8d39275a03f407c95251d5d00163c388cf11a241c442493610f4d000600d8005000200243b3924f0002004c28d4089aed62d22043d0b31e450036044817310a2021c00689c0811325e423883950782082434a820c810f178c0bf817310a20bc406140718b8a0da2026c6fb0b32045c602401b8026001200cc1f103ea022c119401380320a5400c801b002604cc1e7804d0b6e00042008071012a043400381531af9006e00c80130ba201342db83d305260be407a80c50432476c14f4013803600040098019012a5174086800702a632ba00dc7610a721d9c2b880190b263f6a009d25d0032029402685b709ea004c2e8801b0f5e053c0a680c501ea021c09983cf043250144098571100e01c474c4087825a0a7a00dc0130ba2013400c84f5084e0f4c043801b011211cc03881c107f23632044c013010e006c1e9804d08e601c402680190b6e07241188d968037021c00983d3009a0064052801b0b6e10049e08dc7151e0ffa043c01909ea000436885c507b20a3c3a886ad0c1a568a00dc3611589004e00c84f5000202940268093010e053c062801b0026022464e401b8b6e0a7c403880f113623a482690b10035024e3d7808780020064052804d0b6e021c0098093079a022420082311945024e0998c9f07a204d2043c001003201342db825b010e32441e88231080232e2043c00104b601341d485b7079a021c1188cae803736cca4b8cb48033013400080190036027c08980930b6e36ac65684d70835027e00d809f08da355a04fc01b003236aa00dc01b0032024c00082c1245e0d6c50383d50b9e044c02685b70af6027c7718cb309ba))))) (q (q (q (ReplayFast.packedGroup 6 0x51fc04982d9093a4f8409e8713032e18ac1c58033037e07143b780f7066609120d6c0fb09da2d041e684eb1b5655c4621899f1b5a17040d680fb09da05645e685db1a8e51ac6d3885304f612942118340835b03ec2768b41079a55c462183c50b82083a0d4d58f081d06863b38f230ec2369a00cd38d0032062e08d813703fe02fc0638241016e099c01287032b4e1ef410883d50316090c38180c7016e0ea4068944b035a201445481a28317031c05b90f911de201c51140e98b86082c10695bd00ba4632065c7552da500960748057040605dc3d7818b004a067a023c01d00ed00960c58177048e080c06380cb0252009488286d103520bb40d0804706f23e9424b8f9c8353032c36883c301d606a448182eb04e60b0cb1583791de106a636882df093506861bc8e7e804b031c09480250f5e019c0d480ef02fa068cbc192631dca1bf473e4025818e06843d78024835300940f9401b803602da0c5c203048e04a40bb820920b6062c37d912703521a74b2182908317091c101812920b606a41048247040604e40bb83c30da20884123812902ee080c1e182cd031608241bb83db20b604e42ef80eb2c8645f41498df32bf6139c1308f1b042a4464789844701f5085678d8df304fa3bbc159821521e23c52149c37503d6077c04e8dec85231b441e186fb12060b0414d841d0615098609c868703ad088617782ed0586092c15389f31eaa5a1a104c203048e05dc3d78129025a3c420c5c2470252080c110801d00ee0024063820904c2587c0c5426184420f34094812d1df9082610182210411091e090820281d303a4109423980aa2094102421383fe046e08d8138835303bc0be8e6681d3084c0de81a90472082405f8203048e031c51e837b016e04e432a885310aa201c13d892901f60aec03d80e91be908e600087b9035306a40bb41cf86ce360206ac3b92b0100561ea8015058248bc99a85910bfe073c1be953d01aa13fc2cd41cfa66a17fc00a922f05820f541304015839e4bf427683d5002a0e4c1f792d7124652741be41cf89da005416381ce834b0ab434d410985220a5414982971c7d005627685bf25f6042496681a5002a073e08b87ee834b46d408483d50f621ecc11c927304c24b1c0da80570db6073c0d2826306ce24220e7d49d014e026427f8017060e052c05e88bb22b1064e7b58fe70e0e3f42087c2b7268e0aba084c1cf0b7e0f5401e810f124603c400a81090d5249cc97d8192821f0f540879161060e4b5c1db977307d24dc2130c1170fc6477211cc3d5022e13b42cd42358e321ed20fdcfdd0e0e3f7a0e7c11709da052a0e4c5c10001067601c814e8333041c8e14187830e1aec9f6418799ae1b1468240d7839207cc9fa818a804b08d40948067004a073c0ce818a804b07ec41c882f0252019c11a80d7033a0b3407780d30252019c0c38239059a00940cc41fb8252019c11a80d7033a061c11c83a7059a03bc06982d3071201d442c87ed14f606660cc859310e639ea0cec5bb141d035e166812900ce03bc069819d01ae21cc9318ee50b2609840fd40d782520b3403380ef01ae034c73d4235825204b2112c4ed00010856327843b0d06009c88d41b38366118a102c657241506ce3058045210106beade90e2831b16fc8bd41618bc206340bd82f10b8e0814519411b8236140c2e38161078a31dc3f3848d035e08540c681b3046a08941f993bd0a4a1bcc2a084c6842b046c9cd8160835f046c0b083c510c5058608d85450f71046e00e805702c2046cb128136835b526440587d110ee16ec09484db0d7e22ac0d6849e82fb03440698c1682c305f408d81af01ea058409b866b02ed06be0be85e12bc21ef20bec17d0237046c05b417d82fa08240d4c7af040505f600e805702360f741af90a882c3046c05b801d00ae02fca2e8215022a046c0b083cd066e13bc09b81151d1a06bc0a54161854236041e6833702c205f2090c001017d046e086945d02f100762c3811b0bc2007489c411ba7be046c090823327ba0e549ef82cb058a06a4a4b81f127260de404e82f08597048408d81a90ad10b16b50810c8577559409b42b186f60c4a10ac17904290a86a2e80010e061eea072c3b1257a0392041c91901050a7e1bf845081cb175c0724297852a10cc729429585220a4c22484311c810a4e226844b08f90a462d196e1089e10e4810428f8b4a49c2146c5c10d4109b61368a4f1f065e32140cedf1c0206fc7634279a1d632e213ac58f2231070e30f81c3037e073476d41c39bfa070c6f44271939a45c2137c643128909b6527826d088210a4720426d9c6a10d48034267a17e0ffa097c3dd025d096e1e683e084af169c5a1424f808244da11ec23d049e095c5e68da71596587c62192d71af5095ea2e812e849f4e1407d423da8ba3672111c9d70c01039635d80e4843316fc2ca42179e461d84270412b9c0239d40958ea283c71aec3628d128397114c61041c19e0a1ec40e086bf0445066e0cd8cb2834b3cbc70081cb1d8d060e43588712c6504b6127810d818e02fa07fd2d700cd03961d889950e56553c46e802b20ea08b410b86dd04310286470882924a900660978095000203943da84ef003206ac4f981a50259006604a80e501420062072c3b501420fbc1ca80e528ba00043da81ff0002080c07f82430b720ec41fe924b260a) (q (ReplayFast.packedGroup 6 0x112c04042458aee0202120c575010108f621d8080847710e40404221886e020210dc435010108562198080841f10c40404209885e0202102c42d01010806215808083fb10a404041fb889e02020f9c44d010107b6224808083d31a0404041e78cfa02020e8c2c10539073e0de8362809b13bc02640a78b8a029a0e4c13f0d55015602a820480cf04a403341a5841257720cec43d0101064603293b0830b1ef40b0c7b90e0605820b6c13703fe090413380b682bb11dc0d2415785820ed41ea839a80f701ec04040d38db6034c73a8127867e049a087d4ef06f5040e8bc81fb22f21c243858fe28203198c07bc1330849039607280f681c70264046801681bb00ec10740d983ee074402b40cb82be058c049c1ef0125029e3a594c2814707b402b8a3d04c5012e06e84850101012602580e3009208940c2409b8322032a024c2250096038c04d804900024d5c02b87b106c6094c053409b80920d6c112804b0002038c9ab80570f62097c1b14049844a012c0718049006e053a024c04b01c60894024803b029d012600083c30096038c3d682250f624d5c06c82ed0062012404d80a307021e6420440d981c60672051c0810d36028a053c0a7008a0a7a053c1910091028e7928f29087e3cb2042c4d30101012e11280850296055c0008225010a08543d887ad039244ec0a780a30f32012c0ae81e701b2040478d81e90102029c1bf410188f2069206cc14f1e2244ec0f381110bb6036436f920081b34c4c51e404b8002028c3cc86d3044a072410a85db0f5a012a051c085044a085449f40a185561a6a045cf1d021e3c6a042c0010bb6089436f822500020724045913b027e0f0c0428945042a028428884bc8143020411281cf1e2d022e06c8001078602144a28095044a072489d814d0206165497f808b0792028c0f0810101420592081c2250002036404282150bb61eb408181f30dbe015c040869b02d907ce0818057044a053406c8001010a08543d680a7010207cc0b6c16d1e3507ce00082250f5a0724350808e82db19d419a810f02da3b0421f8ebe82db36040b68c4883d33c4c21f8f16821f1c2c78b410380020f0c04287551289036600081c9078602144a28225068d021600093270da6021406c816b044a00043d69249011e000411292490206020206cc001021e0b8c3d88225078603620e9c4bd0299036606c814d022e055c1ed9116839f09dc0f9410f839200043d682250bb6085436987990095023e46a84b10d25012e29a808f0b5a055c025408b8116458a042c10f02ae021400087ad0da6085411281c90f3214d42d68200821f021410a81c90f32023e283853480971a5c0254085800207243d68225042a1b4c17386af021e015c11d8167018a176c3d88095264e0f0c89d823d0ada1e6462485bb03fa202c40488770ffe07a4039816b230a07641b7808f0102480c2438221093e10fc21481cf020a02340318084839f2c4c0e7408f86b6086c04781d302ba0d420f4c1670b7607f440588770bb605340ab815f0b5e12f42438221093e09dc49b8080821f165489d81e903ce043c0a6869b02ae5b7c0d6423d857e036211dc21500021e6430542218b76258c0fe42018402012a10ac3c30002083c2ed82250dbd083e798826f081d082e000810c841307242e0810c8407018c252818d084907ce6fb84351e6907163b08b4280ff01fc04041098906042404041ad88fe09b404041a18a6a25c4a1440538eaa0efc029400586ce15e43b085d30009065e381802482eb04a40c541618f1a00920acc5b9047503ce0798f5282a3140c3ee413d8b22015a07dc5d707a641d483894270f4e43e420340f782fa2bb2072c0d12861034e49c82fe8127070c02b408181f6034c6ce8081047a32b40d080932369034e07d87b3010203ec0948dab047a32b446187b11b5a1aec0728c43264e321a040c0811b3a03ec06987b11b59034e0408d9d01f6034c09e80811b3a03ec07b8c430a8a32b41db8e11259a2d04ad38d5707aa48bc160834320e6445c882837d04d6270209ec78d1a4e04f46d586bd190d04f60408d9d0f6603ea07bc3b1010236745a080fb2896203c474899501a71ecc6d54081810236b41ee8b41297a349c0698dab079a03dc6568159229a4ea41b5813d19da05449ef81a082b316e41d283e31dfa215462192d711be436c6bd40f7874a0f7407d85d701ee2f348a6951504b60b3c3878da681a752f469380fb133e58341e5909318861fa465640819682020469383cd01a60f9c42990712652369cab88c4301f60beca418583081e257c61781611959034e0408d2707ba45349d4836b093233b2040c3dd079a5c7c42990712652369c040914d17ca4ea2040c0fb079a1eb46d5971f10a641c49948da716820b340408cad01264a9c9c080f50dc2528c4cb80d309b6123462194871cdd020607d83cd0f5a36acb8f885320e24ca46d3801d0102265c621408181f60f740408d5721ba3c44062837b04d25c5a07bc0f702b2416c6d6415981ee03ec9cf88891af504f60ac80fa81ef310c09e80f71b5504f60498c43079603ecab880e51b5a170497f81a081ef03ec07b8dad02ea068207bc7ad01f5024e26785d714ca03ec1e684eb09da36ac5a09571188605645e681ad1a4e3ddc1d086bf01a6214c42a885920f641d48388837109221d43f687d1284e) (ReplayFast.packedGroup 6 0xa446fe87eb04123d12148c29f010208ec79a427b9e7e380c0408f5e844f3cac6fa80811e4908960f081552501064e2ff827a828b01ec02b414182824034718823b200505060a080810412407a0a0ce3d04023922027c303202100a67c782091f2100060e480011e2d004625b9202800318e431a868d0d1e00a4027800109f205045c5801104a23eca027c68f0c7218ec1568029095e17fc027810185763ef2014c63b1dde0a8c15686390c6a18dc347862304fa04042ff802882031a34347827a8003000427c4029809e3f647c58fd51c423ebc01482091f7a3aac14884ad1fad0046346814506020bfc15182ad039218d4347827d032600040088225055a393418180810201004630286090ec6107c0248639092e1afc3588011044a0a6c74991611161004631b863b00023bbc113943d103a00441128f888023209430286230cb600443e187291f9e3ba471485ff1d0a0204104902c83271a340c987b68607408c1048e4c85c737ec1048f4283271a343da82ff0d1e0a8c15681c90c7618e431a86370d1a09f417180150c1218143b486070c461c040c942e385c622c20c9c4ed052a3bdc0c982270e523d4c35f86b1287a20743e1865b0ca63e52180c6390c6e182a17fc2ff0d1a05dc34782ad039218e431b8301099a0a6c305859685ff1a340bb868f055a18e431b84ed05fe0532180c68d09da05da080c2ad020240da0e4c6390c6a18dc346868f0c0a133c0e4817704c62d1c180819d0922097c0fe8f4906060ab472a81018bf6053414c8100860705dc1318b47092207f47a483030c16119a181c25f033a133c72a851f0bf604d40a643018c723c4a17fc1770c16253217ecdf704363cd217dc25f1c010be68fb906c83931a3c04240bb8bb61a34303860501320a940e480f1017602f4264870122ce0c1a17bc2f10e0e3ed412f8e2685e30bc40fe821b1c6d0bc6804825f1c850bae0c085ff020d0b8e276829885bf37dc16ec2531bfd0b6e12f8f3a85af1afc6c04295852a4094727820920250b563cc92b485a70b4c16a8221047a395216ace4303f640aa169ce59208608ec8184123824623e2167c2cb1caa38dc1338e5885970b2c80c81fb20350b2e134808120850b261648e431caa080471b42c98592406411d900885930204104902a858b3bdc32480331c610a5614a900b043638e214ac25f05290a5e11e8dfa8397072c35f8c1681f3369435d80f91a6d0a4e22d85230352109212dc2971bf508fe81b90232ac23baa118cdfd044237e2117cdff054237f20cbce711cd6099c7394181858a060479d81fd1e8d060612982151e6905fe0f382410f1104b62f18f6080cf019c0cb88b307aa1d443a5861b12b5019e0cb88b300ce05dc11f86bf1e39019e10580c9047e0e9c11880bf0f5e04b4033817f045e06042eb939b0a06096c16785df0eb606542928564832f1e340cb87bd042222cc1e282c90582082c1ea815705261cd48d9861b2926007a163c24103ce3f4a162cf431e6e08147a842c380d2040215fc1a70476249215dce2104123eba15bc38f23f10a9ead796008543099c6fb429f9bf208046fb429d821a019c0c540098012115a14dd015204e082472842979ea209a479b42959c8a07f4727429387861e6493e427f8b0e164409c41e98bb6016c414923a80b748e48ac404f9dde07a413f827d055a0a8c14a829700b608ec0408fc505263e1c7d586370cb64a3c39292870c1e45447e089250c5e013a02dc2951c1a387471584150ee2386c7148639251e1c949438ddb0c1e016c8a88e2480b7197402d95e500590a5e14a82411dde1b0414b8e0d1c3a389402d865d0402386c9478ddb0d8e00b214bc661047602047d5872523590a5614a8e1f04763eea14ac20f048e387213fc261052a09fc123823b13ee3eea13fce1d041e09fa149cfc30ee23f120f4c26103d2117414a8293048e02044fb8fac852b025c02b42939c36067413fc9f71c3d07a63318eef04fa0ab415181e91c1a09fc70d819d006618cc70f84af1bbe1c9434986350c6e38947148291095a389a148c2270cae015434f8827105a1d0c92f427f8c7247d413f8e1f23ca376c24a871f1c4909fe8f2928f095e1c6c3908ddb1bbe389c712802d211a01520f4c2a3048e02040f48f851f121c948f241e98102091c0f48fad0cc61c949438fb70ee23ee413086630e4a1a4c30492872886015c1bb87690aba182cbbb41e9a3ca18e40f487250e3e47d47778fcb0c5e3f3432b811f009d09ee0a284f8828f19a425f842522c2051a13bd38d00ad09ce35f808503ce1c4a10cc481020d06061189767030107a631c88d4825f04bc02b4097812e0864092c12503d2049434d8f1a83d3079c0f48cf283d7079c5a340d381de034a083c1eb020d09be01d81a883d707ac11082671e6907ae7a282051e71049604b81eb024909b67ac853f1db906662df923482f33f847ed82211f89041e7d88fbf04023f4a052c27f232d025e13680bf02f20dcc00c819f03d607940838533012e457c137409783ca07ac2998097014a472cad64107833e05e400c837324c609b405f8001020e56b40528199228909be931914482f309b40bc80be84db09b4094938d031509b60638378810311140404269888e0202133c443010101f603e808084c7135404042618b02020212fc4410101094e21f8080848f))) (q (ReplayFast.packedGroup 6 0x17e400c410d8bee0062082c5c10031040689c801881fb03f47d782691c4103f60fd82a081eb5aec0248d7081cf091c82140df81be039c72882531cb5039e134825f2075037e80e8e3b03e6405206bc067035903261b887b6818f163c00c40bf89d6006205bc4ed003102d62ff80188087160c00c4005a20a2cdc00c8e1101be48bc96691050a9600643f492cd02ce1ec40219327220a015c8aa8a0b0976597c22b8cb5000a3272021d22f220a0df41ea90730032384406f83d5259a0f0416091170381009634d80010d25006e14881008033006402181210f6900660c28703004a010c05f84ef0036006409c8213016a0ecc85c8373072a13f409b930311de204c9c090010dc203d470a87ee816b084c00d8703004a02d409b85bd0086061409c80190242035c2c3895f264902d69c681848037084c02b8185008602fc27780b5026e4b5c49194612d36069414c80c500360df4b3740b5830a1c0c012811b03f205b41d983230bae0f4c3818025008602fc2778d4704864fd40d180b511de204c9c0947f2002509c370875b01ea06549dc92951626185408286ce816b16f41d8880711be205ca299091284605a4062848f0e821abc42382ef0a020ae4419838c80d722c4001913680cf00ec0974065813204ba021c175016a4e3402180c700ce043405a812902725184a9685c7247a51842a281290e92442cafd8a272cb9010e02b80c725ae069409c80b70a06019c05a81390bbe0434a3094830086108c03581731d920194afd406b816a171c91e816700ce04e421185df0e060094086806b0ada148c2c281d90302200c33a88d701921d6c3a28782819304a40c8856b250257ea063c0b50a8a07fa05dc5df1d9902d60b0806680f307ec7df406782521ef43da8067031501ce0ed82a680d7151403c812900d600240da82551da501ae035938d0b0a0512035c07900ce04a41db854501764e3402b807b09ce01ac12886db00e653cc2d28aa1237e29d4b92407380ae01cc09480b5025654b409881b080d704a405d938d00e60324063806b2d0d031e2a28a75018d0326094807900ae01ec273828a818f015c1db854501b2070c1f583392b6501ae02b807b09ce177c03c8f19016a07342818ebb018e039c062817700ce0edc0ad890b040e01ac8aa85af090e129c476822b0306032205dd38d00f201cc033805700f658dc20c85df076e15148bb930f296608d4aae40b59e32071c769407984ee01ec2c790a300f500161d587450009019e0338079220a08a2033c7b10f5e15140948067076e01e410596812736441489f890b02720174034899d2736177c2818a27051606440b880ba80f304a403385c90225019e09487b10a8a01e40338e9701fa07fa03cd38d0f6215140ff87b104161ebc0bb80b500ae069436995a7023a09f403c821106fa45cc8aa8e190dfe56b208ec7b1076e08441ea811d22e64554160861b2c8a067c0e0ca3504d6005a05ac7b1041604a402b81a50f62082c3d78f1107d602d20d2c367016d064e0428263168d0566123820f033a38ba097c041029d043627784eb017e0a7427584ef021a02dc27784eb017e04bc108870302b20092097c4ef09d6062c09784eb07aa1bec277810d2ee60df489383d50b8e1d240e8830c825f13ac0b0403380be00ca091c07f1be5044e1db94f281cb236400088d481ab16fc2c785230a1e14849f8404f85e2013a05dc1ad0a460422019c5bf015a42942c18ecc805b12ac7424001860a18d40e4802d1ea617fc31b8635005a00042668236805b00040e4863b0c7218d431b868d0d1e03940c98ef701aa00b43db841f051a24fc0d280ef00660bfc7944033817600cc79440bb85ae3462019c36d025d00b609186350d1e1a3431b80e50326072406a85fb0c763bdc000827d0f620ed405d8113005a20744128033038253a4a7682a505860a8a019c0bb0d1a039434780d5032617ec0a7814b054a0b0c01940bb8d1a039434781c901aa18e40c98123076a0edc2fd80ef01760534161829e824718d431d80010d1a035431b89450f6e4b6c091868d0c6a18dc34781c901ca03544a287b70326000431d860503c6044c07780bb22c2459433341e38c6a18dc347868d0392039406a894503261edc31d8ef7044e0004303860505a20ab41f782bb07aa459c13d86eb03c6345213dd041065a3fc2089c7b71dee3a44744832d05f20aea06ac6370c6a0352072c6350c6e0c04182830709da09ec0d2841f051a03bc08980e51d0e1dfc74141138c6e18ec00084cd1dde0cb40898fd884f71a343db8305060e13b4180868f000218ec31c86350c6e1814304860b0a6613843b1830f05765bdc791853b0a7e0c0c196827b0c8a3b82181c3031dea119c6f7430f800218ec31b82f8860f0c1431c86371fc90c1631a86370d1a03563da80d50f790c060008f1085771edcb628908844f000431d86350c6e1a3418082bb0d1a05dc00081c9044e17fc79442278d1a1a3c000863b0c7218dc11381770bb6461c0bb86051e4a5bdc10082031e4d0c0eb7b80811de50c0634686370c6a18ec0e48001220205dc2ff8ef7055a360417fc32d1ead0aee6c082ad834a47dc83687b6806718ec0e48ef7000218e431b827d055a209c40f80331f590ab60e4827d054500a60148e1285473e2444a8fba853f0b8c7d6403380663e7c4308fce8413) (q (ReplayFast.packedGroup 6 0x2d4331866d0d5e00b2007c01302ce046c05a800f0db61e7400f8010805b03cc0378f5080231b6c016820d122653d4008909e805b064c01280ef1ea239bc0f3817d168d003e009827f005a064c00782cd004a004c05a86af0f6e1f54043809102a63bdc0e8825a812302d40798f510c4e021c45d81531e0e19446fd40878aa2162447e408180d203da016c013023602d400f400f8026046c05a800f003f00b400f814c805b044407b400f801e00b454f815303b202ca016c013008604ac9568025002602d427084250ec6000c798876101bd003e09592ad076a0094009811b016a00b404088bb084a0acc15a800f05c20facb4a408182662a64102917301860932016c013003f010c0a94013814e004c097812b1ae2009406c802d003e004c097812b1ae2009495686db013612bc256917321e2020403182b3056a024c19d83eb05c9020600f8013025e04ac6b892ad0eca00b40cf8424805b007c009812f025635c4107811d0059007e009812f025635c4012801e8027029c0768013004a02046b881c9020a0b52010c1630469004e00f801300ae03b406680a7041e026c13e84af095a021c16681e901fa04dc281956d09c209140d28f091eba3d641348055045e209c230881f004200e44488ef8803f029c083401381da029c06c811d0026007c3cc81250a59007e07680a701b2004c00f811d021a12a409285ae803f03b4053821901b2047408681430daa18f49f9853303ca090a009c0ed0f6e004c05380ed003e0362009c0a701da036425684a5095e026c08e810d03b2027404884250c2235c4b5d8beb0b5e1e643ce85330932141c0ed8413043e004a06cc04b028205d403184251ae204140b940cd816e083a053d1190c7e485c06c80ed019a054405b80a6819b04ac1f68d5d0db5029e07687b722324ac47988a9f01da03343c687990c7e06cc0bc8093014e3a140e6cfd304663882053d11925623cc407680cd0f1a1e6431f81b3014e5aea0c5ce57208e08f48174179a832029e16680a682a303b409b87b703920b52076c723041d033631f87b70f3206cc06640d9a5622a7c06c40a780421d9c7918f5f1df23b0c394832f115902060128d710f32198c08e80b501da14b200fc0870f3202d408e92b5014e1b2c369801f010203b410c40818cc602d404080b5046e08ba043c0b528325aec36d8799014e062c3b18086824b02d408380ed8a0e026c05a80e5283200946b893370f321e74299820900ba03b401b841281db0aac07682e881fb047405a810d281a1f72066c24109c1026e34d80cd016a026c055c0fd01033ec47e980811c45026e0558125019a02d488c809b0db604ac0a8409ba562036404d83ed0f3a1eda04dcf31242e4ac406c863f08d6357404d825482a33cc400192b101260364065837917ca0542055c11d024a43cc06680ab016a4ac404981cd01b24dac90b863f2232043400e869b04a212a410385150a0a099cb5d87691c0e33bc0bc426784ce0fb41dd837884cf00c46ae835704ab04ac1bc42518c7e050c9fc88c5057a1b620e6c4af005a4fe446282bd2d7502ae00e869b016a0864257876722ba49343db87990a6607740554125819a02d402b812504a2073405b807b03d5094609280cd023a02d49588f31000e000c0498231046b12ac0db41cd8d3608ba092c057019a1a6c05a8dff1eb2073411a92b11d89033605b8a9f023a02d4092864504a200b40668d7084a32a7c34d80b5020d04960598125153e1a6c05a81f1271e018c0834243a66e140c2828519242602aa11bc1fb04d2069211acf5901023cea118c23103f608ce11e8f448457019c79842058daa487469f419d8e3e03d4012415982d204dc7664141833a0812054c14102b205040548e3303fa38fa114c467129a0532107c13702e502a60a0821b04be4012039c1d900e602a404e8229035108060b489f30ab60bca0f4ce9b1d3e099c75041d982ea01cc10080a9028a05a428181e903b6149c33681d88403051428181e903b62942039c20100e5082e05f802480e705a40a2820b026e05d42818ec9280e07a403980ae840305a40a2820b02ea3b24934419d833a07b4115419d8402083c0ce90068403403c1009020845708141108267200508a6281814502d20524441823282a305a40a8422782d200940b88284805700ac29b42238a0607a20a8c13702a1084e0cf818b0cda1cca065c6590376032c0cc42118272082a102c205201a401410a9016840b084480f8205206908460fe82532051082e05b810080330a4c00c420984120062103d5d5003100ce019801884070bac00c40d581aa00620ffc26f003106660cc801883d3491c00c41e383d2006202dc05b003104f609e801881bb037400c40fb81f600620ecc203003106a60d48018836706cc00c418d831a0062074c0e90031005600a801883a309d400c41c9851e00620e3c937003107061118018813f027c00c41b1950a00620d2c7eb003103b607680188347277400c419f90fe00620cac9fd003106463cb80188317182c00c4185a30e00620c1d081003105de97c801882eb46d400c4173a27600620b6c6df003105a62ec801882cf17d400c41618be600620a2c58b003104e62ed8018826f16fc00c41318f5a0062097c7b3003104ae3d880188253139400c41218c02006208ec5fd0031046e2fd80188227) (ReplayFast.packedGroup 6 0x5f458d402f84fe148c31c8469000e000c09e8281008606da013d28f1ce9008e01080b505a6395472180b70046198410540239ed6065429d84e08043008c0178403059e009c0108161094a480c0374021822601b409e8087037a0082017c6630416009e011802705f63932013c02304be3d4a011c023004e129402a818d011e446425784ad117601ac1418079005d015601380bf0046014480d40279e7a04e4013802300aa06340358137207216bc123850f2085015688c8027004612e425b8081117601ac81c8283048e410c2908523005f3dfc75b904f1f3641447688055211a00ba040c4b9004e008c021808101ce40e2040c0cd223244dc02082ed1cc62c6c0d38247023d009e0118e371cb218e42078137000622c48bd8043094a05ca011c0231c6e009c72a81ed1c9a020472f808f8272129428a4081804e1dec72a40798272129428b4027804e154c291806f850204f2013c6751176385c88c85231c160a0c6f381370a42143c09c84bd1cbe16bc6f0802f096e207411c8e5c804707cc037802300fe009c03c88bb2232148c09b85210a1e021c76781bf0101021e09c84a5040d02060f981fb08223e4c77b903f047e12f401786691d66207481e882504c901e601185530a460a02013c06f004607cc0fd90370272129428b8620804707cc0fd8675027a033481b807911760a247cc84af095a3ad402b9119209200247be8265104e20ac40f80270fb6224401182cd01de3a5203cc1fb03e604f481b8169026e140c12e406f8cea0b2c0f980b520210066031803b003101a60348e470442396a034c23b03f640ca028c663004900fe05b8174803f007c0e6402d8cbe009200fc01f047601e200fce1d0442388a00bc3cd21d5002e0248105029e053405c800b0a46144c29281ad00d20682005c043029e053405c8049273603c48b0806701ae109425f86050c1e19b409886d901be040c2cb4001816a002c0a6814b098e018c01a8019002e1a6c000808e8033472c00c40178016003c05a814d098e040c23280430b2e007a005c0b50222042c08b8115001600b400b827f007e060405a806700a205bc078405180ae02d40a78081016100fe05a803f009f019c89b403f805a05bc01286650d36042c08b800b002e059c05a84c30b5a045408d800f009e072c49f80c5027e03c40378051007e0abc1ad837101f211d473c404f802e02d4007803d009d02068cb80b5001e040c04081ff010e3d8c7a982151e91021e0e88127039616ec7bc8d411a2635249868a47121203e41b880d4810302d40c04017823612f4016800b0236017408d8135058604442a481150216003c00b827f014a015c0aa808102d600fc140818f0246061a040c0b500b3019c007893e805b148c00580b5001e00b401ec13f127d00b60858111029e00f400b817b01e1002e0858111023602d40078013002e002c016805902be12f400780b50a46059c0af81ad02e215ac0d681711e463c5c17b859680df0bdc14f4059801e02d4088802d0026002c085801702ce046c02c81d100ba130c0d685ad0d36059412482a9072a42f4051405d8a0e12f202cc50704b249b2016c13f05da074449f4013800e0ef2005c111022a042c08d80b5001e002c00b8163097a004c016869b226e0144064877c80a3434429a402d816a06b40d4827f0369004e09f82ed239207440c0400f802602d408d8167001e00e402c8f3100ba03d40ce9561035a017c037848d002e056c0288081091a12ec3f78049005a1eda040c00f007201740ce80591e62004c05a80f52ac206b408d816700de123435185ad098e002c732406f83c216bc2a7816320bd017602c8f310072003c00980b503264a0402e91c104b5017602c800f00264a0401c81931e6202d414f40598026003c13f8043214901469cd8a670db500e6009804300231c7c01c8013016a0604008800f214a3cc201cc011001e004c2a9806d007218a479840398026046c007806d02625584a0580110aa619c445b87170072013404a90a5002e058c25e8f2311da588a01cc013001e01b40989561281600442a98671116e1c7c09780b51572043c06f8051050e33ba014cae715962c4200fcfb91fa2094c7f0400f8026010c00980b50236003c38f81310e2e007c01481811176013402c815300c61194a058095007212f447686a480733c8c283801701c600e48a28cee80b3053408884bd0102141c08c940a8053007c00787170e3e004c05a81810052010c45d88ed06161a92014c013016a046c007871f003e0604099800f0e3e007c00980b5030201a408d84e1097a155c927401f802602d490b8a9f0456010ca748256801f004c05a800f00522a7c1158193003e3b62014c00f002602d4014819d030100b602480151ba100a60078013016a00a4a0c81808053004c05a800f0052131c07281808053003c00980b500521a6c0d6827f016500a60c9800f0026059c05a80290c820b9c125802d035a53a486980e50536130c90781c4805b09fc8a34029801e004c05a80290f3a35c4012818080530b3413e80290026046c02e912114ce05ac0078167016a06042ac80e523365c3c1744029802602d40c9800f02ce48440d68635004a199436a864b00b200a43cc82952bca0b148a18ef6803f0b8c6fd8f370a463b040df813c802309fc009400f801e03d40c98d710026)))) (q (q (ReplayFast.packedGroup 6 0xf4c00083cd160900a6000813100aa15fa011c0010045009e05f845f00a100960008256800704e405f80030309008e0d780ac803304dc2558194802b00044f640138002140c02181bd00f609840f3809b044e394a000c0870001002e09b8092800302dc06680730026002c04c808d02360064071802300ba00fc114802702a6000402480150fdd006600580cd0236004c04080b70216123401184c88017006400980b7029a12fc066800b001e016200cc0b7002600fc1144015a1ba0f1406d935c80270064014802501ea00b400a80b7098e00f40094029816e00540c04019816e00540c08015016e1c7c49f80190027005405b8012803304fca084015819a000c00a8039019a148c05b8067035201bc207401580320334291804f016e019c11581a9081e040c3028607002a1c04879949d084a00a201cc019019a148c05b80670352165a00cc03900760334027852303fe148400c840f29c23c8c0268f4b0ede3d1a01cc04f0102033405b811b00720534393850f097616ba040c1670199013e05b804e80ff01dc032c00900ad010609b8368805302d403f82030006019413f80571e62022c0da8041005101fe13f80b5040601dc01782250076451c0c9840f0926182490984c680df5384791404d826e03340b3800300de143c2d7812f0a461484026406f882201bc38c80bf030101be20880bf098e104405f813f00de060438f893e80df03340b381370a1e16bc05f803922be12ec393404d8132020405f803922be103c88c87270c0a12ec0a580bd009a01bc1584079816601ce00180cc80db4aec1764069876a21ba02fc1290049012e0ef8045025201fa022c04500e6471c108827f00c622c400480771e4609b404081e70b2d0116040804502e2084413f80090095011613f821100120114025c5670a7a01da022c27f04062a4c207827f14a25382004c27f001100860098051004100463b08cae80130844004801109c21d9c0e28fdb01460902004c04b00220114108805f09c20024b21816b249a1d9c0ea853d08ce2192025c011008a084402f84e10146003c935804b048239c2025c011042200240be4045814a012c034812902124b9c0224069814a004406688bb00d21382025c0a50612020402580a7003d012e025806d03de01e4107406d80da4934257820e80db01140ee806d02720044065812902010116025801103ee07d4022815b00da221c0dd404b814a012c09480a5015502a6022924d01820642053c12904e205da052c0a50022033410b40a5841e02040948170802302040a28011012e02762818226812f04a40ba401180e6004202fc377012d00460a2812b00220dcc02f809d1e4237cc78c8f1b231e07ec0ba850308b2498204ec73f0022051409b8175030607741b4405f828a08641098011028a07741114011828a07d40d58169026e140c1798678800f04dc13f81770102003cab187b704fe06241b9908f03e2017c0038199110e2502003c27f019a001c04e8011295e0752051c13702ed00de07480370c8a451c8ae409b8086056204ac1390381024e0638176812304e40b640878272071a040c0bf00fd0186176806080d31d9c3b08069031501fe13f820e80b73ea402d407d8152093c084406b819a03ac21288b10c0a47d4025816b006a078a030c1a71635015605f8174805f00bc02a401380260a7a017c02f043607cc7a3402184b6008416f40559e860a5c7a84041833636c2014ced71dba085476c40118a06010c09b8169280e3b240574003800609fc02180c7002200a479181c500f601f43b08b948053010c3b3402184b607cc16d401184fe031c00180b3002237dc01080b5025e37ec34d82dc8043031c13f8003016600446fb802925ae008434d8dff04a602d412d402987021a9c6fa402184fe031c00180b3002237dc0108dff04a602fc12d402184fe031c00180b3004202fc6fd4021802209fc06380030166010c267801311621c7c075893e8023018409780c70086000c27081670a46143c13f80570082004403f807b00510046001850f0a46059c0208055018e000c13f80b300c2010c008802100d612546ec4041826e465c53385af008244ba02ac04100a901ae13f80c7000602cc05a8dfa80c3031c05a827f000602cc02b81931bf61a6c03d81eb1ea101562878137247216ba017cdff042a37e2001c003016e3c5a001c0c7016e003c0b3827f008604dc02a80030a42143c291911900ce44dc2d780bd00d601bc0178061027e12ec0058000805f04bc017406fa5ae4b7c078402f80ae0e040e7802e80c302dc13f80c70006053403380b100c2103c0358607098e181400a87b70e020adc06e40158c0e181400a870080d7143c05b80c7026e00640e9400380aa031c13f800300d604fc058806300de504434d406f8162018c05b818080d7031c05b800f008605340358229097e002c02c406b818e004a001c055018e02dc02180e1006a000c114801385fa07f412f8df8800702dc063800f0006004c02180d70016051c02cc72700010156063827f00aa02dc02c4055816e0872017c4cf00ce44dc20794e11e463cb410a876f1fd9009e05b8829001e1c9a011c063153220a2010c0210046380410d8f52804300847a440238042008c05a82d28047008c01080b50591008e01780210046009c94780b72232132c8cb82bf05da) (q (ReplayFast.packedGroup 5 0x14740038045008e12340c6800100aa493a03ec3c300fe005c0fc803500d7015c03b8261016a014e7388dfd00a619ca00bc08903f2005c02b80771bf6003c04580dd127d005e0fc81bd04fe00d40ba808900020904747806b002e01f203fc105012500a61ee808110a65db2009c3cd00b1000e001802900250006000807e80d300a4034406d805201b204cc139015100de000803680a300a402840958002026a046c029044d022e0008cc68113098c0014033800204e401940878052165a041c0290141020600080fa80f7000401480d280ef01ec001407580021182039c029012901be00080ba80cf00046f5406185b2000a02fc00109c10176000807680b700a40b84059aae2000a029c00101d5013eb438002809b0004b474047800258aa020d60d000500fea258002806b03440014031800203ba015c0291891009e0148da2804b00a465e401b8052314a00bc001006a016a006c0b50041001e00d80270155000e0058025008600040018009026e05d4026809b008212ac00f400380022cfc0148001000e015c5a38003018e010c0f3800d1685000e0008029168e000c0158b4301460b1a001c13900060612006c36d002d000e014805f0002001c02b802b168615e430886050c1e0034331820f0062011c01f8129000500fe000803f06ba0aa400d91f500c1011e00380570af20db4795400d82720614014800100622d1c09481e7000200a45a3800700ae00ac5a1857920861afc58d836d07ba1edc1e195810e7e1e2c00688ce8063083c094800e80570f74015802d80521eda015c0010052140c003805706da0f745a380a3009e014c1bd4007800200ac1ee8047079a4ca40038029000200ac5a388ef11be022447b885d079a019c1d1806f00ba2ccc8a5947900ea2ca458d8b0f013e033c12580308057019c000802900b22d1c03983dd005a0e8c4cb8b1b258a2c2c1e18105114e01dc015806f0362003c85a4073800e017202cc029000200ac17a806f168e020c4cb836b06c22c6c0398058805702041d183dd005a06e41f2885310aa201c4ab8087000200a48389075168e08b4015408780022c0a040c029000204e407f827f168e2b9457586eb270623bc46f976b15f204140908177099e079c475407380022c3c86f8b2880e31d448fa81d70272122c01481710cda080a037c0c5079a06e4033c00101fe2bba02ec00106c22cca02cc001166501560148171116e080a027c02903ce09841138ff280574e0c01540198032067a026c0290139008601480208097010c03840498052068a01fc0bf02b900f613f8148807704dca03401580960052001c0030d3500e600080fe805b) (ReplayFast.packedGroup 4 0x79c96b805d193e0d9c13c876107120e0c1e8817f19222344002883700c23202004c01300160022009c00f00550026042807704c20db40048007002a3c42007c1f9037a002c1308077006a003c00980891d1e022c7244013801e00d4005807704c207e40de8052801f00d400580b5011201dc0fc81bd1bf6022c00740079bf602d46fe4001800e00046a3805e8003025c0038003000100260f38f59016a004a003c02100ae002413f800700e6047401680230012001c13f85030096006425582010076007a011c05100b604ea010c00b00ca0174120805704fe3c62000c0010055005e021806f1bf9004e0f380851ea10006000800b03f200c40098009006a003a009c0131a4a0eb401f880b0fa209cc013400f811201ac737400782520122000c00b0052001c0138041000e00040148da4800f000400b80070012015c03b8df2800f00241da81f900f2022c0038021001e092c03a8202801f00240fc808b001e0bb2010d11900d9005e0048057076a00040fc801722320084045806c804301dc0448dfa802f0004010800903f2022c003818100c6003c0114007810601a2000c07d006a09fc0de83c300fe005c0079581000e090400085030ea2023401e8071032e39cc920808f0461001e1e1807f00fa09fc0079581006a06f400b81f91ce2))) (q (ReplayFast.packedGroup 3 0x140078087010a001a007c05b1e450036001800d22d606f400780050386019c009804f009a0ce40ab40138002000c006916b001e04ac03d400f8006493409b820f2522002e09b800307ae06f42d6850302590026005800f001100360068011826e024c007c043001d0036004800b001a003e1308077000a37f2006c00307ae02640068005800a04a40488005837a001404a8009902a00040084005837a002c001803322d9000e09b81bd0016098403b8003002e0172001c00500160224001800f28f6006c0f390f318521bac86295b6800b002c044807704c2000c0de8037000d000e0058001001200940078bf90006) (q (ReplayFast.packedGroup 1 0x140008caa800f000c02b83cd000200e402c8bf6800b0194001c00d018e000c004924d001a001409b800b097a001c05a802e800f004403b800d0ada) (ReplayFast.packedGroup 0 0x5000200740014005800a1d9c927805c8007000c02b4001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38105 : (runProg 6 (evenMask 217) (s38105,get4 s38105 0) p38105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h27 h38 h60 h63 h64 h80 h88 h91 h102 h103 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s38105 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3437,Z7730,(R u1 Z18 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z4316,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5069,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),(R (R Z6788 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z162,Z3706,Z162,Z162⟩,⟨Z992,(R (R Z4506 u27 27) u91 91),Z992,Z992⟩,⟨Z1868,Z5211,Z1868,Z1868⟩,⟨(R u60 Z2648 60),(R (R Z6974 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z317,Z3980,Z317,Z317⟩,⟨Z1190,Z4771,Z1190,Z1190⟩,⟨(R Z2107 u42 42),Z5408,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2835 u127 127),(R (R Z7412 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨(R Z1465 u124 124),Z4927,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2262 60),(R (R Z5594 u27 27) u91 91),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),Z7555,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z7770,Z35⟩,⟨(R (R Z773 u77 77) u80 80),Z4361,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u103 Z1808 103),Z5098,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2521 113),(R (R Z6822 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨Z1023,Z4548,Z1023,Z1023⟩,⟨(R u38 Z1949 38),Z5237,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2708 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4008,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1304 u91 91),Z4808,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u106 Z2176 106),Z5439,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2878,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z536 u27 27),Z4165,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u29 Z1502 29),Z4955,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5658 u27 27) u91 91),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u63 Z3228 63),(R (R Z7636 u24 24) u88 88),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3540,Z7812,(R u65 Z68 65)⟩,⟨Z901,(R (R Z4422 u27 27) u91 91),Z901,Z901⟩,⟨Z1831,(R (R Z5127 u27 27) u91 91),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6850,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1070 93),Z4694,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2023 103),Z5271,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u38 Z2751 38),(R (R Z7194 u16 16) u80 80),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z383,Z4060,Z383,Z383⟩,⟨Z1344,(R (R Z4839 u27 27) u91 91),Z1344,Z1344⟩,⟨Z2209,Z5495,Z2209,Z2209⟩,⟨(R u60 Z2947 60),(R (R Z7451 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z568,Z4204,Z568,Z568⟩,⟨(R u93 Z1534 93),Z4981,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z5715,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R (R Z7655 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R Z4471 u27 27) u91 91),Z936,Z936⟩,⟨Z1851,Z5179,Z1851,Z1851⟩,⟨(R u113 Z2603 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨Z1128,Z4747,Z1128,Z1128⟩,⟨Z2049,Z5335,Z2049,Z2049⟩,⟨Z2787,(R (R Z7304 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4084,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),Z4906,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,Z5532,Z2236,Z2236⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7472 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z600,Z4248,Z600,Z600⟩,⟨(R (R Z1628 u24 24) u64 64),Z5017,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2421 109),Z6743,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3384,(R (R Z7676 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7736,(R u65 Z22 65)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4322 u27 27) u91 91),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u106 Z1752 106),Z5077,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2508 113),Z6799,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,Z3722,Z166,Z166⟩,⟨Z999,Z4514,Z999,Z999⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5218,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2664,Z6984,Z2664,Z2664⟩⟩,⟨⟨Z329,Z3988,Z329,Z329⟩,⟨(R Z1196 u88 88),Z4780,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5419 u27 27) u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z7416 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u106 Z501 106),Z4138,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1474 29),Z4935,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5603,Z2273,Z2273⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7570 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,Z7776,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4375 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z5104,Z1819,Z1819⟩,⟨(R u49 Z2525 49),(R (R Z6826 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z187,Z3767,Z187,Z187⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨(R u103 Z2007 103),Z5245,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2720 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z353,Z4028,Z353,Z353⟩,⟨Z1317,(R (R Z4814 u27 27) u91 91),Z1317,Z1317⟩,⟨(R u106 Z2180 106),(R (R Z5448 u27 27) u91 91),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2895 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z545,Z4174,Z545,Z545⟩,⟨(R u29 Z1506 29),Z4962,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),(R (R Z5667 u27 27) u91 91),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7641 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3564,Z7823,Z87⟩,⟨Z920,Z4429,Z920,Z920⟩,⟨Z1835,(R (R Z5134 u27 27) u91 91),Z1835,Z1835⟩,⟨Z2574,Z6856,Z2574,Z2574⟩⟩,⟨⟨Z255,Z3832,Z255,Z255⟩,⟨(R u93 Z1083 93),Z4715,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2027 103),Z5299,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2764,(R (R Z7227 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z402 u88 88),Z4064,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,(R (R Z4847 u27 27) u91 91),Z1349,Z1349⟩,⟨Z2217,Z5504,Z2217,Z2217⟩,⟨(R Z2971 u42 42),(R (R Z7456 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z575,Z4210,Z575,Z575⟩,⟨(R u29 Z1555 29),Z4989,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z5745,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3321,(R (R Z7661 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z962 u27 27),(R (R Z4476 u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1855,Z5193,Z1855,Z1855⟩,⟨(R u113 Z2613 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z294,Z3879,Z294,Z294⟩,⟨(R Z1142 u88 88),Z4753,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2063 103),Z5347,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2794,(R (R Z7340 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z460,Z4107,Z460,Z460⟩,⟨Z1430,Z4910,Z1430,Z1430⟩,⟨Z2240,Z5545,Z2240,Z2240⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7477 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z607,Z4260,Z607,Z607⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5045,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6764 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,(R (R Z7685 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,Z7743,(R u65 Z26 65)⟩,⟨(R Z722 u77 77),Z4329,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1765,Z5086,Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1009,Z4530,Z1009,Z1009⟩,⟨(R u38 Z1936 38),Z5224,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2673,Z7013,Z2673,Z2673⟩⟩,⟨⟨(R u103 Z333 103),Z3996,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1200,Z4788,Z1200,Z1200⟩,⟨(R u106 Z2165 106),Z5426,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4144 u27 27) u91 91),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1485 93),Z4941,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2281 106),Z5615,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7597,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7782,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4384,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,Z5113,Z1823,Z1823⟩,⟨(R u49 Z2531 49),Z6840,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,Z3774,Z191,Z191⟩,⟨(R Z1037 u88 88),Z4583,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2011 103),(R (R Z5253 u27 27) u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u38 Z2737 38),(R (R Z7115 u24 24) u88 88),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨Z366,Z4042,Z366,Z366⟩,⟨Z1329,Z4824,Z1329,Z1329⟩,⟨(R u106 Z2185 106),Z5454,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u49 Z2908 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z559 u91 91),Z4183,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1510 29),Z4968,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R (R Z5694 u27 27) u91 91),Z2329,Z2329⟩,⟨(R u128 Z3306 128),(R (R Z7646 u24 24) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7834,(R u1 Z92 1)⟩,⟨Z924,Z4448,Z924,Z924⟩,⟨Z1839,Z5143,Z1839,Z1839⟩,⟨(R u49 Z2579 49),Z6861,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3859,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1114,Z4735,Z1114,Z1114⟩,⟨(R u38 Z2041 38),(R (R Z5315 u27 27) u91 91),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2775,Z7278,Z2775,Z2775⟩⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,⟨Z1355,Z4857,Z1355,Z1355⟩,⟨Z2223,Z5516,Z2223,Z2223⟩,⟨(R u106 Z2989 106),(R (R Z7462 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z585,Z4231,Z585,Z585⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z4997 u27 27) u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2386 45),Z5779,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3335,(R (R Z7665 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,⟨Z981,(R (R Z4492 u27 27) u91 91),Z981,Z981⟩,⟨Z1860,Z5197,Z1860,Z1860⟩,⟨(R u113 Z2617 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3883,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1146,Z4757,Z1146,Z1146⟩,⟨Z2073,(R (R Z5358 u27 27) u91 91),Z2073,Z2073⟩,⟨(R Z2810 u39 39),(R (R Z7400 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z483 u42 42),Z4116,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1450,Z4917,Z1450,Z1450⟩,⟨(R u60 Z2248 60),Z5575,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),Z7496,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4270,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1659,Z5058,Z1659,Z1659⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6780 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3412,Z7708,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,Z7749,(R u65 Z30 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4350,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u103 Z1796 103),Z5091,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3758,Z179,Z179⟩,⟨(R Z1015 u24 24),Z4538,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u38 Z1945 38),Z5231,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2678 u124 124),(R (R Z7071 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4002 u27 27) u91 91),Z340,Z340⟩,⟨(R Z1278 u27 27),Z4800,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u106 Z2172 106),Z5432,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u128 Z2871 128),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,⟨(R u93 Z1493 93),Z4950,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5645,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3195 128),Z7613,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,Z7803,(R u65 Z64 65)⟩,⟨Z894,Z4407,Z894,Z894⟩,⟨Z1827,Z5121,Z1827,Z1827⟩,⟨(R u113 Z2551 113),Z6845,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z4680,Z1042,Z1042⟩,⟨(R u103 Z2016 103),Z5262,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2747,(R (R Z7173 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4051,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,Z4833,Z1337,Z1337⟩,⟨Z2189,Z5462,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z563 u91 91),Z4198,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1530 93),Z4975,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z5703 u27 27) u91 91),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7650 u24 24) u88 88),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z931,Z4462,Z931,Z931⟩,⟨Z1845,Z5152,Z1845,Z1845⟩,⟨(R u49 Z2589 49),Z6869,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3866,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1119 u24 24),(R (R Z4739 u27 27) u91 91),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u38 Z2045 38),Z5325,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2783 u102 102),(R (R Z7299 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4075 u27 27) u91 91),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,Z4896,Z1359,Z1359⟩,⟨Z2230,(R (R Z5526 u27 27) u91 91),Z2230,Z2230⟩,⟨(R Z2994 u124 124),(R (R Z7468 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4239,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1593 93),Z5006,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R (R Z7670 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3677,Z158,Z158⟩,⟨(R Z986 u91 91),(R (R Z4496 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1864,Z5206,Z1864,Z1864⟩,⟨(R u60 Z2639 60),(R (R Z6944 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z305,Z3934,Z305,Z305⟩,⟨Z1167,Z4766,Z1167,Z1167⟩,⟨(R Z2082 u102 102),Z5377,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2820,(R (R Z7404 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,⟨(R (R Z1461 u91 91) u124 124),Z4923,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u60 Z2252 60),(R (R Z5587 u27 27) u91 91),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3062 60),(R (R Z7509 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z671,Z4298,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2472,(R (R Z6784 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3427,Z7716,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,Z7733,(R u65 Z19 65)⟩,⟨(R Z696 u13 13),Z4317,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1712,Z5071,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z3716,Z163,Z163⟩,⟨Z993,(R (R Z4507 u27 27) u91 91),Z993,Z993⟩,⟨Z1869,Z5212,Z1869,Z1869⟩,⟨Z2651,(R (R Z6975 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z323 u39 39),Z3982,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1191,(R (R Z4772 u27 27) u91 91),Z1191,Z1191⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5410,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,(R (R Z7413 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u106 Z498 106),Z4135,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1468 29),Z4931,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2269 106),(R (R Z5596 u27 27) u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7567 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7771,(R u1 Z36 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4362,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u103 Z1809 103),Z5100,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,(R (R Z6823 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z1024,Z4565,Z1024,Z1024⟩,⟨(R u38 Z1950 38),Z5241,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2713 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4011,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z4809,Z1307,Z1307⟩,⟨(R u106 Z2177 106),Z5441,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u128 Z2880 128),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z539,Z4167,Z539,Z539⟩,⟨(R u29 Z1503 29),Z4956,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),(R (R Z5659 u27 27) u91 91),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7637 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,Z7818,(R u65 Z69 65)⟩,⟨Z906,(R (R Z4424 u27 27) u91 91),Z906,Z906⟩,⟨Z1832,(R (R Z5128 u27 27) u91 91),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6851,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1076 93),Z4696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2024 103),Z5273,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2752,(R (R Z7195 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z392,Z4061,Z392,Z392⟩,⟨Z1345,(R (R Z4843 u27 27) u91 91),Z1345,Z1345⟩,⟨Z2210,Z5497,Z2210,Z2210⟩,⟨(R u60 Z2950 60),(R (R Z7453 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z569,(R (R Z4206 u27 27) u91 91),Z569,Z569⟩,⟨(R u93 Z1535 93),Z4985,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z5738,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R (R Z7657 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z946,(R (R Z4472 u27 27) u91 91),Z946,Z946⟩,⟨Z1852,Z5181,Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨Z1131,Z4749,Z1131,Z1131⟩,⟨Z2050,Z5338,Z2050,Z2050⟩,⟨(R u63 Z2789 63),(R (R Z7305 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4099,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1427,Z4907,Z1427,Z1427⟩,⟨Z2237,Z5536,Z2237,Z2237⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4254,Z601,Z601⟩,⟨(R (R Z1629 u16 16) u64 64),Z5019,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6749 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3385,(R (R Z7678 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7738,(R u65 Z23 65)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4324 u27 27) u91 91),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u106 Z1753 106),Z5082,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z172,Z3733,Z172,Z172⟩,⟨Z1003,Z4515,Z1003,Z1003⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5220,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2666,Z6994,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z330 103),Z3990,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1197 u88 88),Z4782,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z5420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,(R (R Z7417 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,⟨(R u29 Z1477 29),Z4938,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,Z5604,Z2275,Z2275⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7571 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7777,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4376 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,Z5105,Z1820,Z1820⟩,⟨(R u49 Z2526 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z188,Z3769,Z188,Z188⟩,⟨Z1031,Z4575,Z1031,Z1031⟩,⟨(R u103 Z2008 103),(R (R Z5247 u27 27) u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2726 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z4032,Z354,Z354⟩,⟨Z1321,Z4815,Z1321,Z1321⟩,⟨(R u106 Z2182 106),(R (R Z5449 u27 27) u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2901 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z547,Z4175,Z547,Z547⟩,⟨(R u29 Z1507 29),Z4964,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R (R Z5668 u27 27) u91 91),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7643 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,Z7824,(R u1 Z89 1)⟩,⟨Z921,Z4430,Z921,Z921⟩,⟨Z1836,(R (R Z5136 u27 27) u91 91),Z1836,Z1836⟩,⟨Z2575,Z6857,Z2575,Z2575⟩⟩,⟨⟨(R u38 Z256 38),Z3847,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1091,Z4716,Z1091,Z1091⟩,⟨(R u103 Z2028 103),Z5301,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2769,(R (R Z7231 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4065,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1352,Z4849,Z1352,Z1352⟩,⟨Z2219,(R (R Z5509 u27 27) u91 91),Z2219,Z2219⟩,⟨(R u106 Z2978 106),(R (R Z7458 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z579,Z4212,Z579,Z579⟩,⟨(R u29 Z1556 29),(R (R Z4991 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5748,Z2382,Z2382⟩,⟨Z3323,(R (R Z7662 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,(R (R Z4489 u27 27) u91 91),Z968,Z968⟩,⟨Z1856,Z5194,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1143 u88 88),Z4754,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2064 103),Z5348,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u63 Z2796 63),Z7372,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z465,Z4108,Z465,Z465⟩,⟨(R u60 Z1431 60),Z4911,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2241,Z5549,Z2241,Z2241⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7481 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z611,Z4262,Z611,Z611⟩,⟨(R u128 Z1639 128),Z5049,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6766,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3393,Z7689,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,Z7745,(R u65 Z27 65)⟩,⟨Z724,Z4332,Z724,Z724⟩,⟨(R Z1788 u39 39),Z5088,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),Z6810,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3739,Z176,Z176⟩,⟨(R Z1010 u24 24),Z4531,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u38 Z1937 38),Z5225,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2675 u124 124),Z7014,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,⟨Z1254,Z4789,Z1254,Z1254⟩,⟨(R u106 Z2166 106),Z5427,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z506,Z4145,Z506,Z506⟩,⟨(R u93 Z1486 93),Z4942,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2283 106),Z5638,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7607,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7785,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4400,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R (R Z5115 u27 27) u91 91),Z1824,Z1824⟩,⟨(R u49 Z2532 49),Z6841,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3794,Z192,Z192⟩,⟨(R Z1038 u88 88),Z4584,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2012 103),(R (R Z5254 u27 27) u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u38 Z2742 38),Z7147,(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4043,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1330,(R (R Z4826 u27 27) u91 91),Z1330,Z1330⟩,⟨(R u106 Z2186 106),Z5458,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2921 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z560,Z4184,Z560,Z560⟩,⟨(R u93 Z1527 93),Z4969,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z5696 u27 27) u91 91),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u128 Z3310 128),(R (R Z7647 u24 24) u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z7840,(R u1 Z99 1)⟩,⟨Z926,Z4450,Z926,Z926⟩,⟨Z1841,Z5144,Z1841,Z1841⟩,⟨(R u49 Z2586 49),Z6863,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3860,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1116 u24 24),Z4736,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u38 Z2042 38),Z5317,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2778,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z4071,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,Z4864,Z1356,Z1356⟩,⟨Z2224,Z5519,Z2224,Z2224⟩,⟨Z2990,(R (R Z7463 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z586 u16 16),Z4232,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z4998 u27 27) u91 91),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5784,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3337,(R (R Z7667 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R Z983 u91 91),(R (R Z4493 u27 27) u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1861,Z5202,Z1861,Z1861⟩,⟨Z2626,(R (R Z6940 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R Z299 u102 102),Z3884,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1147 u88 88),Z4758,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2074,(R (R Z5359 u27 27) u91 91),Z2074,Z2074⟩,⟨(R u103 Z2816 103),(R (R Z7401 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,⟨Z1451,Z4919,Z1451,Z1451⟩,⟨Z2249,Z5577,Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R (R Z7501 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z615,Z4276,Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5059,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z2466,Z2466⟩,⟨Z3417,Z7712,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,Z7754,(R u65 Z31 65)⟩,⟨Z767,Z4353,Z767,Z767⟩,⟨(R u103 Z1797 103),Z5092,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2517 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z1017,Z4545,Z1017,Z1017⟩,⟨(R u38 Z1946 38),Z5233,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2679 u124 124),(R (R Z7072 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4003 u27 27) u91 91),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),(R (R Z4801 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2173 106),Z5433,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2872,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z519,Z4150,Z519,Z519⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z4952,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2298 45),Z5648,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3198 128),Z7618,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7806,(R u65 Z65 65)⟩,⟨Z896,Z4408,Z896,Z896⟩,⟨Z1828,Z5122,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6846,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),Z4685,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2019 103),Z5263,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u38 Z2748 38),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4052,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1341,Z4834,Z1341,Z1341⟩,⟨Z2197,Z5467,Z2197,Z2197⟩,⟨(R u113 Z2939 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z564 u91 91),Z4200,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1531 93),Z4977,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z5711,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u128 (R Z3314 u127 127) 128),(R (R Z7652 u24 24) u88 88),(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z932,Z4463,Z932,Z932⟩,⟨Z1846,Z5153,Z1846,Z1846⟩,⟨(R u49 Z2590 49),Z6872,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1120,Z4740,Z1120,Z1120⟩,⟨(R u38 Z2046 38),Z5327,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2784 u102 102),(R (R Z7300 u16 16) u80 80),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z4899,Z1413,Z1413⟩,⟨Z2231,(R (R Z5527 u27 27) u91 91),Z2231,Z2231⟩,⟨Z2999,(R (R Z7469 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z593,Z4240,Z593,Z593⟩,⟨(R (R Z1604 u91 91) u127 127),Z5007,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6719 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3357,(R (R Z7671 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3679,Z159,Z159⟩,⟨(R Z988 u91 91),(R (R Z4498 u27 27) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1865,Z5208,Z1865,Z1865⟩,⟨Z2644,(R (R Z6947 u24 24) u88 88),Z2644,Z2644⟩⟩,⟨⟨Z306,Z3975,Z306,Z306⟩,⟨(R Z1170 u24 24),Z4768,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2083,Z5378,Z2083,Z2083⟩,⟨(R u103 Z2823 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z492 106),Z4128,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1462 u91 91) u124 124),Z4924,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u60 Z2259 60),(R (R Z5588 u27 27) u91 91),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3066 60),Z7546,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4306,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5063,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 Z2473 128),(R (R Z6785 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3430,Z7720,Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7734,(R u65 Z20 65)⟩,⟨Z714,Z4318,Z714,Z714⟩,⟨(R u38 Z1724 38),Z5073,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u113 Z2506 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3718,Z164,Z164⟩,⟨Z997,(R (R Z4508 u27 27) u91 91),Z997,Z997⟩,⟨Z1870,Z5216,Z1870,Z1870⟩,⟨Z2660,(R (R Z6976 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z325 u39 39),Z3983,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1193,Z4773,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5413,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,(R (R Z7414 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z499,Z4136,Z499,Z499⟩,⟨(R u29 Z1470 29),Z4932,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2270 106),Z5598,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7568 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,Z7773,(R u1 Z37 1)⟩,⟨(R Z776 u77 77),Z4364,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1815,Z5102,Z1815,Z1815⟩,⟨(R u49 Z2523 49),(R (R Z6824 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z1025,Z4567,Z1025,Z1025⟩,⟨(R u103 Z2004 103),Z5242,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2714 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4012,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1310,Z4811,Z1310,Z1310⟩,⟨(R u106 Z2178 106),(R (R Z5443 u27 27) u91 91),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2883 128),(R (R Z7434 u16 16) u80 80),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z542,Z4168,Z542,Z542⟩,⟨(R u29 Z1504 29),Z4960,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2314 109),(R (R Z5661 u27 27) u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7638 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,Z7820,(R u65 Z70 65)⟩,⟨Z907,Z4426,Z907,Z907⟩,⟨Z1833,(R (R Z5132 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6853,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2025 103),Z5275,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u38 Z2754 38),(R (R Z7196 u16 16) u80 80),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4062,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,(R (R Z4844 u27 27) u91 91),Z1347,Z1347⟩,⟨Z2211,Z5499,Z2211,Z2211⟩,⟨(R u60 Z2959 60),(R (R Z7454 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z573,(R (R Z4207 u27 27) u91 91),Z573,Z573⟩,⟨(R u93 Z1536 93),Z4986,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5739,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3319,(R (R Z7658 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z959,(R (R Z4473 u27 27) u91 91),Z959,Z959⟩,⟨Z1853,Z5183,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,⟨Z1139,Z4751,Z1139,Z1139⟩,⟨(R u103 Z2061 103),Z5341,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2791,Z7323,Z2791,Z2791⟩⟩,⟨⟨(R Z455 u77 77),Z4100,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1428 60),Z4908,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2238,Z5537,Z2238,Z2238⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7475 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4256,Z605,Z605⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5042,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2435,(R (R Z6752 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3386,(R (R Z7679 u24 24) u88 88),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7741,(R u65 Z24 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4326,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1754,Z5083,Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3735,Z173,Z173⟩,⟨Z1004,Z4516,Z1004,Z1004⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5222,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2667,Z6998,Z2667,Z2667⟩⟩,⟨⟨Z331,Z3992,Z331,Z331⟩,⟨(R Z1198 u88 88),Z4785,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z5421,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7419 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4142 u27 27) u91 91),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4939,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2277,Z5606,Z2277,Z2277⟩,⟨Z3158,(R (R Z7572 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7779,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4377,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z5109,Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6833,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z189,Z3771,Z189,Z189⟩,⟨Z1035,Z4576,Z1035,Z1035⟩,⟨(R u103 Z2009 103),(R (R Z5248 u27 27) u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2731 u125 125),(R (R Z7112 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z357,Z4035,Z357,Z357⟩,⟨Z1322,Z4816,Z1322,Z1322⟩,⟨(R u106 Z2183 106),(R (R Z5450 u27 27) u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2902 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z551,Z4176,Z551,Z551⟩,⟨(R u29 Z1508 29),Z4966,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z5670 u27 27) u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3304 128),(R (R Z7644 u24 24) u88 88),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,Z7830,(R u1 Z90 1)⟩,⟨Z922,Z4432,Z922,Z922⟩,⟨Z1837,Z5138,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6858,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3854,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1095,Z4733,Z1095,Z1095⟩,⟨(R u103 Z2029 103),Z5308,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2771,Z7254,Z2771,Z2771⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4066,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,Z4854,Z1353,Z1353⟩,⟨Z2220,Z5510,Z2220,Z2220⟩,⟨Z2979,(R (R Z7459 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z580,Z4215,Z580,Z580⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z4992 u27 27) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2383 45),Z5775,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R (R Z7663 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,(R (R Z4490 u27 27) u91 91),Z969,Z969⟩,⟨Z1857,Z5195,Z1857,Z1857⟩,⟨(R u113 Z2615 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3881,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1144 u88 88),Z4755,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2065 103),(R (R Z5353 u27 27) u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u63 Z2802 63),(R (R Z7398 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,⟨(R u60 Z1432 60),Z4915,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2242,Z5572,Z2242,Z2242⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7489 u24 24) u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4266 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u128 Z1645 128),Z5052,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6770,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,Z7702,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,Z7746,(R u65 Z28 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4347,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1789,Z5089,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6811,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3741,Z177,Z177⟩,⟨(R Z1011 u24 24),Z4532,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u38 Z1940 38),Z5229,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2676 u124 124),Z7017,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4000,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1260 29),Z4795,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2170 106),Z5429,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2867,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,⟨(R u93 Z1489 93),Z4946,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z5639,Z2286,Z2286⟩,⟨(R (R Z3182 u61 61) u64 64),Z7608,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7797,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4402,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5116,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3800,Z193,Z193⟩,⟨(R Z1040 u88 88),Z4676,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z2013 103),(R (R Z5256 u27 27) u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2743,Z7153,Z2743,Z2743⟩⟩,⟨⟨(R Z375 u16 16),Z4044,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1335,Z4827,Z1335,Z1335⟩,⟨(R u106 Z2187 106),Z5459,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2928 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u91 91),Z4195,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1528 93),Z4973,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R (R Z5698 u27 27) u91 91),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z7648 u24 24) u88 88),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z927,Z4452,Z927,Z927⟩,⟨Z1843,Z5146,Z1843,Z1843⟩,⟨(R u49 Z2587 49),Z6864,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨(R Z1117 u24 24),Z4737,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u38 Z2043 38),Z5322,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2781 u102 102),(R (R Z7296 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1357,Z4866,Z1357,Z1357⟩,⟨Z2225,(R (R Z5521 u27 27) u91 91),Z2225,Z2225⟩,⟨(R u106 Z2991 106),(R (R Z7464 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z588 u16 16),Z4234,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5000 u27 27) u91 91),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5855,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3339,(R (R Z7668 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z149,Z3672,Z149,Z149⟩,⟨(R Z984 u91 91),(R (R Z4494 u27 27) u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1862,Z5203,Z1862,Z1862⟩,⟨Z2628,(R (R Z6941 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1148,Z4762,Z1148,Z1148⟩,⟨Z2075,(R (R Z5361 u27 27) u91 91),Z2075,Z2075⟩,⟨Z2817,(R (R Z7402 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z488,Z4123,Z488,Z488⟩,⟨Z1453,Z4921,Z1453,Z1453⟩,⟨(R u60 Z2250 60),Z5579,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),(R (R Z7505 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4292,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5060,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2467 128),(R (R Z6782 u16 16) u80 80),(R u128 Z2467 128),(R u128 Z2467 128)⟩,⟨Z3422,Z7713,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3488,Z7757,(R u65 Z32 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4355,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u103 Z1798 103),Z5096,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2518 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z181,Z3760,Z181,Z181⟩,⟨Z1018,Z4546,Z1018,Z1018⟩,⟨(R u38 Z1947 38),(R (R Z5235 u27 27) u91 91),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R Z2680 u124 124),(R (R Z7074 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4004 u27 27) u91 91),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),Z4802,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2174 106),Z5437,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2874 128),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,⟨Z1500,Z4953,Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R (R Z5653 u27 27) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3199 128),(R (R Z7633 u24 24) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3534,Z7808,(R u65 Z66 65)⟩,⟨Z898,Z4414,Z898,Z898⟩,⟨Z1829,Z5123,Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1050 29),Z4687,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2021 103),Z5264,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2749,(R (R Z7191 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4055,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1342,Z4836,Z1342,Z1342⟩,⟨Z2198,Z5469,Z2198,Z2198⟩,⟨(R Z2942 u125 125),(R (R Z7448 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z565,Z4202,Z565,Z565⟩,⟨(R u93 Z1532 93),(R (R Z4979 u27 27) u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z5712,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z7653 u24 24) u88 88),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,(R (R Z4469 u27 27) u91 91),Z933,Z933⟩,⟨Z1847,Z5155,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z6874,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R Z1121 u24 24),Z4741,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2047,Z5329,Z2047,Z2047⟩,⟨(R Z2785 u102 102),(R (R Z7301 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z4904,Z1424,Z1424⟩,⟨Z2232,(R (R Z5528 u27 27) u91 91),Z2232,Z2232⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z594,Z4246,Z594,Z594⟩,⟨Z1606,Z5008,Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z6725,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3359,(R (R Z7673 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z160,Z3701,Z160,Z160⟩,⟨Z989,(R (R Z4500 u27 27) u91 91),Z989,Z989⟩,⟨Z1866,Z5209,Z1866,Z1866⟩,⟨(R u60 Z2645 60),(R (R Z6959 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z308,Z3976,Z308,Z308⟩,⟨(R Z1172 u24 24),Z4769,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2095 45),Z5380,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2829 103),(R (R Z7409 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z495 106),Z4130,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R Z4925 u27 27) u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2260,(R (R Z5592 u27 27) u91 91),Z2260,Z2260⟩,⟨(R u60 Z3067 60),Z7547,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4308,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5067,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 Z2475 128),(R (R Z6786 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3433,Z7721,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7735,(R u65 Z21 65)⟩,⟨Z715,Z4320,Z715,Z715⟩,⟨(R Z1736 u42 42),(R (R Z5076 u27 27) u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2507 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3719,Z165,Z165⟩,⟨Z998,Z4513,Z998,Z998⟩,⟨Z1871,Z5217,Z1871,Z1871⟩,⟨Z2661,(R (R Z6979 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨(R Z1195 u88 88),Z4774,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5418,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,(R (R Z7415 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u106 Z500 106),Z4137,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1473 29),Z4933,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2272 106),Z5602,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7569 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,Z7774,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4374 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R Z5103 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R (R Z6825 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1029,Z4568,Z1029,Z1029⟩,⟨(R u103 Z2006 103),Z5243,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2719 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z347,Z4027,Z347,Z347⟩,⟨Z1316,Z4813,Z1316,Z1316⟩,⟨(R u106 Z2179 106),(R (R Z5444 u27 27) u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2889 u88 88),(R (R Z7435 u16 16) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z543,Z4170,Z543,Z543⟩,⟨(R u29 Z1505 29),Z4961,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z5666 u27 27) u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7640 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,Z7821,(R u65 Z71 65)⟩,⟨Z908,Z4428,Z908,Z908⟩,⟨Z1834,(R (R Z5133 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6854,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z249,Z3831,Z249,Z249⟩,⟨(R u93 Z1082 93),Z4714,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2026 103),Z5298,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2762,(R (R Z7197 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R Z401 u80 80),Z4063,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1348,(R (R Z4845 u27 27) u91 91),Z1348,Z1348⟩,⟨Z2215,Z5501,Z2215,Z2215⟩,⟨(R u60 Z2961 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z574,(R (R Z4208 u27 27) u91 91),Z574,Z574⟩,⟨Z1553,Z4987,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5741,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3320,(R (R Z7660 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u27 27),(R (R Z4475 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1854,Z5188,Z1854,Z1854⟩,⟨(R u113 Z2612 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z290,Z3878,Z290,Z290⟩,⟨Z1140,Z4752,Z1140,Z1140⟩,⟨(R u103 Z2062 103),Z5342,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u63 Z2792 63),(R (R Z7336 u24 24) u88 88),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,⟨(R u60 Z1429 60),(R (R Z4909 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7476 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z606,Z4258,Z606,Z606⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5043,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6759,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3390,(R (R Z7683 u24 24) u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7742,(R u65 Z25 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4328,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1761 u102 102),Z5084,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2511 113),Z6808,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3737,Z174,Z174⟩,⟨Z1005,Z4529,Z1005,Z1005⟩,⟨(R u38 Z1934 38),(R (R Z5223 u27 27) u91 91),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2670,Z7009,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3995,Z332,Z332⟩,⟨(R Z1199 u88 88),(R (R Z4787 u27 27) u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2164 106),Z5425,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7421 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4143 u27 27) u91 91),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1484 93),(R (R Z4940 u27 27) u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2279 106),Z5613,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7589,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,Z7780,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z5110,Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6839,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3773,Z190,Z190⟩,⟨(R Z1036 u88 88),Z4582,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z2010 103),(R (R Z5252 u27 27) u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,(R (R Z7113 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z360,Z4036,Z360,Z360⟩,⟨Z1327,Z4822,Z1327,Z1327⟩,⟨(R u106 Z2184 106),(R (R Z5452 u27 27) u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u49 Z2907 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z556,Z4182,Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z4967 u27 27) u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z5693 u27 27) u91 91),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R u128 Z3305 128),(R (R Z7645 u24 24) u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7833,(R u1 Z91 1)⟩,⟨Z923,Z4445,Z923,Z923⟩,⟨Z1838,Z5142,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6860,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨Z1102,Z4734,Z1102,Z1102⟩,⟨Z2030,Z5313,Z2030,Z2030⟩,⟨Z2773,Z7267,Z2773,Z2773⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4068,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,Z4855,Z1354,Z1354⟩,⟨Z2222,Z5515,Z2222,Z2222⟩,⟨(R u106 Z2982 106),(R (R Z7461 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z581,Z4216,Z581,Z581⟩,⟨(R u29 Z1567 29),(R (R Z4996 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5777,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3333,(R (R Z7664 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z972,(R (R Z4491 u27 27) u91 91),Z972,Z972⟩,⟨Z1858,(R (R Z5196 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3882,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1145 u88 88),(R (R Z4756 u27 27) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2066 103),(R (R Z5357 u27 27) u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u63 Z2805 63),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,⟨(R u60 Z1433 60),Z4916,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2247,Z5573,Z2247,Z2247⟩,⟨(R u60 Z3054 60),Z7494,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4268 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5057,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,Z7707,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,Z7748,(R u65 Z29 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4348,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1791 u39 39),(R (R Z5090 u27 27) u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨(R Z1014 u24 24),Z4534,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u38 Z1943 38),Z5230,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2677,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4001 u27 27) u91 91),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1261 29),Z4799,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2171 106),(R (R Z5431 u27 27) u91 91),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2868 128),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z513,Z4147,Z513,Z513⟩,⟨(R u93 Z1490 93),Z4948,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z5641,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3183 u61 61),Z7612,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7798,(R u65 Z63 65)⟩,⟨Z883,Z4406,Z883,Z883⟩,⟨Z1826,Z5117,Z1826,Z1826⟩,⟨(R u113 Z2550 113),Z6843,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z4679,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z2015 103),Z5258,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u38 Z2746 38),Z7158,(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R Z376 u24 24),Z4050,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1336,Z4828,Z1336,Z1336⟩,⟨(R u106 Z2188 106),Z5460,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2933 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u91 91),Z4196,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1529 93),Z4974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),(R (R Z5700 u27 27) u91 91),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R (R Z7649 u24 24) u88 88),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z930,Z4454,Z930,Z930⟩,⟨Z1844,Z5151,Z1844,Z1844⟩,⟨(R u49 Z2588 49),Z6867,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u38 Z265 38),Z3864,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1118 u24 24),Z4738,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z2044 38),Z5323,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2782,(R (R Z7298 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4074 u27 27) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1358,Z4894,Z1358,Z1358⟩,⟨Z2229,(R (R Z5522 u27 27) u91 91),Z2229,Z2229⟩,⟨(R u106 Z2992 106),(R (R Z7465 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z590 u16 16),Z4238,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1582 93),Z5002,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5864,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3351,(R (R Z7669 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3675,Z152,Z152⟩,⟨Z985,(R (R Z4495 u27 27) u91 91),Z985,Z985⟩,⟨Z1863,Z5204,Z1863,Z1863⟩,⟨(R u60 Z2633 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z302,Z3886,Z302,Z302⟩,⟨Z1164,Z4764,Z1164,Z1164⟩,⟨Z2076,Z5368,Z2076,Z2076⟩,⟨(R u103 Z2819 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u106 Z489 106),Z4124,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1456,Z4922,Z1456,Z1456⟩,⟨Z2251,Z5582,Z2251,Z2251⟩,⟨(R u60 Z3061 60),(R (R Z7506 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4296,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5061 u27 27) u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 Z2469 128),(R (R Z6783 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3424,Z7715,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3489,Z7769,(R u65 Z34 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4356,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1800,Z5097,Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R (R Z6821 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z182,Z3761,Z182,Z182⟩,⟨Z1019,Z4547,Z1019,Z1019⟩,⟨(R u38 Z1948 38),Z5236,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2682 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4006,Z343,Z343⟩,⟨(R u93 Z1299 93),Z4803,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2175 106),Z5438,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2877 128),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z533 u27 27),Z4152,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u29 Z1501 29),(R (R Z4954 u27 27) u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R (R Z5657 u27 27) u91 91),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3209 u125 125),(R (R Z7635 u24 24) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,Z7809,(R u65 Z67 65)⟩,⟨Z900,Z4416,Z900,Z900⟩,⟨Z1830,Z5125,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6849,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z4688,Z1065,Z1065⟩,⟨(R u103 Z2022 103),Z5266,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u38 Z2750 38),(R (R Z7192 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z380,Z4056,Z380,Z380⟩,⟨Z1343,(R (R Z4838 u27 27) u91 91),Z1343,Z1343⟩,⟨Z2199,Z5494,Z2199,Z2199⟩,⟨Z2946,(R (R Z7450 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z567,Z4203,Z567,Z567⟩,⟨(R u93 Z1533 93),Z4980,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5713,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R (R Z7654 u24 24) u88 88),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,(R (R Z4470 u27 27) u91 91),Z934,Z934⟩,⟨Z1850,Z5178,Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z6875,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1127,Z4745,Z1127,Z1127⟩,⟨Z2048,Z5334,Z2048,Z2048⟩,⟨(R Z2786 u102 102),(R (R Z7302 u16 16) u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,Z4905,Z1425,Z1425⟩,⟨Z2235,(R (R Z5530 u27 27) u91 91),Z2235,Z2235⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨(R (R Z1627 u16 16) u24 24),Z5015,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6736 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3382,(R (R Z7674 u24 24) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3703,Z161,Z161⟩,⟨Z991,(R (R Z4505 u27 27) u91 91),Z991,Z991⟩,⟨Z1867,(R (R Z5210 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u60 Z2646 60),(R (R Z6971 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z314,Z3979,Z314,Z314⟩,⟨Z1186,Z4770,Z1186,Z1186⟩,⟨(R u45 Z2096 45),Z5406,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2832 103),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,⟨(R (R Z1464 u91 91) u124 124),Z4926,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 Z2261 60),(R (R Z5593 u27 27) u91 91),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),Z7552,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4314,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5068,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 Z2478 128),(R (R Z6787 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3434,Z7724,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38105 ok38105)
