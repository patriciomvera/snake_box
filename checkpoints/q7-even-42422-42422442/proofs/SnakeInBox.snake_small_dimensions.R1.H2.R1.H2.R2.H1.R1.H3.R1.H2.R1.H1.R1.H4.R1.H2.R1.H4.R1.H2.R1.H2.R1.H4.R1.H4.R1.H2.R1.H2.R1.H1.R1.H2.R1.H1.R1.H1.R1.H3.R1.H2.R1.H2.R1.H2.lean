import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 131951059927118) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 118757658394632) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 140753058881640) (lf 15906726059) (lf 15906726059))) (node (node (lf 17716813828) (lf 95668451541038) (lf 17716813828) (lf 17716813828)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 85222083919892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 738671705970737172) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704425491) (lf 918841538447507508) (lf 5704425491) (lf 5704425491)) (node (lf 12416639157) (lf 138550143057966) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 137999849750566) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 1071946878650023972) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218043535) (lf 14362894422) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356162593) (lf 13690847308) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876163) (lf 140754334187576) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 9003056061838852423768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 8855211861385427648542) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139655) (lf 738675560435449868) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639757) (lf 140754334679156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 103916265447573) (lf 7896125292435443646508) (lf 103916265447573) (lf 103916265447573)) (node (lf 103366625961301253300994070) (lf 891797948437413910) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 140747555078166) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025017898) (lf 8265105214304626065460) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761941) (lf 1130537658029604902) (lf 761941) (lf 761941)) (node (lf 3162371) (lf 8781695104366632828964) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 819742003264143390) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 14362001486) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1107993268728021060) (lf 7047258149) (lf 7047258149)) (lf 3506479))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 34637904994343) (lf 7527136360068471586846) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1107970729880502284) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 135247849717768) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638441930775) (lf 8855446056262632734764) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 108862053597216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928259798) (lf 1098986069003108384) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 8855401025763917086774) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 127553751547952) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 1108016358136594480) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565637) (lf 11543904300) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 131955757547606) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 140750777180230) (lf 15369543845) (lf 15369543845)) (lf 3309881))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 855780147877691534) (lf 1080950779504345118) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 1062934733740933134) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974385) (lf 78068547059726) (lf 1974385) (lf 1974385))) (node (node (lf 9731948684) (lf 864786796906020910) (lf 9731948684) (lf 9731948684)) (node (lf 100617327796375) (lf 8855301942174068244526) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 137999715532836) (lf 1843417) (lf 1843417)) (node (lf 1693418338862825528) (lf 1108015258624950304) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 2214764557) (lf 117653516173347) (lf 2214764557) (lf 2214764557)) (node (lf 16980091061) (lf 1135012667535769664) (lf 16980091061) (lf 16980091061)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211543) (lf 1153052358839484472) (lf 3211543) (lf 3211543))) (node (node (lf 8486322024707295297670) (lf 918834389206007862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14497136836) (lf 85222217662472) (lf 14497136836) (lf 14497136836)) (node (lf 16040911047) (lf 1130531064315183192) (lf 16040911047) (lf 16040911047)) (lf 3293509)))) (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 14228258900) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 129752774836232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 117657408553027) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 7084369473998944649260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 1071941933398343700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753663541480) (lf 9076861015148939018260) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12147925139) (lf 1135006073083625524) (lf 12147925139) (lf 12147925139)) (node (lf 1515703) (lf 7527136372163099492404) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 828752496758816804) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806208975238779568176) (lf 117661435084876) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 138001863278660) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1153052360986968152) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 783713201815928862) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523106831) (lf 882790748511567884) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 747680004065902600) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552868493) (lf 89620801503262) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460757) (lf 112161729380396) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 1062934734277804054) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1107975676205760544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044239291965446) (lf 13087719478) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 140754334040102) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 140748628820006) (lf 3227907) (lf 3227907))) (node (node (lf 55528894341157) (lf 954849992085504030) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 16912449614) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 108862053679174) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 8855301933377975222302) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839167571) (lf 698140415144149006) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995278) (lf 1098955282677235724) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 96216999387275) (lf 918841537910636588) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 138550008840236) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288983) (lf 16844980256) (lf 6510288983) (lf 6510288983)) (node (lf 135805122822326) (lf 1107994367903711264) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14563860629) (lf 954875284275494988) (lf 14563860629) (lf 14563860629)) (node (lf 532541) (lf 131953610063926) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 130852286480432) (lf 14967038111) (lf 14967038111)) (node (lf 3522827) (lf 972878680488017976) (lf 3522827) (lf 3522827))) (node (node (lf 10846928735012479320070) (lf 95667175931950) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 129752774836304) (lf 7047274567) (lf 7047274567)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 8855392005370522796062) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632852) (lf 1098963530759962638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913489) (lf 738668409583337486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187980) (lf 107214061289518) (lf 1187980) (lf 1187980)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 1130512369127571492) (lf 1007709) (lf 1007709)) (node (lf 1007731) (lf 140753998102560) (lf 1007731) (lf 1007731))) (node (node (lf 1279055281669701644) (lf 131954482479182) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 4362592303) (lf 9298113881832055013440) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 1130522266074546232) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440925) (lf 9076861041537218084932) (lf 3440925) (lf 3440925))) (node (node (lf 15637880997) (lf 918839886764146752) (lf 15637880997) (lf 15637880997)) (node (lf 15571026116) (lf 91269867290632) (lf 15571026116) (lf 15571026116)) (node (lf 15503777959) (lf 1108004265991782488) (lf 15503777959) (lf 15503777959)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 15033565280) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 138005084798984) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1099009161364930670) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 138549405024380) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 8855256905078282829868) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 738675561106538518) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 1107967979624333334) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 13087703092) (lf 14295670933) (lf 14295670933)) (node (lf 1581241) (lf 8265006135112823734324) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 137999850012710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 972867685371740196) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53330676293663) (lf 16107462768) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208974138999439392) (lf 9298239989218691383372) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1925283) (lf 1130531062973005892) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 9076897090125446414440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 7527082316872943042590) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 972862741059141644) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 17180131336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 1080953531370700830) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 1135001672419491884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 90170355646496) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980628) (lf 1107976775717404704) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671546503) (lf 963875879145439267) (lf 10671546503) (lf 10671546503)) (node (lf 1564827) (lf 8855301946572114755638) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 107762541953072) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 1071957873766367280) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927598900822020) (lf 783720902826508332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 1062958374113345606) (lf 16443580645) (lf 16443580645)) (lf 3424565))) (node (node (node (lf 882795696851353733) (lf 3342703) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 91276186993368266130636814) (lf 7822338308443889827870) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14295916691) (lf 85221681004558) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 7969732107153134878732) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 1080958479508570156) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 819750794927980590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 138004682096672) (lf 14564384981) (lf 14564384981)) (node (lf 7986913337) (lf 134148203872288) (lf 7986913337) (lf 7986913337))) (node (node (lf 14496743572) (lf 1080976071694614604) (lf 14496743572) (lf 14496743572)) (node (lf 8389107765) (lf 7896125303430559924288) (lf 8389107765) (lf 8389107765)) (node (lf 53332287299617) (lf 138005084799024) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162383) (lf 1107986671322398776) (lf 3162383) (lf 3162383))) (node (node (lf 11745419399) (lf 819754097892048948) (lf 11745419399) (lf 11745419399)) (node (lf 15503909063) (lf 10402881616) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 138004682096720) (lf 7986798663) (lf 7986798663)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446957) (lf 8855401012569777553438) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 738675560972320788) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 9002839848374808018958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570224147) (lf 1080959579020197934) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 11677581358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 972867689868099620) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 1153012775078117412) (lf 2056427) (lf 2056427))) (node (node (lf 1279072875734794252) (lf 1008922877850550356) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228243487) (lf 117660629778496) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1130533261190987832) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 1062968266563715152) (lf 3359007) (lf 3359007))) (node (node (lf 127555698213028) (lf 1080969473349779520) (lf 127555698213028) (lf 127555698213028)) (node (lf 15772262603) (lf 101165472088072) (lf 15772262603) (lf 15772262603)) (node (lf 16175145191) (lf 1062977065811017832) (lf 16175145191) (lf 16175145191)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 7084324430306089467934) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1062962225558880396) (lf 17181925384) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792233005) (lf 140753461534830) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489029) (lf 774708756708950046) (lf 5167489029) (lf 5167489029)) (node (lf 93089501971846011145191444) (lf 9298023798844391161900) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 137998776008726) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880243) (lf 7305658333195195957270) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327059) (lf 963870381587324982) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 12080234548) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1130531060959739942) (lf 8389402717) (lf 8389402717)) (node (lf 141304157438144) (lf 1098968476817162276) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 1135023662652096590) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 1153055660998295662) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 9297969747952281223198) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644899552838074382) (lf 1071941932861472780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 101158828245000) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794827) (lf 13087522846) (lf 43432789794827) (lf 43432789794827)) (node (lf 1499191) (lf 116559775957036) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8254783520) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 135247849455648) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14429642887) (lf 1080969474624847936) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 12214452278) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 10402529328) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1062968266563715120) (lf 3178761) (lf 3178761))) (node (node (lf 12148056197) (lf 918828891647868972) (lf 12148056197) (lf 12148056197)) (node (lf 14295867589) (lf 138552693194836) (lf 14295867589) (lf 14295867589)) (node (lf 15906676933) (lf 1130537660177088582) (lf 15906676933) (lf 15906676933)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 9298077834343338311710) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 85221681266702) (lf 51133264076869) (lf 51133264076869)) (node (lf 1080995317913796782) (lf 8707836057283482812428) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783705509597364358) (lf 11544059948) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802505339063) (lf 100067235512366) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777879) (lf 17181138976) (lf 1777879) (lf 1777879)) (node (lf 7852597337) (lf 140751984590880) (lf 7852597337) (lf 7852597337))) (node (node (lf 14497022100) (lf 13690830915) (lf 14497022100) (lf 14497022100)) (node (lf 12953559221) (lf 112163071557696) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738332016672) (lf 17181138992) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178773) (lf 9003056044246666379320) (lf 3178773) (lf 3178773))) (node (node (lf 15503515783) (lf 1080962876280012852) (lf 15503515783) (lf 15503515783)) (node (lf 15637995717) (lf 85221546491912) (lf 15637995717) (lf 15637995717)) (node (lf 16577798375) (lf 135248185573456) (lf 16577798375) (lf 16577798375)) (lf 3547567))) (node (node (node (lf 145136138895364) (lf 3539325) (lf 145136138895364) (lf 145136138895364)) (node (lf 1369155863667154988) (lf 131951999451166) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 134705007206597) (lf 828747553519894548) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488242360368) (lf 9076861011850404134926) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161191059) (lf 11677491246) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9298122879135705120814) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1098968479434702884) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 90165322580004) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613844549654) (lf 14228676692) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819292335) (lf 138551351017536) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1108015258624950352) (lf 3490079) (lf 3490079))) (node (node (lf 3154485291) (lf 1080976070419546188) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 108862053597192) (lf 1679437) (lf 1679437)) (node (lf 1974505) (lf 1099005862830047336) (lf 1974505) (lf 1974505)) (lf 3408207))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 138548129792078) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 138003205521416) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 1071986464089030764) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 105564056191040) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 1044920335634071572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011731837160) (lf 738671708118220820) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704425477) (lf 954862087988478004) (lf 5704425477) (lf 5704425477)) (node (lf 12416639157) (lf 7896026217641687826484) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415)) (node (lf 139104664527037) (lf 1098968476816900132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 855771350710796430) (lf 1080987066810892384) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738221944865) (lf 8855392030659290234956) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876131) (lf 891820488761327684) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 9076843038133824847960) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 9297933719155262193694) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806795) (lf 747682759690207244) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104127639725) (lf 140753998405750) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 864780749256523806) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 85222218137622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 9076861016248450646038) (lf 7852433461) (lf 7852433461))) (node (node (lf 10256632915856606773254) (lf 12214255651) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 9298122882434240004148) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1107976778201088038) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 9076861023945032040484) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 864777999537930270) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 15033172046) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (lf 3522863))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 26941189316623) (lf 864777995108745246) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513271052884099148) (lf 1130538755796418572) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1957999) (lf 1108015258624950280) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 864785697394393132) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 108859906113568) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 1107993268392067104) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118209782210711) (lf 12885450816) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 9298122883533751631926) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 138004279394352) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 140753461166128) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 819750799357165614) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 138552827412566) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 118757658394704) (lf 1892455) (lf 1892455)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3424633) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176664260774) (lf 1134993975838097438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 1071934784021987342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948684) (lf 918829986595848227) (lf 9731948684) (lf 9731948684)) (node (lf 135801968418983) (lf 9298023799943902789678) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 828752501791981604) (lf 778333) (lf 778333)) (node (lf 1693418338862694456) (lf 1108016358136594464) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6241394709) (lf 117653516173379) (lf 6241394709) (lf 6241394709)) (node (lf 16980091053) (lf 12885540928) (lf 16980091053) (lf 16980091053)) (node (lf 123709958095064) (lf 101165472284728) (lf 123709958095064) (lf 123709958095064)) (node (lf 3277079) (lf 9076897063737167347768) (lf 3277079) (lf 3277079))) (node (node (lf 12416508069) (lf 100065222443062) (lf 12416508069) (lf 12416508069)) (node (lf 15570878660) (lf 137998775795720) (lf 15570878660) (lf 15570878660)) (node (lf 16040911015) (lf 1062968269717995608) (lf 16040911015) (lf 16040911015)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 26941055131661) (lf 1080981567977685078) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 130852286480392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1108015261108060268) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 123156242235488) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1130534358286712852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140753663525096) (lf 1153056754470141972) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14295408787) (lf 12080021539) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 864790089736650804) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238779568160) (lf 8855446073854818779212) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 972885282054144068) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 9076897081329353392216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8264925058224903012382) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271347279) (lf 891797947766325260) (lf 61029271347279) (lf 61029271347279)) (node (lf 139104396091597) (lf 891795194289242120) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 774698310208405636) (lf 107212987547678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322458773) (lf 954857684640317484) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1071941933532561430) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 140748494503968) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546515) (lf 105558351282211) (lf 10671546515) (lf 10671546515)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 101165472088112) (lf 15101305037) (lf 15101305037)) (node (lf 3260675) (lf 9076861025044543668262) (lf 3260675) (lf 3260675))) (node (node (lf 10773132750418740527108) (lf 1008893187614048286) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 8855401042256591503444) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 138001997496390) (lf 7852564517) (lf 7852564517)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 9298023791147809767454) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933395) (lf 85221680873486) (lf 5704933395) (lf 5704933395)) (node (lf 110620845065368920025317422) (lf 1107962482066194444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87420906365063) (lf 94568939372588) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638307581975) (lf 98967723868206) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 118755510911008) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 140750776483872) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14564139159) (lf 963882483530252364) (lf 14564139159) (lf 14564139159)) (node (lf 8389140541) (lf 138550679928886) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 130850138996784) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 1044936275599687736) (lf 3178765) (lf 3178765))) (node (node (lf 10847144907794593103878) (lf 1080959577745129518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664488512300269574) (lf 138554572243056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 138004547862608) (lf 7047274535) (lf 7047274535)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 9298113863140357341214) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 1107970730014720014) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913457) (lf 1153012773601722382) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 963865988708352046) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 954858784151945262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 90170356006948) (lf 778323) (lf 778323)) (node (lf 1007723) (lf 747687701318516772) (lf 1007723) (lf 1007723))) (node (node (lf 1279072873855746060) (lf 639043) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 4362592287) (lf 116561118134336) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 1044936279022436408) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473693) (lf 9076861042636729712710) (lf 3473693) (lf 3473693))) (node (node (lf 12349391012) (lf 105562780581952) (lf 12349391012) (lf 12349391012)) (node (lf 1663051) (lf 137999849668616) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1108004263844298840) (lf 1908841) (lf 1908841)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 1135039057157390448) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 135250333057032) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1130537662861443182) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020005387) (lf 1335440) (lf 3020005387) (lf 3020005387)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 747682760361295894) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 140747554947094) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283269) (lf 864791188308672547) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 9298023803242437673012) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 972868789379727398) (lf 1810525) (lf 1810525)) (node (lf 141303419248833) (lf 1044925280483409956) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6510092321) (lf 16107044931) (lf 6510092321) (lf 6510092321)) (node (lf 106115624304824) (lf 131955086458956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1062957274601717828) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 9076870070726705397868) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 810734799580200990) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 1044920335097200652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 90163174998024) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891648401540) (lf 1134996726899245086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002839869819446395028) (lf 11543363628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 91269867290656) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 140748628738080) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282224791) (lf 963875884313002048) (lf 12282224791) (lf 12282224791)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 138001863180336) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 972886377069330480) (lf 3482023) (lf 3482023))) (node (node (lf 12148121765) (lf 810742500590780460) (lf 12148121765) (lf 12148121765)) (node (lf 11953868503918561476612) (lf 9298167936022699835476) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 1071965573368102982) (lf 15638241477) (lf 15638241477)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 91277957880799342247591950) (lf 7896125284738862252062) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134419) (lf 828747553117241358) (lf 14430134419) (lf 14430134419)) (node (lf 132507192058031) (lf 828739301008605196) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 1135001672419213347) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107957911) (lf 7896026214343152943150) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 135250333057056) (lf 14564384981) (lf 14564384981)) (node (lf 7986815065) (lf 135247849717792) (lf 7986815065) (lf 7986815065))) (node (node (lf 118759605059732) (lf 1080976073842098252) (lf 118759605059732) (lf 118759605059732)) (node (lf 499757) (lf 8265060184905422045248) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 135250333057072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244303) (lf 8560262128882793775160) (lf 3244303) (lf 3244303))) (node (node (lf 15503581351) (lf 864790094165835828) (lf 15503581351) (lf 15503581351)) (node (lf 14430036103) (lf 127553751703656) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 134150821412944) (lf 7986798631) (lf 7986798631)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 9298122870339612098590) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134704738771141) (lf 747682760227078164) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722499121) (lf 9076626824669780443150) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10109185075051545919507) (lf 1080971124630487086) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9076653869361651826838) (lf 7896161322331974303790) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 1044925283906158628) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072701) (lf 828752495148138532) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1135023665269669972) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 123158187999296) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1071957876786708536) (lf 827427) (lf 827427)) (node (lf 3408159) (lf 1071975465952673872) (lf 3408159) (lf 3408159))) (node (node (lf 15570763942) (lf 1135012668878323776) (lf 15570763942) (lf 15570763942)) (node (lf 13758980235) (lf 138001057775624) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 1130533264412213352) (lf 1908967) (lf 1908967)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 774706002561171486) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 698136016963354636) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 140753461272686) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5167751181) (lf 878296495940796446) (lf 5167751181) (lf 5167751181)) (node (lf 93091568025198314593337380) (lf 105564659515436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 1130504671606538262) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 891795194289455126) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371475) (lf 1008906378532012067) (lf 47830836371475) (lf 47830836371475)) (node (lf 516139) (lf 7896161325630509187124) (lf 516139) (lf 516139)) (node (lf 794717) (lf 1062940781927301158) (lf 794717) (lf 794717)) (node (lf 1157563658807279808) (lf 1107975676206120996) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 352291) (lf 774706006990356510) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 14227767374) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1098986071620747332) (lf 7315726437) (lf 7315726437)) (node (lf 3522861) (lf 1153056760509939822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1130534357749841932) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 135247849455624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43433863536651) (lf 783720896249823267) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339772796967) (lf 8855401020266358947884) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 107762541953056) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 17180262432) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1080971125838446656) (lf 14429905047) (lf 14429905047)) (node (lf 1400987) (lf 7896161326730020814902) (lf 1400987) (lf 1400987)) (node (lf 6510338127) (lf 16844980272) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 1108004263508508720) (lf 3211529) (lf 3211529))) (node (node (lf 15369281669) (lf 94567664304172) (lf 15369281669) (lf 15369281669)) (node (lf 15369609413) (lf 9298167937122211463254) (lf 15369609413) (lf 15369609413)) (node (lf 15906676901) (lf 1107994370387132486) (lf 15906676901) (lf 15906676901)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (node (lf 131404458746023) (lf 112160789856286) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 972862741193359374) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268718) (lf 9003074034455920082956) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 783713206245908618) (lf 11543273516) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101717107859607) (lf 7527136368864564609070) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 17181925408) (lf 15101272277) (lf 15101272277)) (node (lf 7852597305) (lf 1108013059601661984) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 13691805772) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 954868679756595264) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 882806692436803640) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195157) (lf 9076843020541638803512) (lf 3195157) (lf 3195157))) (node (node (lf 100617059360903) (lf 1135006071808557108) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143175) (lf 85221680726024) (lf 15638143175) (lf 15638143175)) (node (lf 15638257863) (lf 138005219033168) (lf 15638257863) (lf 15638257863)) (lf 3178821))) (node (node (node (lf 145136138895364) (lf 3383707) (lf 145136138895364) (lf 145136138895364)) (node (lf 1466419) (lf 138549069316126) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107241) (lf 9076897040647423164430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 13087653934) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 117659421818926) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 972867685371478052) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613844549646) (lf 1135024766928781398) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 963882476215320652) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1107986673805738040) (lf 1892581) (lf 1892581)) (node (lf 3244321) (lf 1108016358136594512) (lf 3244321) (lf 3244321))) (node (node (lf 3154468875) (lf 1135019265948090444) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 138001997414408) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1130537662458789992) (lf 1925227) (lf 1925227)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 1179726) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 127553751547912) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 1130534364192292972) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 112159850332195) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 1130531059751780372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 828743699055116308) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704687637) (lf 963869282075697204) (lf 5704687637) (lf 5704687637)) (node (lf 12953526455) (lf 8264961099116549947444) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1107975676205858852) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 999886538786652302) (lf 1135030262339436640) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953509409) (lf 116561923440716) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 1130512371275055172) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 9076861052532334362712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232238784583) (lf 85221546786828) (lf 52232238784583) (lf 52232238784583)) (node (lf 130307900154029) (lf 140753998143606) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 918823944785068062) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1044920335768289302) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 90165322481696) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10256777031044682629126) (lf 12215148598) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 117659824472116) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1130538757541249062) (lf 761933) (lf 761933)) (node (lf 3195139) (lf 9076870031144286797860) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 918821195066474526) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 1135039055815114830) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 140750642962500) (lf 7315693637) (lf 7315693637)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 7822284265248361283614) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271053890756684) (lf 140747891376140) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856700463) (lf 1108016358136594440) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9961593105863866925062) (lf 878307491996762156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 123156845821996) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 10402529312) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928128694) (lf 140750642249760) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7896026205551422750854) (lf 13087801408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575925) (lf 117659958689846) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 129752774836272) (lf 15101321431) (lf 15101321431)) (node (lf 3440907) (lf 1108019656671526960) (lf 3440907) (lf 3440907))) (node (node (lf 1368103) (lf 864786795630952494) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 9298240000213807661152) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 127553751547984) (lf 7449944167) (lf 7449944167)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 1071952929991475342) (lf 10603839518) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 1071934784895041550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946257) (lf 1107963581577822222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948684) (lf 918829992434565166) (lf 9731948684) (lf 9731948684)) (node (lf 105015642742935) (lf 105564793733166) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 882795697320525860) (lf 761939) (lf 761939)) (node (lf 1693418338057388088) (lf 140753461166112) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 4093911053) (lf 117660831105102) (lf 4093911053) (lf 4093911053)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 138001057972280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 1153055657374416952) (lf 3375389) (lf 3375389))) (node (node (lf 15637733541) (lf 1135007171320184886) (lf 15637733541) (lf 15637733541)) (node (lf 127557845958852) (lf 10402136072) (lf 127557845958852) (lf 127557845958852)) (node (lf 16577781959) (lf 1071975468972752984) (lf 16577781959) (lf 16577781959)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 14362476630) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 138004682096648) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 1108015258960576620) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624270987) (lf 131951059927075) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 819749695416352812) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 140747891441684) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 82466593570838) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 12080930868) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 141304224686305) (lf 882795692287361060) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 4362346527) (lf 15033983072) (lf 4362346527) (lf 4362346527)) (node (lf 11806208975238779502624) (lf 9298167931624653324364) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990891) (lf 1130522266879852612) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 1153056759033544792) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 9297942726354516951070) (lf 130304812884109) (lf 130304812884109)) (node (lf 61028331806735) (lf 85221547048972) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 134148203479048) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918813498284261508) (lf 954852741804097566) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 963864884029276204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1130534358420930582) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 91262686642208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 105564055650368) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 101163324604464) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1153055656166457382) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599370608674) (lf 1134993977180651550) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 9298122900026426048596) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 34637770711055) (lf 105563719991326) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430150867) (lf 738675560569667598) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666798638) (lf 6789140486433576091660) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 96216999387271) (lf 107213927071788) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 7084369475098456277038) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977364) (lf 129752774836256) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7986913385) (lf 118753162035232) (lf 7986913385) (lf 7986913385))) (node (node (lf 14564139157) (lf 1008918477656555596) (lf 14564139157) (lf 14564139157)) (node (lf 4094074925) (lf 918839882334961728) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 138004682096688) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 1062950674377605176) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 1135002773273673774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106338197510) (lf 90170356359204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 130852286480464) (lf 7449927751) (lf 7449927751)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688749) (lf 116558836432926) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 140747891392526) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856716849) (lf 140747018207246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 963865983540903982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 90168208523300) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 747687703466000420) (lf 2072827) (lf 2072827))) (node (node (lf 1279072875734892564) (lf 963886874261880899) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 9076870049835984470086) (lf 3490077) (lf 3490077))) (node (node (lf 127555698213028) (lf 954868683783176256) (lf 127555698213028) (lf 127555698213028)) (node (lf 5302231115) (lf 10402267144) (lf 5302231115) (lf 5302231115)) (node (lf 1621357445551800420) (lf 1130538760896692312) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 16107307120) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 138005219033096) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722466349) (lf 1108016360619688046) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167489035) (lf 1179715) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864357) (lf 864785691690139692) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 1130494776001740822) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662515) (lf 738672805482364950) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087049461892) (lf 864791194952532022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 1130522264866586662) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569248) (lf 1062939679261327396) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1297089473536073758) (lf 16912769148) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1153027620231151800) (lf 138552156323916) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130533261996294212) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 9076897092324469669996) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 7822230222052832739358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100948774286038799349235726) (lf 1130531059214909452) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 90165322481672) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7896161321232462676012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 137999849668640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 130849266073632) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429708439) (lf 963875879145463872) (lf 14429708439) (lf 14429708439)) (node (lf 1466539) (lf 7896125297933001785398) (lf 1466539) (lf 1466539)) (node (lf 1135030266232471756) (lf 108862053597232) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3514795) (lf 1107994367903711280) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 819749699845537836) (lf 11611185285) (lf 11611185285)) (node (lf 11953940561512599404548) (lf 123159530176596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (lf 3522869))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 8265060166213724373022) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 882790748645785614) (lf 1744981) (lf 1744981)) (node (lf 131957436268774) (lf 972854491231944716) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 6420178585566483398790) (lf 1135001675037114412) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669491) (lf 8264961095818015064110) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 135248185573408) (lf 15101272279) (lf 15101272279)) (node (lf 7986815033) (lf 17180524576) (lf 7986815033) (lf 7986815033))) (node (node (lf 118759605059732) (lf 1135019267223158860) (lf 118759605059732) (lf 118759605059732)) (node (lf 8389107757) (lf 8855355995265201438784) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517664) (lf 135248185573424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490067) (lf 9002983986652628320312) (lf 3490067) (lf 3490067))) (node (node (lf 12282290311) (lf 98965710815284) (lf 12282290311) (lf 12282290311)) (node (lf 1035945575395639430) (lf 129752774959212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 138005084799056) (lf 6912794663) (lf 6912794663)) (lf 3506497))) (node (node (node (lf 891803995751956615) (lf 3473789) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1369155862660497452) (lf 117658348077086) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311307415701) (lf 1130494775867523092) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 9002983963562884136974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 1135002774548742190) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1062939682415673380) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 882795691481890852) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 18144022421519) (lf 14228414548) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953575599) (lf 9298239982621621616704) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 1130534360702631992) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 1108004263508508752) (lf 3440927) (lf 3440927))) (node (node (lf 15570763940) (lf 12886081600) (lf 15570763940) (lf 15570763940)) (node (lf 15772246155) (lf 107762541953032) (lf 15772246155) (lf 15772246155)) (node (lf 16175145189) (lf 1071984265065775208) (lf 16175145189) (lf 16175145189)) (lf 3539277)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 7822194193255813709854) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1108019659154571380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 783715955963707422) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 918828887218683948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 882790749182656534) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 972859988790083606) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47832446984211) (lf 1008906383028650038) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007679) (lf 8265096207105371308084) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 1071947981182058534) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 140748494864420) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 417827) (lf 783713206245113886) (lf 417827) (lf 417827)) (node (lf 140750441906360) (lf 1008923970718318670) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 1130537660042870852) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 1153056760912593012) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 26941189349415) (lf 8264961087021922041886) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 1098963530625744908) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 17180262408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 25840603750407) (lf 783720904101576748) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796951) (lf 9298122878036193493036) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 107760394469408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 1107986671322202144) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1135012670153392192) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 116560447045686) (lf 2056363) (lf 2056363)) (node (lf 6510338079) (lf 118757658394672) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1108015258624950320) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 1080958478233501740) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 123159664394326) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 1107994368239648838) (lf 16443547845) (lf 16443547845)) (lf 3506487))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 954849988058923038) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 1044920335231418382) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436235950) (lf 9076861010750892507148) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 783713206245908614) (lf 819750800632234030) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 747687708499165220) (lf 15101272277) (lf 15101272277)) (node (lf 7852466233) (lf 140753058463776) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 116553870327843) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 963875879145553984) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490649) (lf 1130511270958104632) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 9076861034940148318264) (lf 3277077) (lf 3277077))) (node (node (lf 127005875364007) (lf 12080775220) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143173) (lf 85222083428360) (lf 15638143173) (lf 15638143173)) (node (lf 15638257831) (lf 17181139024) (lf 15638257831) (lf 15638257831)) (lf 3195205))) (node (node (node (lf 145136138895364) (lf 89620802043934) (lf 145136138895364) (lf 145136138895364)) (node (lf 3691421747) (lf 6715398563727063498796) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206549) (lf 1130511268542185492) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363565) (lf 1153056754067488782) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 123156980039726) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 140748495478820) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 1044925280483147812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777367054) (lf 14362632278) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819226783) (lf 1080976068271784012) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 1107986671658254392) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1108019656671526992) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 13691387980) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 10402529288) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1108013062084804712) (lf 7449976939) (lf 7449976939)) (lf 3490127))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1135023663994601556) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 138004279394312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 1099008061853302892) (lf 15772246187) (lf 15772246187))) (node (node (lf 9814001136676590682123) (lf 112163273441356) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 16308920467) (lf 98967589650476) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 1062934734143586324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140753663541484) (lf 1107966880113098772) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981059645083369476) (lf 1008905283517022260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 100067638165556) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 140748494602276) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999903581552459926) (lf 15033172003) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 96716463925156082222497824) (lf 9298122895628379537484) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 107762542051396) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 9076870059731589120088) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 7084333437505344225310) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806791) (lf 828747552983023628) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057823949) (lf 140754334695542) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787525) (lf 918841536971112478) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025301) (lf 9298077842039919706156) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881991) (lf 1130531059885998102) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 1098968476816801824) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777044238822162438) (lf 12214362166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 1024093) (lf 140748629696550) (lf 1024093) (lf 1024093)) (node (lf 3219847) (lf 1107976775717486630) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 86871082909726) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 16107044942) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 140750642700356) (lf 7315693605) (lf 7315693605)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060943) (lf 7896071241543333707806) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728595) (lf 698139315632504846) (lf 1728595) (lf 1728595)) (node (lf 61030076637231) (lf 140753998102536) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 87420906365067) (lf 918828892922937388) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 131952938975276) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 8255045664) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 108857020432416) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416376981) (lf 112155421147171) (lf 12416376981) (lf 12416376981)) (node (lf 4362575917) (lf 123157516910646) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 138004547862576) (lf 15101321375) (lf 15101321375)) (node (lf 3490059) (lf 140753998102576) (lf 3490059) (lf 3490059))) (node (node (lf 56628540203047) (lf 918829991159496750) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 138004279394384) (lf 7986815079) (lf 7986815079)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7896161313535881281566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762089264516544363790356) (lf 1130534357884059662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 738668407435853838) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187982) (lf 918841538044854318) (lf 1187982) (lf 1187982)) (node (lf 135802505322663) (lf 8855355985369596788782) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 891802896575283236) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1108019656671526944) (lf 1024123) (lf 1024123))) (node (node (lf 6241394701) (lf 123156241842254) (lf 6241394701) (lf 6241394701)) (node (lf 4362592311) (lf 8855392024062220468288) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 972878684984377400) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 1153056756886061112) (lf 3391773) (lf 3391773))) (node (node (lf 15637880999) (lf 12214992950) (lf 15637880999) (lf 15637880999)) (node (lf 15571026118) (lf 90170355646472) (lf 15571026118) (lf 15571026118)) (node (lf 16577781927) (lf 1130537661385048152) (lf 16577781927) (lf 16577781927)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3539285) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1080987065535823968) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 134150821412872) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662989) (lf 1130538762238869612) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7453250302387237781643) (lf 131952335257712) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 7896026213243641315372) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 140747421474836) (lf 48934106587207) (lf 48934106587207)) (node (lf 111830139851395719213236274) (lf 891795194289324054) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295408773) (lf 12080144436) (lf 14295408773) (lf 14295408773)) (node (lf 1515701) (lf 7896071253637961613364) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 91269867634726) (lf 1663131) (lf 1663131)) (node (lf 141304224686273) (lf 891802891542118436) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6509830175) (lf 1135039058432458864) (lf 6509830175) (lf 6509830175)) (node (lf 11806208975238511067168) (lf 123158993305676) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925315) (lf 1044942876092203076) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 137998105182220) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057627309) (lf 135247849324552) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401546) (lf 1008895937332641822) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857885867424759972) (lf 1080958476085739564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 1107970730551590934) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 1071947978161569824) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642899) (lf 954868685058244672) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 8265006136212335362102) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 138001057775664) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1062950674377408560) (lf 3416479) (lf 3416479))) (node (node (lf 10773348923200854310916) (lf 10604380190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130531063107223622) (lf 15906709733) (lf 15906709733)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 918821190637289502) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 747682759824424974) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143398363182) (lf 738667310071709708) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 96217938927759) (lf 954857689941966892) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 7527091332868290822190) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 130852286480416) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913369) (lf 127550328799264) (lf 7986913369) (lf 7986913369))) (node (node (lf 12349259924) (lf 1008918479804039244) (lf 12349259924) (lf 12349259924)) (node (lf 499765) (lf 7822338327135587500096) (lf 499765) (lf 499765)) (node (lf 53332555735073) (lf 134150821412912) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 1071957873766563896) (lf 3244301) (lf 3244301))) (node (node (lf 12282355879) (lf 11678122030) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504384708614) (lf 10402881584) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 130850138996816) (lf 7449927719) (lf 7449927719)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 8265105202209998159902) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319301) (lf 85222083526676) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695761) (lf 7969822180245194080270) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 1080959575597105187) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 1080959575597367342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007699) (lf 137999715794980) (lf 1007699) (lf 1007699)) (node (lf 2056435) (lf 8781397866791225835556) (lf 2056435) (lf 2056435))) (node (node (lf 1279072875734892556) (lf 963886881576763476) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1062950677531951160) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 1044953867785797712) (lf 3522845) (lf 3522845))) (node (node (lf 15570616484) (lf 1008911879311720512) (lf 15570616484) (lf 15570616484)) (node (lf 5302214667) (lf 16844718088) (lf 5302214667) (lf 5302214667)) (node (lf 16175145191) (lf 140751985139800) (lf 16175145191) (lf 16175145191)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 16912613500) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 17181138952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 59930162339885) (lf 1130538762373087342) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3020005381) (lf 1597584) (lf 3020005381) (lf 3020005381)) (node (lf 64324987297813) (lf 7822284272944942678060) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 85222217875478) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880275) (lf 738672807629848598) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 918834390481076278) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 112162266251316) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 1044926383417786406) (lf 6510321741) (lf 6510321741)) (node (lf 141304157569216) (lf 1071946878650286116) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 963886874261880910) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 1071964473856475204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 1153056760375722092) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 7896017198347805163550) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 1062934733606715404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 891803990382395400) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603750411) (lf 10603749406) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 9298113870836938735660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 10402267168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 134148203610144) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 1466523) (lf 112162400469046) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 138001997414448) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 135247849717808) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 864785696119324716) (lf 15369347237) (lf 15369347237)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1098987171132375110) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122137102) (lf 8855355976573503766558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 46734814781461) (lf 891797947900542990) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317913796782) (lf 8707691942095406694412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 711647915559436422) (lf 11543085091) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 8855256906177794457646) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 138005219033120) (lf 15101272279) (lf 15101272279)) (node (lf 7986683961) (lf 1108004263508508704) (lf 7986683961) (lf 7986683961))) (node (node (lf 14497022102) (lf 13691543628) (lf 14497022102) (lf 14497022102)) (node (lf 1024061) (lf 9298077853035035983936) (lf 1024061) (lf 1024061)) (node (lf 12986944728738600452128) (lf 138005219033136) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522835) (lf 9076770962947600744504) (lf 3522835) (lf 3522835))) (node (node (lf 15503646887) (lf 954862086713409588) (lf 15503646887) (lf 15503646887)) (node (lf 14564253893) (lf 130852286586990) (lf 14564253893) (lf 14564253893)) (node (lf 16040927463) (lf 135250333057104) (lf 16040927463) (lf 16040927463)) (lf 3522881))) (node (node (node (lf 145136138895364) (lf 3506557) (lf 145136138895364) (lf 145136138895364)) (node (lf 1369155863667154990) (lf 123155906297886) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134704738771093) (lf 85222083657748) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510795824) (lf 9076770939857856561166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 8265105211006091182126) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 1071946881670430756) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 891802890870849572) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960966121102950414) (lf 14227767363) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12953575583) (lf 131954281152576) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1098979474550980664) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 1108013059601662032) (lf 3473695) (lf 3473695))) (node (node (lf 1400875) (lf 112159850348620) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 138001863180296) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908965) (lf 1130534363923857512) (lf 1908965) (lf 1908965)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 7895981169550786134046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062970472097415308) (lf 698140415009931276) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057873069) (lf 1130538762775740532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025331) (lf 7822338316140471222316) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 1130511268676403222) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 1107967979624464406) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650327047) (lf 1080963977066709046) (lf 30238650327047) (lf 30238650327047)) (node (lf 1007667) (lf 116560312827956) (lf 1007667) (lf 1007667)) (node (lf 8389369941) (lf 1098969578946330662) (lf 8389369941) (lf 8389369941)) (node (lf 1157563658807279808) (lf 8707836070477622345764) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1351843) (lf 810734804009386014) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1135024762163740750) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1107993270875504708) (lf 7047258181) (lf 7047258181)) (lf 3457327))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060971) (lf 100066161770526) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192783) (lf 1130537656284774412) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 118753162035208) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43432789794823) (lf 878297596391964716) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638441930791) (lf 117659287601196) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 138001863180320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805995245751) (lf 107757508788256) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 12885426211) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 8265105215404137693238) (lf 2056347) (lf 2056347)) (node (lf 6376054863) (lf 138003205521456) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 140753326932016) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 1135001673762045996) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 9298239994716249522262) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1130538759688732742) (lf 16443547813) (lf 16443547813)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 963857187447881758) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1130531059349127182) (lf 64327403610133) (lf 64327403610133)) (node (lf 131407344877742) (lf 747675606019473422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 864786790262095907) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 7896071250339426730030) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777877) (lf 90170355744804) (lf 1777877) (lf 1777877)) (node (lf 7047159865) (lf 1099008059235991584) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 116561319460942) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1080969471202017344) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 891813891691561016) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162391) (lf 9076870042139403075640) (lf 3162391) (lf 3162391))) (node (node (lf 127005875298439) (lf 864791193677463606) (lf 127005875298439) (lf 127005875298439)) (node (lf 127557845958852) (lf 137998641561608) (lf 127557845958852) (lf 127557845958852)) (node (lf 16577847527) (lf 1044953871208480856) (lf 16577847527) (lf 16577847527)) (lf 3227973))) (node (node (node (lf 17716813830) (lf 94568939913260) (lf 17716813830) (lf 17716813830)) (node (lf 12282405043) (lf 7084333445201925619756) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 891797948303196180) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 1107966880112705556) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331252) (lf 131953073193006) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827027) (lf 91269867372582) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 1062939679261065252) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014031999119) (lf 14362001475) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 1135019264605536332) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1130538758749208632) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 140753998102608) (lf 3195173) (lf 3195173))) (node (node (lf 11611234443) (lf 116557896908878) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 16844980232) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130538761970434152) (lf 16040960235) (lf 16040960235)) (lf 3539279))))))
set_option maxRecDepth 524288 in
private def p35205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16341fc86b108aa0eca22dc39f0b52116c1db44bf83a6073c25f50dd87b20f7425fcf0f1c6a016c03f87430f961fb471a805b07423c4486e83cf0ba212fa86ecf11092612fe78d86c30d221b7478c44bd897a13fc25f50db89a6436622684baa1af1a442de8596a1ab11741db50d3859a431a868c5d1093a0f3a867c84100fa0bce414874085e30bc419682f2a0b7065c82d50c78332431a866c78d0ea721743a950cb8332072c864d08500f9431e2e5806303990ade427876285670adc19282b2a18b14a42a28562a18704d42a484ba8d730dac29e904c8d6b14a426d85628c831ae42bf86b48c7b19042be863c8acf14b43868566a18321d43cbc8570f2d42fe35086a316d142f638b85688f371f643cd50bb83f2095285cc5c1038511c62388510a16f17fc32b50b58d221aca859c6910b7a1aca16cc52d0e2d0b5616c82d5068142c61bd837d03c142be1bc82ea9ee716540164f6f9ee63dbc3318f70a15b1f2c42141af832e00ec10b81aea15703d4854c0890059429e3768718a14b3fdc35b46c98d221ada362c6c50b0e1b22851c6350e2941ae190906b10d9428619782308ad70e9c294852b078d15a62b584f50ad11eee43287baa13f151c2b1509d811202b284dc1a303fe00b284cc3cd20eb41d403f509780b641e284ac2c50399424e1ba83929f1717541e6c3a107993d8e7b186db0db23d5a7b1cf630dbe3e2a848c3a100ce0f3a847c27f06813d4e36886cf1ea54236194833b045d422e0d085e30b2d42260cc82cd00ee421e0e690858cb61ce24edc73900f5275e84289db0d3e275a842c6a10d46281a841c07b0eff1dfc840c86b0e751ea642e87a8a0ff17b40e5907d8cb620f23d2c8690f4941ce836907300f541ee8318800a0f30e841e6907780f641d63f2907390d21ce2838c6cd1bb541be23288731017219440548538dce214a34bc5970dde1a5c288506d874206643c487e5039a1af41e7506b90f61f0a834c4db0e3d21be1b483888e5f21bc397882d0aa9419e1a4838a90c721cc37187318e62218a832c39f0769418e43487e4a0c313f42878416a0bb065c0d74fb984c2196214fc1d10cb10896112867d0b6e1bec38a8ff7053d1a4e3778692853f136c35842258cfa16dc37d86390c6e1c5c38a835b0a5641742b182250a06141406e8ff71f723fac359829f0681417e1cf859f0769417638b835b01ba3fdc7dc8feb03fa1acc152822e8d271a4c288505b8526168401f81b0a0b31abc383440987da145c20440b3826a15240c540af815e0054059465d86f61972826d04d0aa9415e29783b9082d41561b880c102f53d2e1b48f4aa0a71aac3538596a0a30d5430c86f6a09f155c826c38d209720cc41a87d4830f056c0c350498a46184442950478946411640a8774a087155422f816c8e1314cc384439d8dda1c1c38486910b6e165a1cdc39d06460e6a820c73b0e4f00443938724a07f180c1fb503d80e20ea425a85e507a940e625a9038a07716840d7503985d21e1a81bc5e5206b1a4416f86c69eef0a141a04f5184fe0bb27a5c34b07193d267bb8f491e961b4c7a84f77a06a3dbc36b8f76a06b1b7c36a8f748f7f213c3df5033874e067c027802c882316e420883c68eb721ac3ad484b90d2212a633cc6718c614423f0c8290fc140c6435877e8f0f1a44363472d8e5a1e1a047c15f011d20664278818a05f17842f48262a04f06d40164771a04e1dc2399c7330eed40b62ff8654a05706840f050298a76146c21a85570fef1fdc813c87b1055043e085810f005940962c686b2a04707f413350218a5e120a80fc3a907a940768048556a0370ea480cc5e907a9405e0d085e903c11d3e42e874ea02b0d741cc501390f61fda3aec84f0eb9211e42e8846a0231a4435847b58a56105a39bc7370f69403e3768708a01b21ac3ee500b9056204643d88108ff71d9c41647338e661fea3cac8710f2940267d9882c902b1cc440a50078fc220a43c250058a661072801c7b110ca1da2800c7dd10d620fa7ffc15b02be035a7fec6a106a21bd27fdc1fd04c53fe62bd86c29fef161c2c686549feb15ec2be86549fe70e4443b4ff18122182c7f14fef8bbe1b0a42ac73310a93f261a98fc89fdb3ecc7ef4feb86b60e4a7efc34f1fbd3fa61ad8fe786220e4a7f2c1a3034a0d027f1c1fd04693f8637683630c6a1c2a7ddc6e71f753f7e37385270d421bd27eec3671f7d3f6e7e0838a9fb31f3c3b3c8710ecd3f5e7e083889fab06cc1af822e8f5f21c43d74fd387560eb42884fd1898e11242344fcf8892128a7e6c3c500593f2e07f869b09093f2629386130ded3f1e13f8fc583fa0d7c1a04fc38a4e05b27e0cfb30f9d3efe13e82d09f7b0c240ab4fbb8a4e1bd241cc11102b119760ad8133030d196e434878881bb196c2c2865c81b7036c00e80dc8faf1cdc3eb47a38e6e1e8a391c723107215e23cfc8570f3d3ee61ba87168f3b21ec3ce4fb781ea00b20c4c15b03113ed6226848483e306e40f848538cee1bdc4298fb390e221ba7d8c7cd1f5f21ec3b84779906a1de27d6c09104693eae19282ec9f53139c21b4fa786160d641c94fa586be08c23b6c579107a21a441c4735863608721c8c7350ed90e3e21f853b0aad0c4e1c88313071d3e8e28d8349032605b27d0c53d06d605e27cfc26f0c8a19e22adc3f1082915662ad84e30ab1) (ReplayFast.packedGroup 6 0x2043a187cb0fda43cc78d86910ae215b43a187410f9620a43f6878f079e4414246849508fa3bb22bcc86b107615e2324c6fb20d21ac2323c12900f10aa623f82a70d6d001678980050c8e0aa478d90e11e12079c776819900b2174c077c0ef0e8220a43c781cb0c9208ec2ed8ef9048a42dc78b50f58332016484ac5d3212943861ed8f1105521b5c78d408180fe000404042a987b63c441548eed00b203bc39d886b0fba4384784800d801a43d2154c45907b63c4487c800100ae020474b873b096a0ba443587dd055143e61ed8f1101de1cec43587dd21c316bc36e8f1d1e32180c22a83d91e1a42061cf8037076d192633d8648a0db19ec2eb865890a319ec81646479e26191c00244bf80fe1d0c3e587ed10a212fc0f04851a1e63c6c2ee83a105d23a5c24a83cf0b9a3c5c33d85ff039e1962346c09101d1191e787805b10a23c240f38eed03321754840911503960ae4323911121fa176478e868121f21922323c5d50332016c84081cb04760e8403d90970e761d0c39c886b0f9621a441d87ed20da3c6c2ec91050b1a1a342bc86471e2e437633d8658a103016c87d878890a3016c1d0910b1e22444403d873b0e861d0439c886b0f9620a4434883b0fda1e3c4288eed033217547c59115039641b415c8f1b0bb2441434685790c8e3c5c33d90f890a3016c8858f11222201ec3a088290f561f043a187cb0fda1cec43587dd074216bc0d085dd10a20ae417d81e104763be41398277040e19841ee8f0d076a0fe431d858d0bfe3c5c2e683cf0d7a441c78d4851a2220e842d784ad07ba3c341db83b508aa0fe44288f1b0da23c6478e86fb19db438431b48519df244441d085af07ba3c341db84551e3a180c78c86a32241180e34886fb0d6112b63408f1c88fb1b1c1748e96800b3c4c25683db1e220014776805908fa3c24077873b10d61f7430183d91e1a0e7c01b83b708ba00347418f1b059a051c74b46499e2e091477c400d873e0032077c0ef00f5180e02c81990e761d0443588290fba1e3c0e685770ba63c6c1ec8f0d001b00dc1db845b08ba003478c82a71d0511f61ed8f1100b201fc39d886b0fba1d04414878f00b21b5c78e8f1b08fa0ae416182a9096a3a5a23ec199039a07242e7823b1e2e19fc06e4005800a11660f38f08800b3c540028ef907b23c3401b80810e761d0443588290f561f741cf90dc87fb1d9c3b942a98bb61b1c1ec86911e1a03c478c4129a1021f72078c03708b5003601b83b708b6115478c85b10d91001615c83db1e2206842ed83a90dae1b7478e8f1b1e320ba417182e70b621a4474b859700ae3be403f873b0e861ce443587cb10d220ec3ee88510ebe00142bb800d024e4424077c03721e900363488cef19d603b47418459203e12bc25885110c0e0d0415486ff0d6500162fd8f1b1e321a442d88f1d0bb633bc675901f091a12bc2588129024e003400280ed01e203bc74184590a22180c78b800f0cce33b42bc868f10b6219441083fd0c91116623e86fd0d610ff6676854307b23c341db83b508b20ff42795109898e0edc87ac3d91e1912b678a8f131e1e0e8402d90f5222201ec3a187410f9620a43f6878f095a0ae488a8eed22123c2416e82db1e36434474b51099e26016c888807b0e8220a43c784ad0572445477691130b9a3c5c8848f1ca227016c789911100f61d0c3e587ed0742444c74b90d10e8220a43c784ad0572445477687c10e7621ac3ee83cf091a3c6c78985dd05720e8477c911f1e32448e34886c0a23f447c890d11d05fd447e35183b72205444e02d911100f61d04414878f095a0ae488a8eed0f561f048898f1b0ba21b4484b8f191e3a3be42ee82b902663a941c282ff0516073c88f8f170cce10c413c8e69042a037c0448e4ea23f16c433f8659222f163488d5115833217540e644ad80b6444403d87430f961fb41d084ad1d2e434478d91171dda175488a44ad8e8220a43d5873b10d61f7439c8869095a052c78444ad874212b478d85d120da3bb477c90dda23a17740d08ef903c208ec13b82730c2a43741da8f0ca23b0e14752511b89be1ada88cc123002205cc04180b901be39a288bc5dd1e3a441c88b85cd1e2e19fc7fb51178742445687883cea2270ba4256c4ad0d89444601b9102a21f175c32f510387ba3c32843c1990586421c03f50f59e1e3c54788910b1e1243d40f38eeca1eb3c44787805b0742175487e91031df2442c78482df0bb217540cc805b00fe1d0487a88290f1e072c1228f170cfe3c72886c2430395442e02d83a10dae1b7403f8f1d1e363c643a187410bb21a443e588290fda1e3c8828eed220e0ba474b8495079e173478b91098cfe073c06e510787421b1c7f7848d1e2e17341e75105874206642ea81cd079e0ae424686c6a2073a5c880c49520eb41d41e750ff8476037a87ac5d503320e8439d87430e8221ac3e5882910761fb43c783cf0396123411d90f4a1fb3c3c788805b1e3641d487950fb90d21ce403f50f98baa06641d08fef0d8a16342468657079e08ec87bc7eb21de072a87ac6c70b1a1a3432c85790bfa3c5a875c23b086243ac78b50f38742174424983cea1e3123436250ef90521e3a876c501082943ae2ef86cb21d3163432f50e7a0c620f2872c2450395438e31c90e18b1a1ac286fc39f04ee09cc33382071e2a3c7437d86390c7a)) (q (ReplayFast.packedGroup 6 0x431626790c4a203019c88a50b1834242c285cc19f217106be2d381ae9f17019c7c540b382b602ca81fc3ab207d1c263768708a0ab150c82a4feb86ea3faa208c3a7082103f60ae80fc87ef0eac1fb4fa183223e820e1c19f03850f1e1d383c68c131bc430447078dda1c1a382c6ed0e090a260d28288830b056c0c2418b82b6062a0c1c15b03051c2e376870a9f770d5c7dd501780e6405a7f0c5331fc143f619a832f05d943ee12e80dca1ef04ac01650ef8cc2195281bc56f0c9508e625a9036846708cc1938238a1c313cc19090e11049439e0208f10a1cb17fc31b4fc786f23f1a870c8350f911e463e58790a1ab177c8748feea167177c360507f857243c283ac199048a19ac83f501ba0fa17b280cc02501b13c6e04680d89e33439c2f64f17905a202643888088c0716f430186fb08aa42cc14581069e230e7c2cf90d49e133f641c34ef987423c4271ac5e705ba1e1a23dc073203503e607c851088e311ec23843b7873e0eda0e6c199039919260cc85cb0c9112b60cc8601049e43da002c0051df10ed62db8602800b3c2471a83b51e2e00142f584ad03dd3c3e026802c895b001478d848d20ea3c3c25685e9000a1b642458f18895b4064002400d80ae3c7400684aca0eb00141d085c900b641d23c4d0ef0f11406616e8f1b8da63c6a78bcf17075200142f581ef00e6406278ec03300f93c5e00283b509863c562f583e69e2312541e74f09800a0ed436f8f089e1b066487243b5876a3c4274bc5cb0d31210e036901e8fbb167c2e2866b0bd90aa62de82a887ab179c36043b5800a17ac0fa83b502963a5a1dace3500ae00142f581ef21c20ea403985e907ae3c341cf859f006e01f439d874310d61f2c3ee8843076a0fe478a8f1b09520f5278ac00507ae3c342cf85c70bda1b3433086710cd63c7478c8f151e2e16dc87cc5ff0df618da870ce3500ae00142f581f503de3c3c1d085c90fca43441e78f1b091a437a856c743215a17b2789d0ad0e8512c633885ec80ff12c403f47418e8209d441487aa9ddb14bc242484590d621123a8c8690ea1213642e884c895f08542d28405095d39a63d28274909f037c11d82748f87009406f4763842a101404e44bf90f61f0c190400d8ec6213c39f40059e26001425f90e100da39a471a80711d2e01cc77680531df20f6c7888e8301020b3439d87411e3621ac41487dd0f1e1a642b6800ca1c301c40398e3500a601b47348eed1e123a5c1618ef91d0706641218081210a072225fcf13097e0012302c6050cb133ae1af82b48d33066488644bf9e1e38d425f80530d32052c09c8137028e3c44741803300f21d0c3e587ed21e633aa34ccf0f21c23bb471a84bf00a63a5c34c8e351e1e17541d091011e211f963f290ef90d243ae39c80808d33444403e814d1d06444474b85d507421cec3a1874110d61f2c41487dd0fda1e3c86883cf1e3612342ec911505721e1c78c83dd0d323c32870c1e7097d437e16e86c49d4b16bc727c5ff0cf618ea300c5cd08620f3225fcf0f00a612fc0378069027204dc7768f091c6a39a47278f110c023c6c2ea819901021d0c3a087cb10521fb43c78f8b21d6072a727c5d52222432c1218ef8897f12fc78746998b52118c1db44bf9d2e38d478483a100a6004c00f801d212a0204776874300d607543e587ed21a23c6c25f8e3501021cec43587dd1df217cc784911107ba136426f8f0d0d8e1a4434c8f190b520edc1da846307f23a0c75280e7070a02b408a8e4f055e026c1ac835f136d42562ea9086a0d30b0c88a4cef8572122e34886c2800b001471a4487890e13dc245460180ce1802675c6c51e351f6e06287530fcd1f062838501096d1e963d287888ebf0dcc175832507251c96020845d01da0edc09387db0e0721a43af45738ae615b4324c2c30399180687981e10b47066484a44af8bfa186a256c0ed024d11f60228fb688b316242c5802c85cf0e8416690d1222a078687787ea80ff12bc28840059e2601fc00240ef80b643ca03fc5730ada11f403f80ef03c23c6c03f83db1e22079c36b8f0883c315b423e807f0ae60784077ceed00b203ba0f0c47d010212b439d886b0fba06842cc847d00fe176c1d48cef19d60f6478680370b523c6434885970c02078436182e385c60b9c1a041e18b3215c438186b30d620d7c22a863d07f20eca03fc56d1e1e016c2d18f0f00fe43f402d847d222201ec0f08eed20d23be20f0d1031df2016c888807b03ce3c240d0874110521eac39d886b0fba11f42cc85a91e3211640f0823b095a447486f902d1e2d116677c805b222201ec3a088290f821cec43587dd08fa12b40f38f0922220ae42d48f190b3215c478e86fb08b2163431b83f907661154320911d05160bfa22cc6fb0d661924145837f05fd01fe787847d0e4a1164776805b1df201fc834c5730ada1d04414878f039608ec1228f17107719ec85b44bfa2163c4222cc45903423c44787805b097d1c9602d847d0ae215b4888909700f61cec3a187410e7221ac3e5882910d21c943f6878f0ebe0f3c246883b1dda441434890689077444441d90699e3216a4881483b8b3215cc2b886910d8e0ae40e782e91d2e44640768e8308ee180c78e447d9e2a169478683d90ada3c3c02d847d0b4717742ec8eed1e3643f4888907288fb016c78a85a51e1a168c78c83dd1e22) (q (ReplayFast.packedGroup 6 0x3e4c23e8f8f0b8a390c7bc907922923daa8cbd19d0e72196c7c98e43232e3cac02c8f0d1e79465e23e91971f1d46760408e42894f00c42e2866922f9129625384a50a211e0e3c181b08fcf3e4c23e8f8f0b8a390c3f38f230b423cf43359192a3370fe483247e78fce3dac7c9847d1f1e17147218f791e7a19a404082f3108241cc7b4919d00b2466a8cecf9308fa3e3c33485c51c860204179884120e63da439c865b1e1a466e795919987ae3e148cbc6df03c63d728cac3d71f09464e2f691859082452e17980808fcf390c02d8f9308fa3e3c2e287e7005e01247b4859f229645f686785eca29711f47c7914b1f251f9e3f38f78a29719ac79e50b188fe452a3f3ce4300b63e4c23e8f8f0b8a19a42138f1921620f342cc859f0b3a00cc3f38f691f2a3a24402847f08860fe41e350b19c863e4c23e8f8f0b8a461278cc5c50cd2109c78c47c98b5a455a23ecf9308fa3dac79e87c91e563ff47bc47c99f2611f47b585cd1c8607947918035212e109c7bc464d876e419428e844908161fc43e4447d8c9a390c858800100ae01647518f2b01021cec1ec900d1ed2463c7bc81a100da0ea48c3917d1cba3a24044847ca1633e4c79e8e4321623a2401980770e72196c7868f2b0e7640341ec8f69231e45f672180330b5a455c8be50b19c8642c401b83d91ed142c679e8f930c9a3de403683a91c8601ec39d87390e7a403432d87a9100a3c3479581a1232639740448045216200b407a8ea2a3270f647b49187231f079479150b1822e3e4c79e8f0d1e560684326806d0bb60ea40448045231e40ac016828303ce0bbc85880dea323049c246901e9e1b173c786518f808a3cf47c9864d1ef219b411d8275040e02247bc80b107f21114770855122f919363268e78a1d7083c04e464d9c863e4c32680371ed243ac831860123130f647b5464f852a4622326ce4300aa3cf48c687391f26091c8c7884b1ef219b432685750c9d463e7c9842d1ef1463603d8e42a31716b4832517f8b9e00c48bf51898b5606c28c3c5ad21a1461621390968c130fc4304518384fe0bba3c1c783020d46062e7805922ff093c865517d87b63e128bdcf7907b610048968f84a2f3173483cc05b0062109c83c517780aa41dc300474b8e421d2c04e51758cea17b278ccf19079945ce01d820f20b945c60208293036145be03182c3039945b613f837905dd45ae27a84baa2d30d7c7f15167815210628b2c1111f69458e09780fca297452c7c25161a06220fc2f6515f89fe158a8aec0430b5a455c149915b8fc61cb40d8515980ce1754786515788ba0eda8aacf5d05263a228a9c5ad20ba401c1db51518cea3de28a7c35b07260cbc11a47838eba1e0a8a6c6df1f0941f62e5907ca2971b647ca514987ae3da47bc866920e5107e3dc82d08833106427c841e9ffb17540338245084e3ff2896c0412259451e12e85e3205540068009068a28b03b4091514380ca3be28a0c307072544fe2aa875710591f6e0308601048e1f6a89ec6750cd23c0289dc27f055944e612c8340a26f08142cb507ba0f60f3289ac47f078d44ce12389c8a2630ddc1cc512f87fe417a896c45d0765059e0b2816721c144ae2dc83c6a2531f1c3b251278bc2407a82cc5290905017e02f9058a24b3c1c77f82251e0541f674b867520f944862958414a23f17fc42b507ba0f6110a834c03d20d1447634890b2a23316a41db51159df6125c78247298e52031281dc2432075444e1bb818295db1d6c3b04ad195da048456851118bb2448a886c9d505fa27aa3a9c56d20c91ca63a98728a217120c884c507082d441628085628fbf20143ef50d787e6023a674cce719d21442868c40120c940068009072a0fb41f483950cda0e6167c020883f201a0eda844c5c907993a5e02f8e96a0eb172c0e550738b3e17b2790c6750cda3c820f0c1e1220141a6200905e9ffb3ff47c55059a20e17541218ffca0a31c4c1cd50498a8e0622821c5d7205940ee06290cd03953ff63f6879103953f763ae80109f93019c8824f538ba641ca43dc51b208521c602b908890d7016486546b983221ae2434c6e7209121962e590748963166c25844ad8b9a12b2112c5ff0449217602a8e96895f199c257485b80b21a622b9c0630ae5215e1d390d685cf019c173483587424342419c06720d120a63668f52904f065c81d48258dce4142411c6ed20b1102621d84088df31b9c37c41ad832e06b20d5c197035506c60cb81b087670e7c1d9482185ee3f720e4c19903910f3e1d083ce839706640e5481f8dce3f223ecc6e71ff91bd637386f487970e841e546f78dce1bda079c7d901e51d1e3ec87468edf1f643b747c5906a1f123a2c8350e891cae41a872a901b20d441947fd906a20323f9c8350ff91f2e41a87f28e871f2c3a147eb90521faa3f8c8570fe11a3e432868e8f6321943d8475790e21d5a3a4c8710e911fbe43887ee8f8f21ec3e347b790f61eda402c85d10091dee42e877a8e9b21ac3a6472190d21c82347c85b0d1d13ce41384f2903b208427947c9904613ca3e3c81d09e51f1641284f28eaf207c27943218f920c823aac7c706411d263e2832081e71d5c07947458eaa03ca043c745010d1d1e3a480868e571d1c04340118e560042394c72900211c863908010a1c71bec2db90e2a20f1754033910388520f32300c0610c01) (ReplayFast.packedGroup 6 0x131c22484648f8701a43e1814485cb0bd40f9413d811601a48c6847d228e09741728e892272009409e80dea2730b5c791808b00d20f2477081611cba02247c9d03307c50b9616b8f231f1e078c7ae86db1f2a11f4045825d0bc6012c15580f51f26167c1728f68a233168401a873b0e7240c432d8827036241d41a681f91d053c4601a9083207d0b5e72182d71ed6016c7c78f3d22a2468a16bc1a7011611f42f0806d203e3c4472e808903ea07bc8a3825d22320b5c06f8549030d44668a3825d0286037a788cf8f08fa022c0368e43006a069c79e903f03ea07bc3c2914705e60b6c03d80571d453a0e2e5805920ea073413e836d0eab09543cf87549cf3172c2d091748f5b00dc3c9c64708b518160198f1d02523c4212cc4632231022e12c8e431cf201548a68f69006e01ec39c865b01163cac3028f2303d24652302ce43229a3da401b8e7900aa01ec39d900d04b218140a68f8508b644e40a38ea305ea40c407f808b1e56383482e81b1069a3cf41048e8305920b2c324c4bf0f5a0a7212ccf5d1c8639e402a914d1ed200dc03d87390cb6022c79582591d4620cc3248f6b1f1e0f6c0ab42599c8639e402a914d1ed200dc03d873b201a181407a81491f0a116c7ca91390f26096430291a902291e4e89c8e431cf201548a68f69006e01ec39d90310c0a0a2c3c951a99c8645347b480371cf2015403d873b201a41948188605009601147918e5d0136417289cce431cf201548a68f69006e01ec39c865b01163cac2b691388f2706c41558f22849b046439342498b4200d42e580550e761ce4818865b104e06c442e9075039a09f41a68249049a12fc3c9821ca3331d0c040514da33a022c7958e431cf21ce432d914d232b3e3c42e8f3ca29b1ce4831808b1e5639e48a68f78a31f1d0c03c51898066455a8a6d107231144e634c8f3ca1af0a4c0d546059d1218147c790d71e79440e255901ea1af022c7958e43006639e483dc0550dff432474b46059e7a39e40458f2b1c8600cc02a80770e761ce4806865b0d3215b42ea8f6b07b63e141ec91571ed10eee2d5829700ee06a63bf81b08117022c7c78e431cf201540d48ea307763da41ee83d901023e147b58f790e721254214906307950eee72180371cf2015479e808b1f1e01e439d903103ca3c8c2d691731cba022c7c790d71c8600dc73c805500f21cec818900d20ca0fe40458f8f03ca3c8c82e82e1840e039c05742599c8600dc22a83b68353022c7c78e431cf23cf423e85e300aa01bc0f38f5d04b240ac0f2823b1e4600d403b873b0e7a403481887a90c9e3e54170828b05263a2407a8ee1070a09cc0d4820f1cba0eec7b483b708aa1bf21ddc04505cb11fc08a425981163e3c73c8259231e0b867218055006a01dc39d87392062418c0d8856d0b5a3da41ec91031ed5096617082e5077611f42f18e0f1c161bfc1a082590c091bfe0968e4301163e3c73c80550dfe41ec7b4803700ee1cec8068e43006e0edc86bc5ad231d41ee193828b01163e3c0f38f5d00de06841d385b303ca3c8c14a82931f2a3a24026847f20f51bfe193828b025a022c7c781e71eba01bc7218e791e7a068402a84550dfe3da41d385b303ca3c8c1498e89009a41ee37e802d21ae0f1a37fc455051604b472181e71eba00dc03b873b2062079479182930b5a3a248b98e5d0dfb011408a408b811611f42f186fd1ed601cc2f5901f08f313641f4446f9026127a045c6fd1ed60eec7218e791e7a01548ca847d1c8641ec03d82f31082454439d90310dbe1b647ae8f9503c63c8c0cb85a1104e06c481f85ed040e0a2c72e8577009244e4744914d08f211bc04583b90dfd022e23e85e300e60ea40d08e0f1c16022a8a6c5bd214944e67fb82a8a0f7390c01a91988dfb390c2e48e7900aa46a48ce43bb9c8639e402a8661235a1bf41dd8f6b23463c8c0f18f5d229a390c02a91a31e46172489c83f91ef210a483d51399c863e5c23a8f791d1210a4019909687771bf48ca83bb0dfa46bc72e804908fa178c03983a70cc206847218e0f1c16467439d82f32062210436f86d91eba3e540f185bd1e460f1c0cb80350b42209c23c846f08fe17b41038e890aee1bfc045c0eb01da00b4751808b0a2212ce259901e8dff1c9c04180b0877711f42f186fd0bd6390c7078e0b0d160ee41dd83d71f0a467439d90310dbe1b647ae8f9503c63c8c01a85a103620a2c32086b70dfe163434a865f04b644e28d7c6fd1e7a390c018807b0e7640c481f9199a3323c8a81fc5a122e53e5e2e0804f078d1bf63308e431ed200dc2cf807b0e760bcc806903110820edc832907307f217247b58f79094a41a472e44a588fa178c0398f9708aa3da42cf85eb235e3c8c0f18f5d0dbe1b6c7c284a51f2914d61b98fa6894b11f47078e0b203e135481f84a50dfa14d28d7c47d00e611547218f69006e178c7078e0b03620a2c3518f950c821bf41f4901f094a40fe045903ea35b11f47c7867f1f2d46ae80f84ab229946a639c90632205469e3e7838aa34b1ea413a51a38b9200d48d0c5a122f9440e8818f78a33f00dc03e507981ba11f27c9c2f3108211f42e485ed0dbe19847c2865908ee1f9e2c6857d0d6d11f67c9847d1f1e1f9c72e90791e463cf48b0c5a10b8a19ac8b09172a32f00c48a4c05500f541e68cb8f85233a0bcc42087e71cba)))) (q (q (ReplayFast.packedGroup 6 0x9f417c829aa37b177c32b51bb8e1e0e6a8dcc5150996154a8dbc1f904da08728dac6190a461be28d9c523104946c618481eaa35f0fb420551ad861e05628d5c449098e128a39bc73710cd46a64058468a33b076c857461f8c52187c2cb514186e645028cac8790e5546360d98281055938de1b18e36a2f701c40ab516f8a56158a8aac0a5013e00b274cc0a90c6a3a628a8c50108350fee3e3880b07f611928a6cfaf02f945163e28876a2731af441050b19fae1bd2854c737101d429613e8f798d4a3de2850cfc10ded41e6242850708353ede05480e89f3f0fb42034f95822e05427bcc3511ef11eee1b7854102421af40be82d10eeb1eec3ba4e378a5a38da7c7c43d1f3d114622880fc9f0b1dbc4074e378e1a38da7bcc29d0f6221cc37a4f6b8622055a7b4c3570a4e182c37b4f5d83663cf437d82309e7b06cc1574f2b889a12e2791c6a30dc53b8634d82b09d470fb421b4e99a20a106a744c11105613976035802c9c8708f41674e378c5a403a715c877101a154a714c62f1c1f02a411a4e0d8a3e1f625bec2a70c811efe2a3865c8af30df42bc47bd899215623d1d0a107251dfe04881708e8f147c34f86f48e571a7c7dd47259016119234ec37507311a3e13e84be8c0b0d3428e809b0bf704140b84579819e41222b9c311073515c63d187fe8a9f1fc43b544a587ee144223ec8750fe2102a1f7c22f072f080431b42ff8b6e1acc2c6863685cb073c13042d7955e026c5be42cb86e60c1c1cb420984120b2c03380651c510b2e1048e3700c638aa104c05700b2016c74c413f80b20b5a092c5ad22e5048e8b880f78efe0202045c0691f6d021e8ce80f7010e0f647b587390cb60494091808b08fa08ec12e8f2b027b17540e5412581ee17e483c40879e7a390c7b48037073e03dc2fc812308fa175c04580b51c1a04947b5813d00d601a47958ea303321754172873b0e724034818865b20c620cc88081cb1f160f3c7ae811d059208ec11e849903d21c9c32c8f2307de17ec7bc85ad0af2461c1db81b10d3a1a3c043413d9ed204947b58e43006e03dc2fc8123011611f4706813d1e4616b409f8ea305ca1cec39c900d2062196c8319065076e41740d8851d069a08247bc83fb21f63cac2ea91011f160f3c165827d0a7e112487042e58246463216bc5d503f741dc1e74165a10645ca09fc13d1e463da409283e10b5a390c01b812300f61cec81881b10292052c8aa413d9ed204947b58e43006e03dc2fc812308fa175c045819f03ca07a48c68f2b1eba1ce42ea865b20c645bc0e581cd079e3a8c11d823d04820ae424686590f86163c770813d1cba011c04490f6827b03dc0f28f2b03d23d7432d81230baa073415d916f1d4606640cf8e43006e0e7c706816102ca3a24190804b01ea00b40a480831f0a1c842478744824b390c01b80f7024611f42eb808b075201b41ed918d203e3e147bc873b0e72123480690310cb61c0c22d8f95024a3c8c09e8ea3027e3974200917b07663a2422a804b055603d408a413f81ee0794795819f1c8600dc091808b008e022401680f5027e3a2406f9157047615b40e5413d81ee07a47ae81e51e56067c7218037073e048c045857305861c9483281271d121004075804b21523972092ce43006e3e1422d8f9501ee17e42fb847d0b5a06c41db828b08aa4292091c47d01ee175c0458e4300a6015c02c805b1d463cac7b5825d202e04ec80f40f788fa390c7c782d71e4603dc029805700b2016c7518f2b1ed6078c2f191ab1eb903de79e80f71ed63e3c0918e891ef2390c019918d05e6210439d9031201a19d409283d71ed2167c83283b720d241cc1fc8e5d0b96129479541259f1e03dc7b581231d123de433a82d71e4611f42f0808b00da390c019918d05e6210439c87030cb61cec80f848d1f0a0fa436f8f5d03c63cac0cc85cb20ea17b411d8571027a3a8c07681250e4e05cc04180de827b04bc09a81fb2065048e07b8f6b08fa1784045806d203e13641f482d71e463e3c09e8f9707f2048a09ec47d011601b42f0901f09b242c2091ce4308fa022c0368f8f0bc2020439e88051ef2407c26c8f851e7a3b848a88551088903de72183c9024600bc01b803300623da47448e5d01ee05341f340f785ae3c8c045847d1c1e382c0f9806b011217041d3819f005a03dc084810b03863e5c113822101520d0412f80d882473e3c16b8f23231a1ce439e865b0f5204f408b812320ea3cac0f18f3d1eba1b6c7ca85bf029e3b8402582ab070a070c103827282cf01ac8a3412384760b5c7918f8f231a1ce483185c9027a450c7c2873f0f7e1c0c045847d1dc2059c795806b228e078c15c8f3d1eba1b6c1c28f9505fe0a2c091817301be07ee06d8195811203a2091d14502463a24075804b08ee04520b3cf8f0b92463439c9063079e04f424c865b079a14fc39e877b0742022c05a847d0c8638340cc910106da0b24090811d0e420fbc0fd8f3d02ce058e1f787470e561ffc2798321086e153c1c18194827b3b840458f8f1c860b5c791918d0e723a8c09e8f2b00d21cec3ad82f310820b947ae81471d123cf40b08e5d02c60224819814b1ed218147c241638cb641d411e8ea30b92418c1e7910101163d740a38e8906da06641e683a1016a03ac39083ef0e8e1cac40787bd1ef20b4433a917504fa41cc2ce810702c6) (ReplayFast.packedGroup 6 0x9e60dd860f241e231433385fd17ce09e43d28cdc84f3183c2fe8be703762314333920f005e312c81590ad03ce338c040873d0f5209e41c28cb0a2fb14f48f650ad805e2f9c0fa8cf305b6324402b807b0b8a166c33390ac9897170c2f485dd19ce33cc02d859b22f917f62fe81bb0c1e23149078667035e1e0442387a911ce12bc0af815b1896037c62a4c4b837601340af815b01be311c0b08c4a8bfb0ca419d82350376183c462920f005e30845ec85a720ba1df432d85fd1846254e02c8f0c8bfb17f43338c210b4e00bc82e8781108e186c818883f11e630cc0f390ef184e30841948337009a30741568293150d23ce2e285ec91cf091c13a48c599ee30e401781af0f0a0bcc605850f0a0a13f4285815f02b64524424c0df18cd183e0dd804b0c1e30e46448161199d183e0dd866702be0574819802f0c1e08544248bf5118a341c3d2c2450b9e016413a87a5039523160af815d206607946c785c5117f46142584849880a1694257884911371f84832460f8cce17f40af815d206630a45ec85a50c1e308c0f28c330b8a4832307c15f02b609142e7805903961e34426864b01be306c2168c2c83770ca419d82350a1e057419884fd02be06ec45f819f034e40cc910802d083a183c44d8215242a30e4611921104c6199c1228c330bf223ca44dc3a909fa143c20e833b066230dc7018d931b62226c1318d1b048a026c473489b8b9a00f40f28c091be2016c03d866b1e2641ca307c329067608d445f815f02ba067c016858103860cc40ad889b0c1e33347d3818d1189183e194833b046a13f4287815f02ba22fc819841d033e00b491081a703760cc490a82630c1d22fe0dd8329067608d40ae833102be48a44a9920f118e22fc13181a1005a0e9c87783a7186e487c6c948bfa41e05740af88bf245e183c7018cf5048a346c0d0921d0059183e45f815f02b6037c0ae815f245a068401683a70c1d48be45f815f02b630e412380df1835483e917920f186d254e91481bb06520cec11a850f02ba0cc427e815f083a0e9c01681a104c648ac91688bf245e254c61b522f841e085467a522da45a091c1218d1ca45b143c28284fd0a16313c1228c66a457057c0ad80dea45306ec194833b046a143c0ae833109fa057c0ad8d45184a352466f9229042e10741d3802d0342098c67f88bf049e037c62841bb86520cec11a850f09fa06ec6a28c252442106c914ccdf042e231c2018d38a44330946a2815d02be067c819802d1a620ea420285a5007a34d483287e317da1d0c90d49539846306c6108243042222fa0ddd2210a1e057427e815f0376084410a8c21033e40cc016841d075243bc616867312a6489e2fc83e2a44b057c0ad80df0476432a0ddd22106520cec11a850f09fa06ec20e90ef118d23261b5838a918f05740af88c7119200b2877d0ef08060ffc61450ef985a10146c3460f82b62334464889b018231542028c1a83774884194833b046a43bc287815d09fa057c1d39033005a232c20d88c7244616442c5859502ba057c0dd88d10c1e10f46168bfd000a36a404c9218a4430ca419d823521de05740af8c37244200b40cf8cf5041e232c194833b046a143c27e92250836231a912c5910b1616540ae815f0376234421e8dc8a4470f640f7522186520cec11a90ef186e346c1d48db100ce17541d38d93007a057c0ad8c0900f61ce432d8699242f072c87f8c60a1df143c0ae84fd02be06842f1802d074e0ea42c7841d242e30dc6c98db1007a488467a81e5181237c402d85c90b3e01ec179884121de17b2910c3a71b26083c464921f8802372290ec3a71b2616b401e83a91b624864604521b80b601ea90bc4fd0a1e0e9c20e921509fa143c1d3841d0422232490b8c2907fe30b290bc3a7242d486602d8164a42b0ea41d39215042a232490bc4050806361a90acc29185630842d281e517b230cc01b805b0ce2484e2e4917ca42330e461b859b06520cec11a8c2502ba0cc40af8c2304c6091445f82111842067c01683a91856019c43248bf82ba057c45f88bd0059483e1088c20a41b464c5ec48238a620d84411520b813605ba904c1cf061207ca313c30f02a906ee2fc81ef033e00b40dd85968c3b187431385968edb10ec28b809b02de153c3b652078a323f6c37b52058346068413043df8c5614cc22684d107720f7c240855b20a5480e22684d10905478e15591e2a403080c13351ff874e0eac20a476d8a2e46ba30bc6a90d5a165a306c6170c1a1db28fec37b0a92050c0c351fb8b0e15ec35b51f987d20f842ed901ea3ef0dec0998182a3eb152409a8184a3e7152409a818682830dec0a08182a3e318ac20e51ef8ff6155a2f7c7710ab10f7e2f783d107bd47b60bd91eb8ee215528f4c53d1499479e0c789a2a3cb0ddc38e476d8eda17b28dac52308fa46d28f1c5bf038547860e881ea84d30c240ea81ea84cb09a41978264904b145c7158824a3bf11243e350fd839e43f413151dd8272055a8edc5b503853c8e17e8f22a3b3151426b8562a3af09f43dd51cb8a5a472a8eac5190fb1474e1ba8fe6a3a30d7480751a9a35221ca8e7c715073515c612a8571086d3b8607f8ee0a39b0dd47d351cb8e22403a8e4c5230ded471e15386b2a38b218c7dd51c381821eea3bcc2550ef21e82147c28f02e113b620584ed0aa547060e78262a37f)) (q (ReplayFast.packedGroup 6 0x43e670a85e71a39416e1d785eb1c47130c1f44e1980b60f3a6acc2ab0229276e4ed902d1c21276e2db88871c2a43e471148878b6e1a441da8e191a4e1b262ff908a80a336ec6e083b51b6d00ee01d8d4100a21b2436f8d2a8d9300ec02886c9098605740af8887074e0ea41f24887805a00ec4ed46c980a200ec6a080091ab233fc4439215005e2fb404086c90e7634c481885b9077e485a6acc5cb242a130c19d832909fa142c3698d5320b617b433086d91a9e35642db86910df60ed43598113054a120c11783c50c79416e42082f301022fb2443c6d31aa51b260f1808119be1cec806903108b60edc0d88d4f08aa0a2c2db86c880a300ec6a08887242a45cc0178d3d00122fb4907807b20b6014469552158b3e1684698804f19bd014639d9031201a00bc90a8d532296485c6988051009631dc12c8d4f0d220a9435b4051829a014290bc02f009e013466f8c7703620a2c14b86c91a9d452e818900d005e11541db8d31009e337c8a581b0a42b0bcc420873b201a00bc2e385ed0cc21b346a78d592426115423983b71a61484e37d833b0652438c3209211837a08ba82dc73b20624034017905b1a62167c1db845524221b546a952118db6353c1da8d58a0b7013c0268cdf20b631da907c15d02b6016c02c80571a6a33fc64b84ab028a0ba416d8d530daa34aa8b9c887005e34f461280090b7216ec2db8d311a9e014466f91730f0a193c0a68d2aa2e71f848b9520d8df635627b9c15d02be164c7b9514b88ea11cc63b82971a9d221e01d815f02ba221c01689db833e06840f7488780760e9c0ddc3a907c500ee612850f02ba13f40af81bb007600b41d38d311a72105c20080e9110d00ee01d8d3d184a143c27e8d3907ba34c420b840112ad00ee612819f19be00ec194833b045e16440d080090b5e17e431d9061244634d45f6805b2296276a8ccc8af031a24da8b9d1871a71452e0d08cff00ce17540ae815b0cb6418c8a183cf192e12340a282b9220111660ae815f08b1393e2ed83e0996f098c06f41bb996e34f40dd8d31184a2fb469c84011c9e31dc3d2912c9c9f00bc0258cdf0f4a461a65bc1bb0012309419d83291c9e012c5f6822f229632dc6a4514b8b5e143c27e867b0bfe43be20b863a9c9f06ec00485af1c9e19ec2ff906100a242b60da863a9c9f30946a48bed196f34e48bc83db1a6906ee0048c2506760ca4027822f0375312e0ae8331066e056c0a2814b05d906ee5f685af077a0f6469c8d3522f2393c6a44009837600246a28c25189634c45f6804f19be03dc0d74c4b801230946a281bb196e085c66f804b189631da65bc4fd0a1e0ebc20e8009184a351420281bb06520cec11a8cb7009642b4541c1b9150542b663b83af108932de0048c251a8a06ec0178cdf080a16940d7889b91361e123d5c0570f55312e0b08cb68013002460480090376312c6c98c37005e42b467a804b21de37c48a5874f22e6380a3a7d22b04ba1d3c68d51738cd617148008dc8a29700240dd8c4b1b2600bc61b90ad19ea012c8778df118c2465c39d900d20d23722877cd93215a33d4040873b0e72403432d914b22e636c4877815f02b6175442d9216a2e70f6c6438d931bc6487c896514b80b243be0f28d1aa15b04943c287e1230e3722625cc37009e483c604804f19ea00bc1e083bf01021cec39c903120c641740d5903f0b560a2c6f88e0707b20f746d88de301de1adc3488e0a97070ca419b8a9f020a2a0c18782ac895f021404e400980122f6410a8329067608d428784fd08362ff413cc403095d00260dd800904f230cc625802f02ba057c8198c29185a44bc3d2d1990fc509e613c80090f4a30ac2f081bb0a1e057427e815f083630b43398c4b2066012c61490ef183a407c1ed920318621174622867f1705312e0048c2d0ce606ec017920f1842169c62587810f0a1ea41798275047648ac8a48c1a8f4b00240dd802f00b601ec39d900d20621e9461085a718951e96017815d02be40cc3d24c4ba41e41746104a8b80b6057c0ad80df04ba308c462c5d524491d8e02d86710b36484a004c009042a06ec0178763080643bc6e2804f0ce2001481f87810f0a1ea41798275047648ac8a48c588ec7143c27e841b042a0ca419d8235095d1d3e02c85cb244912be07489b8801306ec01784af0b4e486401785a722e61e043a7821502ca002404e840321de0f646d444af842a06ec0178329067608d4287815d09fa057c25787632066012c0dc841d21de2a0c4228c7318f601642d287aa908b13f42858105153e137c2414763842a0ca419d82350a1e13f43b1841b000a19cc2fc8aa48f57191c832476388060012257c27903ca12bc307c15f02b6097406f44af842a0ca419d82350a1e13f420d80e5000a100c4dc427984f208ec0dd860f18162f64333821504ea1e9c4229031095e06bc5fa804f17cd183e13c823b037600bc3b1920f0c1e169c82e87810f5209d433386731b991d8e19d833104f2098c0dd8329046a143c0ae84fd02be40cc20e815f02ba40cc11d802f0ec62314333815f02ba40cc03d873b0e7a40343d487aa918b30e46cb8215080a06e40e781e315062a2c17c8d728ec7057c0ae90330012020439d873d201a1d343d488c518721d8c6cb48c58cce1eae13a82150f4b30a42d290ef20c9183e9078cf70cce09d42fed14b0f55) (q (ReplayFast.packedGroup 6 0x4940f28cfc822743bc1ed850f09fa0f6420b815f02ba0ea457381a1005a00bc004850b154a30a461880810e76403422d8c3d0df6484c17f811309052a9687783d915ce00ec5528d8701021cec818812503ca0012552d0ef07b6143c27e83d9082e057c0ae83a915ce0684016802f00122a946ad80810e7640c40f2833b065208bc672863d0c9e1bec6cd4aa580760cec1948401222e379433681e5045e33c41078aa4a22f1004017803b222e19b4040873b201a461c8968cf70096322288bc00900760cec19481e5045e2a9431e820f0df6338c36e8cf8a1df0f6c28784fd07b2105c0048ae706760ca45f88c01215a305c36e8c0f03ca1bec117863c950b2f74194833703ce2fc41568293150a42b63408c1695cf445c00485af0752143c0ae84fd02be2b9c2ff867b21de067c819802d082e42b2877c009222e2b9c33d85ff0b5e143c19d832909fa08bc1ec90ee95cf48a45f48bfd222e00ec19d833104c6302c122866d07b22ff45ec850f09fa105c5fa84010bf22b9a914c03b222e00242d783a90a1e0cec0ae832909fa057c91c8c2300b248a420b89b700f61ce432d8f0d247630e291ec04d190148e601d9117001216bc1d4850f0676057419484fd02be48a420b9239247717fc33d863b045e067c813523980620ea40ae815f2462067c016804b2472016403d873b0e72403432d8f0d1b9a365c6448401225a0f6c6f25239a462057c0ae83a9033e00b40258d0f1a0e31cc20080810e764034896923787b6344a918c0312462343c6838cdd200f04948039186a46300c402c807b0e761ce4818865b1e1a33dc0928d96a4530f6488bc39d007605740af8c33180a371468b91171b1e40cc0f7511780b200c4200807b0e761ce4806865b20ca15b442d81cb222e3172911c05921923c32910cc231a3a342c90b8c4e9397098c91549b7806200dc61449b19362272c4db826d13e1272e135826f137926c64d89221139540968128638a44309c44e2521f8b9a425a90cc73b206204946d251c78b5a05928b9c035006230828b0c04b23c53f3632d885b18b9370e02d907701dd01de39d80768eb737943ee8d8a8c07196c42e439d80763f343018009073a30c461686752432487c61085a101020bcc42085ed0b86171c8b9875a873b4584914850f09fa057c0ae91612066105c00485bb033e0e741d4802d1b8617fc8565117847648aa6e1c15f02ba458481985eb07d200ec3018fcd22c2370c33a815f02ba067c1d4802d0a1e13f48198417073a00249118d97230a17142f6859d1b3616ec0dc81b5222e18ea6e1c15f02ba40cc6e18dcd1b0e19ac911516180763f348e3803b000a180c6788fcd24424584040873b201a41a491852218062057c0ad85c900b6425c788800522f248da1cec03b1f9a180c004815f02b619841ce8031244248a48b085c900b6468c84b8005084e48de2148cf7189a489406f825d19b945862f5850f0a0a13f42858ce91e22458402c805500ae36cc6858c571942451c91ac2db03e948ce6c191a319c948a62f5815d02be3e4a910cfcd001200ec301839d0bd605740af9221245233c481983e8a4533c448b0805900aa3794689860f18b54886004803b0c063f341ce8661238e48849148cf7000a1714800923187ae3392917c0930e4148a62f5800900763f34301839d24421a24330815d02be40cc9118d970b8a46142f6859d1b36002437d815f02ba40cc9148d9f0daa356c15284df0c8148a626f83b4a44746143ee90730b86171c8b98e14a44319848e383a9006205740af85ff0cfa1784040873b05e640344208cfd033e16ec81992210b2e3694834907304b2171c6e986911bad48860ae815f033e40cc016804b190241a463d439d8cc230c461692190752487c61085a1006a020439d82f3201a40c442081b11cf2308c0d0839d07ae30a21cec6610516308401a85a1065213f41db87dd20e611543518c390b86171c61e85ff0cfa1d6c1ce8640a43f48641d4815d02be067c2dd9033005a30a4017804b183a020439d82f3201a210412c87dd20e630f461c85c70b9617fc6208c230d22422a90cc15d02be30ac90c85c900b640cc6148037243b433c8395219984230ac8d1c05b2345485e042920f88621f6a7e6cfcd17ea180c6008bd900762ff433a90010b86171c2e48c1317f245ce254901e9f9b2f6401d800906760574194815f206608bc5f3820f22c2302c2ff8fcd0cfa305a82dc4a91c693f362dc83a702ba057c31d8bfd0cea23446bbc3bd0059180e01d800906760574194815f20b6180c5ec8bf50b7240cc1178be722c2302c2ff86d9181e305c37d867d0c71221e2f0902c8c0700ec261800906760574194815f0dbe1b643699173206608bc3ad8603187a35dc67c8f1122c2016402a8e111a3e31a416e91468eb7310467d8f1122c2016402a8e151a46183c635460382be057481983a70c060ed46228cfd1e22458402c88868c07057c0ae90330c0631148e38cfc8c0711fc348815f02ba40cc2dc8329066e1bec35982ad1f9a198433e920f01021714287850509fa142c39d82f30eb621042f685a118420014638803122f2180c67480ed0bca324425a9034a41f30e467b91c781ee40fa7e6c5b9074e05740af86390c7a16447e6517389fa142c6ad8d9b1b4a367c2db83b50d221bec8e38482a1f343e42f185df1a45) (ReplayFast.packedGroup 6 0x34089867b0bae19640d58bfd1b52016c16b833b0662084c13088c51a1d084e004803b073a0034089833b0652084c0f2822e84273a942119060835710ac16b81ab00760e7400681130012084c1608461080230ac16e845688c3360c02d84270852365c62a85ff0cf6175c32c825d118a341a160c1ab08560b5c109843d00760fe41ce800d02260024287833b02ba0ca428284fd0a16057c819822f1d4a115c2308ce91b66083c2fe82c088c3143c28284fd0a16057c0ad805b084e10a467b8c67041e037c03d823b0e81115e2308c2a85af05740af9173206626da109c42b001a084c615803b00120e7408990970b8617344288c38842710ac0d583f900760e7400681130012100416b8d83042600ec1ce800d022606ac20082d7095e10ac6c18009100619ec22b480386520cec117819f02ba057c4b49026895f002401d86610cda410c6cb42d7885600c401d81ab07f20e74006811300120cec0ae832902be40cc1178ea50bf20b5c3368cf71b66016c84b856d02c910ae0d583f900760e74006811300120cec0ae832902be2f645fc840117ea40cc1178be71d4a083c605866d084e42b455741ab801200ec1ce800d022605740af81ab17b212bc5f3903317ea10ac400c5d710a110ae5fc803d02be056c605866d084e173490b842b17b6200c40080df201a212c11d903720c912be194833b034e08bc0d58bd90076083c004839d001a044c287815d095e2f744228ea520c2108c0269057022a0c3c0f5484597f205740af8c0b084e2a7446588cd1e1e4182257c3290676069c1178bd90076083c0068bf9073a044c004833102be056c07f84af181619b421389bb150a32dc07244af86520cec0d3822f17b200ec1078009073a003408985af0a1e05740af85ff0cf63a9431c9061074e415c1ee83bd180200b4467845f182e1bec60742c182be056c33688e704ea43fc62b41ab80760e74006811303560b046154461884e30e2160c05b007605740af82c1184240cc4db8c2900f61cec39e900d100a4194215856d1872425c16ec4291516306a160c05b001200ec19d8329034e00d4117807b0e761ce439e900d20c620148c58c29085630e475284231846441c2ea9225183506ae01d839d001a044c004850f06760ca427e80310582069c803822f0356105c6c182139d4a115a0d5c21300760b04194833b034e08bc00682dd1372231c072804d077e2a7c5c181ab18fd0b761d383290676069c117815d02be0ef401680e910fd06ae018815f02b6016c8bc816500f615b439d90310356037c912810518e632240e79146858300ec1ce800d02260024287833b0652141427e850b05ba08bc674805b006245e403d8cf70e723a94831906108460b0216ec213006200ec004839d001a044c287815d09fa057c819841705ba07940f48d0b1abe016403d873b0e721cf43a6865b0f5212bc786846085bb00c402d907700b6143c27e815f02ba40cc20b8213006200ec1ce800d0226002416e807b22f21cec39e874d0f5212bc230c1e5033e05740af845b0bfe19ec2eb8ea50cb206d40d9823b005a240417e827285bb00c416e445b8a1e0cec282833109fa142c0af815b04c6212222bd1791b2d10ae336842708850b7602d81e503d2340c88385d5244a314a160c05b0855084e040873920c6196c39d803b041e081c0188009073a00340898213058245e416e8cf71d4a4184211842b99ba441c2ea92251899108e1d3815d02be06846bb42dda2f2403410380310a1e057428284fd0a16057c81984171d4a365c832856d212e10a4633922503ca3472160c20f040e143c0ae84fd02be339c81984171d4a36cc78681e51a15084e01d839d001a044c02d80591a160794673420b806201e2089c15d02be30cc089820f0415044e6198c051b8a36b40ae815f0226082e7c98cf28227044c02d803102be056c8bc807b02ca37d439d856d0e9a12bc62e922501be097468b411380b600c40ae815f02b610046c7903319e6083c03d81650e7a15b43d49097085210f44278c5c801b0e7401d815d02be0ea457381a1005a00bc0898c33180a371422d8df50cda082c819804d19e6320c10783d71bbe020439d873d20621ea486b82751ad608ec80b82b905b60b746528dfd092e0032105c03b073a044c6e2845b1bea19b46028bd31866057c0ae83a915ce0684016802f0bd2363c200900719e6012c64188450426082c5528ca500ae2a0c03c873b0e7a403440281e30766110c6b5846108ae10ac21182c1057a4382552c15f02ba0ea40d0802d005e30cc6e2900719e6012c64184010bd2020439d900d225a440c6ef4a8380ae03b403c87390e064642422c03b073a2b9c0898c331b8a363c200815f02ba0ea40d0802d005e401c6798aa50096320c28784fd082e21145414aa582be05741d481a1204d116e01d839d02263714619815f02ba0ea457381a1005a00bc004850f09fa2a9420b8d8f200e33cc2ff85bb036a116a552c0090bfe0e74089815f02ba0ea457381a1005a0cec19485b9206608bc1de845b8c7619f4700411395ce002419d83290b5e044c2ff867b03ca08bc31d83d920c1044e57381e707b2057c0ae83a915ce0684016803b00120f6c87781130d0231146f780810e7648648068ddd1b4a33f4200804b225a3232089c03b21de0f645738113188a020439d90311b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x210473c474f8efa01b401d8cf5001230dc6048035009201146c98c870b5a020439d82f3201a21048c48de307b637c43a787dd1c051df601d8cf5001230dc19d8329046230240d7815d02be36c43be8d1b034201ac0168049008a364c1f18c870b5a048c0f38d6e8efb002461b833b00760ca41188c0919ea00d428784fd02be019c2ea922500f6004c39c82f30162196c8318841082a1f0c73c8df0894f143c27e815f015e02ac0248414835f13f40af801b23fe02c201dc009186e05740af819f008e129c68d81af206600b46c983a91b62019c2ea803b181200dc912403b801230dc0af804702ba06bc6a2819f005a0ea46d884a71a360cec1988c6104c200ea0d7c1af195226ac6a241af8efa129c08b81af12ce31820d7cd451812129c68d877d1b620b9c7058081094e346c3be8db11ffa380c2ef81af0baa014c39c82f30cb6418c42081cd079e1f0c15c848d1be21e1c33a85ed0b3a381a0d7c77d00a6129c6a289ab181206bc0f483e293571df46d884a71a3601a402f8c6092cf02d403a477d80a6129c68d806d00e230246308ca90efa364c01b8d45048641f403d8df10e72196c0e482c303d235ba3bec07100da30240298c611952129c68d8009186e011c1ec8df10b96421c6b78d450486217433a878d0f1e1ea4179827500f6081c01990b90546321a253c4a700a601ac0398c61181236c421481e51be2172484c44a7801230dc0af804702ba40cc0cf802d075207941f1400981221df46308967094e30243be8c61012226ac6f8800900b20714036806903d206ba4d5cc090062016403d873b201a129c3be8c610a1e13f4048841b02ba057c2f590691b2640cc7cb806d125b137c1f344a7981200c43be8bd519ea24b46f885a11356346c02c84a700f63c4488c49ab8efa3184048806b001124b63be8c61012224b44b3cd1b00d60032496ccf5125a364c604805900621df4630807b0e72196c83187c382b60f641ee8db11bc617548808ef9079e072c15c8ca9091a08ec3e1492d981200c48038d448efb302405a850f09fa024420d833b065224b4006823501ca01cc3be8db0925b021402a8d1b125a32a401891970e7215dc1218d44925b346c0188055232e1cec39c900d20c6441c6d889670cb6073415c892c92cf15b42e58df107b243446c9492d8e72418c02a80b50122057428284fd02b6441c6d88071028a12ac25a80870b4635bc0718ccd0847158c18884228aef06643a8865b03960724061857702321c82480c5cb234123a612189c68efb10a43be48e780da48aa3efc7df20c9233e0c78a40919b166c2f6445780d6037a211c15b08ae056c21148cb9a7237347868d0e918f149c1ab86f6918b34e42138d349153415444dcfb10715213e0ad80e901b5212e3a08849885a10a46d94845915224b40c889669007149c37b478b885a30e23bec9bb013627da3a0c50f0a0a13f42858c5918ce109c62b4457832606344d542799e2612c20d7cd1b195236c484a8d6e82eb00340298bed17b205d45ed806b04f2115c60482150e821e2c006817517b601ac5f4806917c209e40d781e917e20b0c5ec8bed08ae302410a8329067608d419b833105d626d40668a7d152209bc1c98a88835f00345f6817517b601ac13c845700a630245ec82150e8201b45fc8be90baa2f9c0d7877d0cb6072c11d80dd0f1719fc60b474197d22fb46058667095d115e5f684570e82302c3368bfc8e8309e422b86612085115e13c800d02ea2f6c0368bf900d62fa40348be117b22fb42828331066e142c3a0820f17ce07a45f882eb05861e2c33d8457180212e424a8b408f172fa45f6833b0662302c1318245215a2b5a3a0c279001a05d45ed806917c201ac5f4806d17f22fb402985050a1612bc60585d70cf617fc22b8c010972125450580cd21b912be1228e691e19115e5fe8279001a05d45ed806917c201ac5f4806d17f22f645f6850f09fa0b9c7fe8c131816176433d85ff07ba2fd420b840113f2033432c4279801a05d45ed806d17f201ac5f485d500d22f845ec8bed00a600846028457048a302c5fe867505ce40046098bf50bbe09e42ff8857181e16748ba883d0cb6418c880907f079d09e65fe8bed17b2143c19d832909fa08d4604841b042a09e222bcbdb00d62fb460281f317b601ac5f4805300da2fe42ea81cb0f1a1ea422b8c090f1640c481f8be70b76004c25782070bfb0c3c0e144af97b601ac5f4805300da2fe42ea81cb0f1a1ea413a867517f911867ee810682eb00340ba8bf900e22f845f6807317d2090c19880b5067609842304457842a19c413a4175801a115c0378be1016a056c5fe80e50852269c0ba8be488c302d40ad80e117ca05d44ce445797d200345f685d517b20214029903b08522ff2215c495027d108e8f389ee807b100401e820f0b5a226c82e439da34a1e0216ecd83084e365a16bc50f0a0a13f42858c2b041e33a2160cc5d0486345a109c5ff20d906ae2148c4c82270cec19889ca807710a412188e8801b00ec19d833102be056c00681ab1b52084c6e6811304c6343c06f824501ca316421889c8822706ac5fe800d1b52016c16b803b185a0e74089815d02be0684160800503ce358c16e802d074e471c6c342dd80b6083c03d81650e7616b48188d8721ae48f2160c03b073a00340f28112842700242ff803b073a) (ReplayFast.packedGroup 6 0x19ac21387dd23462a7c024804724652a7e4ed815f152302c4115800493b7104c6c34001834200240ae815f000200bc0018037006a00cc427866b0bfa483c426806b005a0e9c9198c7b0456478c6cd859d1e32361a2fec50f0a0a13f4285815f19d217f46c1484f82be365c2fe8cf6909b057c62a85fd1899212609280750012057c69a8d490b920b74548864b805e192a16ecd35034201ac160815d02be00bc01b802d074e34c2092c0750012057c09280590b960b7469a8d49095a314422d88c5212e192e01b80351a62337c2fec413045602c222dc059002600bc91242dd824a016403a809105ba2f5c2fe8013005e011c03d8cf70492116a2fec2dd1b6600240af8dcd0cea468c67b822b016215be20983e285bb172c02c800902be09143358f0d10ca12bc3c6878f0ade167c103884d05e6192c03d802f0162104c16e8d86824b01d40048cff1a16347402d866b234633742dd822b008e07cc0e182a51a3e343c2ce8f1880eb01d409281aa8583231484b41ab801a0cec198806b04c6213a092c5fd001217fc006807500d201ac1608849024a36b468b8ca505ce46f46fe41258f120b0403a85fd109200242ff800d00d201ac85b91bd024a342c65090d31b750496006807500d201ac0298125035600c403d873920c6223433a8d0f19460b9c6eb488d992e20d46a94849801a01a40358053047603344248dad1a161e2483a4849801a014c1d088491866345c01885d521952126006805310921e2483a8cff1846324c33a8031111a01ec0f983e70e721cf40a687a918e609d4076922e909330b46878031219241d22fec0090bfe003403a806900d60b04029884913b615fc2fe4a858b3a17b22fec00d00ea01ac16081ef07c6003403a806b0582004c00483e703e6137c7cb862f0bf9276e00682c10042008c00485970b720f8a424c6610bbe06ac6d68c2b1a1632846dd80312192434a0d5c125006206ac68b8ca505ce37f20d5c5c3234601ec39c82f320c621042f690730b3a06ac6498f53195d06ae2e18835228633ec6918de91b3e387484384731af60a948fd4125983e308c1738c4080eb0b04006805300ea36b469a8c57185602148cb87390cb61d4474b8d0b024a031412381ab1b65049662b8d351856465c39c865b1d2e342c09281ab801a00242f181d1216e19f46e0412598ae21246d44075824a0b0400680530356172403a8a85006201ec84b873b0e720bcc806906310822b9c3a0805300de312441a8c6b18a2172400485bb0046190c2ff89db21162a7c8ba4ae7801a01bc21484311946276e2e48053079e1234010883513b6071487c80091b0e37346eb85ff10ae374c36d90df1ac5276e0e290f90b920024011859f20e641941db866107f211544ed81e315cd276e87c80090db6276a573c661205a35ca542c5c91836020439c9063079a10a4616407580ea00c46128c1b1846017c616407586620cec130800d00ea014c004850f0a0a13f4285807b0e72196c5428c51189e3c346338ae718d6177c0ec8c6c95cf01ec39c865b1b86168c62d814b18a52a162e4800d00a601ec39c865b212e10a469c85c9212e10a474b8d0e835700340298d4118663174018807b0e72196c0d58ca500de345c16bc5d510b506ae0048d4118ba30cc00692171bea0b0408b80750bc606ac11d8e0103b317fc33e86568357014c018807b0e721d440428a8501890496160800d00a60cec198917300f61cec81881ab024a074413041ab9b5a34d416b882719cd049600681ef03b2014c8b982c100f61ce483181250b92425c0d58aa523462a44788866b187106ae00485ff0cb219848d181ab0009049600681ef03b201bc0299173001201ec39c90630e7640c40108d4119e630cc62e8ca5024a059490b88351b1e16ac6fa8dfd15af447c6fc4aa5989a180467b4a919a6a31446a08d490b8a180e21890968583003403982c103dd15de2e78f0d0396093c62844239a2e34743ee8d068583003403981f3066201b419d826101ca2a44036807100e6014c2118c33194a317468b82c10aed108e029807300e201b42538423245a27243018c4f18c6306c01892228c07020421687390c063472253cc59194630b468780810062021412184a68847008400485ff0b76008c2f0859700da01c403980530cea108c6278c491836172c018807b0e720bcc32d884121a617b46358a9f8b3a1a44634442380e6141427e80810e761ce4806865b1d2e308c8348d0719660f5c2114a9186620034036833b00e609840388021001233fc6288d41184a325c69c85cb006246048cb8d490e761ce417985ff0bc2403432d884120d2434c6988d5310ae353c2ce85ed0cc2195a545d01d0ded2a162148dc49507488467f4a7d88fe1b6467c4a0b89b2407a4f7c5e3216d272e09d8152938f2b4451449b5865213f431e863b0b6e1c1a4d5c15d02be163c2c8802c801300246e4487188fe35623c1c5ab052e1e0a2bbc031232e0214253c5770e7107262e98870835f090c1619149210a072201dc33b0652057c05680af008e08c2004c1af0076002461b833b065208c407384a692cf05740af81a100e600b23e1c04501611df62d680430e9f420c82e41af9a8a00ec0048c370a1e0cec0ae832909fa057c11881af18121df4036874f016200b420a81a11a36016401d8cf5006a01ec1ec82f31be2)) (q (ReplayFast.packedGroup 6 0x33e41fc8cfd0d021bec17f456f801209dc86b864f040e366c6d2845b8d02438a170cd8b19e2359c091c5ad024509de2d6917081ef0004009800d00ea011407b81e718f103de009800d008e0114638804918f616b4640802f00020024040873b0e7a403481887a9231641741fc82071d4a004c0068045191219b419d833101ee099c6238247085a17e457740f782be056c06f823b18de0e1413b40758002004c0068047008a01240178d0718e633742d680810e7640348ab9236800301d40008d4101ee363c01b856f1a2e1a646d682e10baa016403d845b1f9a1ce2170c0010ade345c02c80751a8203dc6c7803700120b8403d8cf30e7616ec11581c3201a07cc15182a5190609646fc4699800215bc68b805900ea350407b8d8f006e00240af86ff002601b41708c5d00f633cc39d87390456403432d80b10d320fe43a946ff8752000403a815d02be1bfc6798723833e011c01646ff80ea15bc0008d171a82016407b8d8f006e01ec39c865b1e1a37d42f0873b201a16b417080451906455c5058dde8adf000403a8d4101ee363c2b783a912ce01140238c8319e616b409186ff1ad6015c652814b0102377c39d900d23111bfe00080751a8203dc6c7856f0752259c0238cf30b5a01146418037001201ec3be873b040e40348189065076e09640d883f908aa37e414580af0b6e1adc320858d0df618ec03986890dd7183c073456f81ee0f8a211c429212d0b8607b8d8f049316b401b815f032f01ec3be873b040e40348cd80b081ef00240ae815f074e16e40248413078e02c4103822b19e600d407b8d170342259c0168dad00a601ac037807b18ba329439d87392062418c82e8601106a16ac6fa8dfd21f22b5a07bc03500b201ec39d87392062196c82e856d0b56216c0e58df918ba08ec23988e707cd000603a800902be03dc000802f006e00d4375400181ee000403a819704920b841d489670092361a124c05300e609220cbc0f70002065c2118053049301b469c82491a1d108e0cb80f705c3343c02c8d390b964894124c6ff18b1065e00083a912ce01d4023918500e603dc00480810e764034818884f032e183c00282e1104d065e69c87dd1b9903de0008075032e03dc0098049008a011c12484230cea15bc30787230b3e46143ee907319ee32242e381231c2a35cc3d287dd04b2439c708905b0eb51c8e67285a11b2e192e2e291928adf19d40248047008a0ea4004864b19ca31ec62a85a100aa01ec39d82f3206221040d885ed052e171c2e28d9b1b3e15bc6cb464b8cea011c02283a900121e9482f83f901ce02bc10380810e760bcc8188841104e1f748398c710b8e096467b8cfb19f215be2ff86910b6e422a211c0f7242a01d40238cdf009234c40cb804518ee00241f480810e764034818914b04b206c46a7828b241a1902124c08100ea03dc0238045009200640cb800101220bcc420856f08460164124442385e6210439d900d0752002467f8d07084631cc33a85ff0bc209648398d1f0b8e16dc69186910b2d09262d0873b206206c4413834d05e6210439c865b1cf2240483a8bcf0cd207e41248e828adf339466f8cdd0b3e19d42e585ec81ef065c00083a900ea00240ae815f12ce03dc1fc84130ade192c03d873b0e72403432d884920be3394683819f10ba00b4036884c8c9705740af805300b200b40cf8cdc8adf00041d48967034e07ba07bc001032e01d40af80b1040e15bc07b88268adf00240af80b104560ea44b38cdf19ba19d402c85cb00f61ce4179865b1082217483a90730add065e00083a900ea00240af802f006e00d40198967032e16e420983c701620f5c1158cf114fa31c22b7c84d0476239a0cbcce518f616ec11581c3054607ca000c075001200042ff864b032e00bc01b8035006615bc0af80b10456339463885b9078e11d41f346eb93b62a420cbc7230dd60244004815f1b52016c03d873b201a40c442780b1040e08ac4138197153d213e1fc905f13b51c8e375872320620f8c004850f0a0a13f4285815f0b72104c1e380b107ce11cc103822b104e33a467c805b0b92167403d8f1322e91bae00485ff002601240238ae70dd60fe4053884f201a417c6c189db19ca2d0633a91a295cf011c02480130122143c28284fd0a16081c052884f201a40c44138ce9032e3392427c07702be056c02d805900aa342c62b825d01a91bae02380450092024437587238e760202375c00920621bac63d923319ca19842d081b10c760a5c2db8d9a8dd740c480680090b3e0edc22a819718fe339c12c81b11b6e0a2c2db80810d6e18ec17986910cc221046dd85c720e5065e2cf839f00b6172403d90970e720bcc8318841079e2d0437486eb179a065c391464b8012057c69a805b0b92049403d873b05e6403481888410c9621240588049008a48546988c770bda0edc12c866108aa353c87189b490930fe4209905f1a61192e00482070456209c66f412582be192a000c075024a06844248001109e36cc2e2866b15ce46143ee4ae7801205740af8d83074e012401685fd00a64682427c0910012057c02d85c9212e01ec39d873905e64034818906310820f3c5738bd717062d046cb884f0826209c5e9c20701612d0629f85c90b3e45d45a0906497072f5c29f85c9012201240238d9719ee167c8c5917516830fb43264ae78012) (q (ReplayFast.packedGroup 6 0x494001800d023a01d4029802300020cec198896700e201b41ec826101ca26dc03d873b03d205246118c1f183606bc6134149866e0cc4175815b0292341c6498c4f073e10040428885134a09344f0414982ca052464e8163189105966ad8c5302c71004474414986620cdc17a82c3035e0bac62a840113c1047602980231b52259c038806d094d01d683083f9001a014c0018125000200241ec8c2b006201ec39c873d0cb6201440080531b6619b478684431a1601ac4254003803600040ae8075006200cc00189b722e630741ee81e91862309c0a48115055604720a4c001000601d40188033183a26dc1ee8c3122e607a4613847f023b1b7461e40038012000400d8075006600d401b8003024a16bc08e800519ca31c41ee841319e20f1c22a847f19f20524426805f08521f6c66e8cf70bba21420a4c05b02ba056c658855101021ce439f9063103243cc2668cfb0dba123424a8ce3192201a416f8144823b0024000801b00ea00cc01b805b0792057c11581e503d202c42098c7b1a0e356c2ea9087193a05241f0407585ba059402d83c9024a006c000807503ca047403d873920c62a940b18741109618046e6416380b601ec39d900d0012057c84b83cd0b9a081c05883f90826462c6cb411d83ca0684048805b02ba057c0ad806b1ee600b406f83a700f61ce4831824102c6425c1e585cd091a0472120c05b00f61ce4831873b201a37345e88d87000a17348c585ad212e0f3c1f6842f0c99058e02d807b0e72418c0af815d034200b41d38f730792109c1f084d9023b05740ad811d1c2a20d465581cf028904762ee86c080eb024402d83a108b201d405a811300d201ec84b873b0e721cf432d90630ef60b0446583cf084e10945eb8d1d1956066409e91010932090411e82c9023a04840b1872680eb11641e490970e82212c03a8d0e85bb00042eb83ba853f40b400441658012000440081648357175c2ff867b06760cc47dc85d70cf617fc14f800c82cb016c03d873920c6196c092800103560b74218856d0b9a30e40b281e5154910c6287850509fa142c84b843118ce10a46e64431884e10c462c44598b9a175468e42dd87922a0c916813c8583333c7868cb2824b34e400d856f1a6a000409283dd1a6200dc16085d90aee1162160c001024a0f7469880370ade34d416e85d318a201ac67f85d507760b022e9c0371a7200242b78d35000210a484b85cd10a2352216ec001024a174c1ee8d31006e34e4004801b0ade34d402d833b06623dcc4d5807b0e72196c8318fc919fe0b746288601085235241e5867b0cb2123417286c685bb15bc69a860f1a92173416e45d3800204941ee8d31006e15bc69a8d530ba2174c160c2c11a91174e2b78d350012049469c800107ba34c401b85770ba6354c2e885ff0cf6425c214865904ba31422e9cd5319fe0b9c64b84d9189515de6a985d100b601ec84b87390852418c62880691119049669c80090ade34d40008d3d07c20494612917910023522092c3a70012006c2b78d3500b600042d7815f024a104c05882070456337c03d8dc30e761ce46a9903120c6176482e856d0b563be484b83cf1a9e325c462848d0d22352481a85ff211607aa2b7c56f00da314419883a90036259c19d826119fe016400085db001215dc612917f0ba515de2b783310752006c4b3833b00da098467f80590002176c004812500fa1ce432d85770ba720ec6a4456f8752006c4b38cff00b20004004815d02be0034016812507b2067c6988cdf032f16b40cb40f787f22f4a00dc013001a011400d8c77008e337c0248d31000203dc69a856f03ce34ac8ae83db1a7915be00d80f71a6a004c00680491a62011c66f85ad008a31dc017800119fe016403d873b201a0f6c8c48d3c895b176c42840f780260034022801b18ee011c66f80491a6200bc004800100b61a6469581e7100233fc6a48113095a314200dc013001a011c0228049005e000400d80f70ade174c0f3863b00b61bfc3a9875b00fa1a6439c906315491d6e6cb917718a91d4e009800d008a00bc6449177188d1bfe6b9917718a51a6684182768c77360c63f8ce70246357a1e6c73b0e7240c483183cd0ada173482e8cf68ba7004c006804900360f8400080f700260034023804502be056c7ff80df014a029c2fc85d28c07109c90f45d3801216bc31d863d0b1a079c1948337055a424c2e984e10e39174e19484fd22361c1a2b7c00101ee17741ddc851001103de07b801b0012000440080131a1600bc68e81130b9a180c62740f7803600240008801038a00bc009811300ea315c62c8ffd18c501d602c81c500f61ce432d90631e1a232c8838db28037004c006800100ea0f6c02c85db008e0114024802f0032004c00d80090b5e03dc1dd8c7100f61df439d8739040e403432d918b1e1a0fe47528c8887770164023802f001201ec39d8739201a196c78683bb231241946788de507f21df41038ea48777011c004856d0b5a072c67b82ff847620ea170c5af06520cdc34886b70d860c0415640f780b2002463d8ce51e3a488c1dd87391b2e366c32d85ff0b2e1a446cf85d310b6489462a40758002004c006804700ea0f6c024802f01ee079c17080810e76403481882ff1ab61f2467142ff802600340248045008e0ca419b82ad0a1613f4241802f001215bc6728259225a) (ReplayFast.packedGroup 6 0xe160e986531ff50cde29c851b0aa90cc6823817885cb021401c846085c309bc43742dd8e1e4052161c4c51f9d0b061bc82e4853f0fb428e84f2852f04cc1bd82ea84ef0cd419281b30461099e131826701123972139c34b0e8d0946293816e849b18d4384424985760942120c0470456070a0ecc5b70d91074601b859f0b9201f439d8739201a418c1db84c71c3106be02c90748357013489a4197808616b41db417582ba057c391416589521b12092c5b719d9047614b81b080eb01a40a2405380d2037a00dc49d168900260c68b528003002419d83310002014c5ed8bfd024a01d45fc85db023a098400d842d1076302a00dc00117da014c5ed811d17d2090c198833b04c201d45fc83a9024a006c0ae833702be056c0b28175033e07a4016807107a62f8417589c682eb000400d807517f204941988053067604741308bed17b62fa412181650752056c0ba807107a62f84514826915a105d6198833b04c205740af802d01ce22020b2cbed17b62fa41218331067609840ba83d917ea300427e850b008a2f74241845d15d5047600d8001180204940ba807517f20f645fa83a9023901d6092800117fa014c5ed801b18022fb40ba800902ba1414285815f02b60f24214805f17d206840b18bf5074e0124016806f17c212e424a8a5f0bf207540e8807515a1058e1e48149875e0f82092c01b07ce006c0008bfd180a2fb433a805317b605d4004815f075204944b38be9048641f474b8bf50f1a104c3d480b1040e09d2092c175022701241f440758476091c1218c0b13de2fa2029c00100ea01b45fc801b180201a45f0806b17d217540298bed00122ff47fe8ef905ce302c3f68c130f22177c09e823b03b2305a03ac01b000230040ba80090a0a13f45fe8be50ac6154403a8bf507c20fa41d48113023b259c0f281e7008a2f9c5f8915d17b9044e1d4815b180215440ae815f0bf2047401688af031a044a08ecbf518022fb40ba84fd0a1601142568bdd0906302c22e866d1761044e0cf893701ef0c440f5407582ba057c0ad83a7009240cc01681a1029100be05486368037006c1d48001001205d45f683db07ae2ff46028bf50cea167c07b8967005e01140238bdd17ce01d460785b70226047441f87dd0bda302c2e385ff21161a44609411da01a40c482f805107f2081c05741138012000400d83d717ea0f6c602859f075203dc4b3802f02ea01145ee804717ce01d460785b700e606845f68bfd0cea05748aa80a70226302c2e287dd219a20fc22a903103620a2c32086b70df6163434489b48227000400d80f700e61baa07bc3d717ea0f6c6028bed17fa19d45f485cb20fa41cc5ed883d00da196c07b85e111ce407c11d84ab0396018c5f040f780da044a00dc01b000200240ba83e30b72012420984df078d01d612c829722b5006e0008009215a00045f680750036175c14f407580020f745fa8bfd17f22fb40ba80090b5e057c0d085dd03ca079c03a80f70d220474605866d084e25a42cb84df0d620b8431086230f8504763488c17216613441da40f797e22f9c02185ad02ba0ca419b82af181e193c3c287e1076e096422a86fd17b901d60f3800107ba2fd400481e517ce16bc5f88075182e1bec07b87e30e5a014413b820717ba11dc22d40f7808616b48c583b707f21154676407597e2304c3688c0e80a3010c2d6905c80372fe45fe8c0b1ffa2fa2001c62f015900060018125003600040ae832902be056c03a80f71b5201440d081e519ce00d416e8db30cda04746c1824900a601540168c5701be079c66090931abe0e142fc893a823b0684004815d02be0e9c209802d0162014c035820700f6315c39e82472349014600180f700ea006c004800102be342c02c811d034e08ac2fe81e9016200dc6af83f900f61cec39c900d0cb60ecc83285a308aa16a4028411d81ee000c6858059024a00240008ce7006a01ec39c865b02c903de03a8125003600040ae850509fa057c0ad83a912ce0f640b1802d033e04740d580f71b0e32ec1ed81971b1503de1d4896702be0574016819f01ee141427e815b006e01ec39d873d201a1ea491288e707b615b411d856320ca0fe405882070efa09cc13a800519620dfc21e884481ef03dc68341ab833e141427e815b00b2343c65983db1a26065e2b18551029322bc0f5818d062224da08ec3a90036259c08e805900aa313a08ec3310752006c4b3833b04c204940af815d02c600b40cf89ab00ea000400483d90bb6437408e40f782be33740a480f70ef9058e03a800100120f641d4801b12ce049419d833102be014c038806d04c2058c916811d045607a405883f9035600dc03d873b0e72403432d83b320ca065c22a856d08b6072c69341ab993a341c6cb8d5b0b9e421a0cbc03720ca15b42d481cb1a3d058e2ed883a823b058c08e8d87119600dc864416382be33dc6cb8035032d04760af866d023a081c05883f902923c343c6878f100a0bcc221807b085a00dc62a414999ba341c01a8647231504762578cdd0efa341a03ac003024a006c004800106760cc40068023023a01d40b1896700da0f640a4826101ca4234752922d246227243c58c1a82c7006c0928003001a04740298009000230ac018807b0e72196c0b1806b1a16059678688011b65058e19d833118ae03940d58db31096099c89941498036)))) (q (q (ReplayFast.packedGroup 6 0x127a666c539093d330630c8355236932de00f8013022932ce2a0812102f9305e2858fd918252c461b58a7688b3026c30a845890070d5c3b38fb304a2200c0488b10965f1a8c6494b278b7e1aca58ecb1d165e2c9a58ec6a11639035624c81c30b76105203ac0d500e9005600a8c1681ab009400f80d499630c3c0dc81ea85a30dbc16845fb869e14842fd4c57825a315a657c54921b12c7634f8b1c849f093c7944cab868a0a725e2c11710412e361a586f68d2f179434b4ac3862246ea560c36f168d20ee0fc834d0e910a462c390e884371e543a48291043516362c68b8d158618545e2458d8b1a184441d458d8b1a2b02126c3630499035e013802101ad32a626f8158994b0d8c1a04c5b869e316a651c2fd0625328672184be976317d45d84c9d845e17fc2dd863699270d3c6494c9789860542649cc311889324635e84c70dc52ece012801f01b12cbe3518bb29623182c119468f86da1a3a457cb2f115e2c42597c2fd05f22cba14dc27d053532360e783791ff532261be858b0b22195460f42878dde0a1c1a04c878b16164432a4017804a005c05646f98c161a6c37c4c83988a32067f98e0c98ff3f6462241ed833e06840f64c6998d22bf2618c105186131ee1bb8fe698f30a0c1774c7786ee0d6c1cc4c7386ce2d1a435c5d510d531c62fc868a98df0d743834c6d820a1a8c14e4c6b8bb6165a634cae7178d319e2fc83b909be0fa212bc69b04ad318e2248466960b131c79148af85f62c120a1c37b028511668db88af08b131861bb82dc98bb0b0419a83cc98b73fb43e78c5985fa0e2a62bc28307993156182839a8ebf04cc3af4c538b6e4092628c1db04c1313e141834084af069c14d425384ae0c6c1294c4d8ede21e43ec4c4b8c161062624cc210a0e415a623cfed0ee531161a78521020a05b2620c527020a3de261ec7cf18730d9c1c54c3786ae149c3b38fb3186d1a661b78698986f09447f886f6851304ac14447758ece05b2168c1210a820b443ba8178986716c4359439586ea0e52618d003053930b6600871c9857011c02282ac98532d1c613c6bd177930961fe850a97170dd416e421d868e08724e3c1b9138d1b1e1b086af0a621c2a0bbcfaf022e05da2c6c619171516162c685850d8d308e268844d18430ee48104c1f834606841314c1d9e5e3bcc10b8e5281af035c902421fa182087a31cc5bb0c71074e0e9826498371134268852f0772120260bc01301b1304e1a3838c929b25344a7802c981f21b43a34c0b855a16fc15846ff84fe1bfa3bcc1f90ef130261aa8746980b3ebc82a8ba2980314cc315870a97fb22bc10e4bf98bba40aa5facfc107192fc67e08fba84331a4425a90b283172e0c10c41438a92050c0c54bed86da2d1a3bcc6450ef12fa635e8449098e04842514be7a08201f2124c7730eee1d243cf824897cb0ddc7d34be186e229da5eecfd907152f6e35e8449066315041984bd98e3a403a5c1c1a717052f5e09b919c8b1f16242c786548d071c3c316868297ab0d5c7e1493b86ae24ea5e9c27f05d5259e1ab852712cd2b560488ad48007000c1174bd19d5a39841278eb4979f09147714bcd8d620aba5d8c5f10b2d2e0e07f82ac96a717643614aef86ae3f0c575c76f23292b9e3228ba295af03fc0aa4ad587220942568c52308061bda51ec0ff14792a962979078954708041184a9f8e323aea548c34b0de92a0e8538cda94fb1c7475d4a3d812205a2514c1110565282e04889ef836608ca4e5c3031395276e17d8b4693931abc3c649c7821a0ab2384c62b0e1126de0248482936b01a40a849ab8296061a4b4c7190d1512f609c83d30979107627b85070839259e37b8ff304a124ee7d987670a4e094437b80910c1645a249bc4f522a1240609890f691d3184c0fc821a91cf04ac22848cd82ba0a047e248c58a4e0d5c462816c919713640ab484981a62122462cff31f7522be3cb876a911b0ee490147c9831202243e448858bf2183a42ecfd907191ea629787a890b73ec41c6478b8bf21e2a428c3b90831213e7d8817a909b0244128484b866a0c9c157484981a200b2422c109005920ee3098aa28ca314bc1dc865109011de682a83710ef120d67f2913706811fb61b5836714791f6e1b487da8fc33ecc13947db86ce2b520dfc1bf04651f260c3818900d203623e1c049078d06b681881ac8f530ee420a4791837a08ca3c6c3b909be121a3c5c1cf03e51dee22784808edb0804304475b8fae0e2a3a9cfbb01fe1a6c24347418a8205ea396c36b02f51c8e3eb838c8dff0dec1a046eb836609dc1564153822e054a34cc1210a8205e2328c5070829193630891c88c771f2c3cc460f836607d2306c1fd0461180632886530b2d17f62e588cc8ba70d2c90345cf86a61db22d4c05900f9168e2968e988aef17248ba42c38a720b0a08ec5ab023915be06680e68aa314cc8f8450f86be3cf2021c04322a5010602091568a170d4c22c425186ae094209ec06702790966020825889671784259406580ca20d227ec377209112b67b186cd0daa1b4c7aa42418b7609020d5c5bd0355129e1ae91ca8933013c85c447786ee47ca230c5170882155a22cc525241510c62928f09241510be2a384dd0ac910b6292838b1fb2482a213c3570a4e1d9c7d9816d1dc23eea212c36102221abc15843cd839e42ba1ddc6150c19) (ReplayFast.packedGroup 6 0xa941518e1319161674019858f8bda3c4c2d442c780b23c342e083a70b96073415c86f10a1a0cfc28184fb033e0b1c70b86971b6a020439c906321e237e2163c0591e1a1bbc37686cd058d12be2e086f10dda0a940d98e09187e104c31f4339809e006c2e58059039a39742ef8339035e08ec04085cb0dde1bb439c82f320c621046fc80dd0cc217b435e859d05ce387a19cce5d0bbe178437786ed1b7e1b346dc82e7854a2c9a163cb271c250b1633885fc80bf00dc2d4404f803607a46038d1900b2350c6e3804f1bee3c34336878f095e0bcc103807b006e00cc6c88c8505461262027c01b03d2301c6e38d1900be013c03685e1203e39741f484a91b2212ac6ff80370392329a027c1e91b5e013c72e81e1058a37fa027c1e91b5e301c0cf85890bbe37fc1738ca7058a013c6d48069006200cc61a90ab19090b166d78c071b2200dc6d4405f9a32350c378833d0666098462f865f00be17846d741e18dde1b04361848d0572078200dc1f30be6067c2da8c6b058a325400d86f10dde39742cb82c71b0a00dc37783390d8204ec36143399a1a01646df90c921e90b1e163858f06720ccc1768f090bf23be4694458f867a0ccc6ab8d250bf2163c1318c991c2d0b1e377832b06661bb436086c3091a0ae40f085f91dc234a20f0c1e11bf10b162848c95033e301c2da82c717d62fbc19e8333067217642eb82ed182a098c1628c0c858f1bc4377859717de2fac3788b530bf20b1a635c6f10dde0ea46354d2f8db63752166c5c10dde1bb41664d058db63042438c04f10e132b636a8c148b0f1bb43668d691af211cc2c34c9b9df2360264ac1f3033e16d42f98d2f1a0a1bc419e86ef0666165c64a82631aea326612288fa992b163c33f8d8096a70cf41998643048a098c47d45098bd607ca260c6d10dae37ec6f082cd88e61ac2163c6551819006e19c833305d6140c28481f316a63abc2f885d70bb6130400d8ef91c4d006e199833905d60b3400d833d0666098c69b8d0d1b6a0b16162824515b1006e19e833304c6326464a82c7003532661628c9b195a2b641228c9899370b1400d42cd867a0ccc131833905d634bc6828c9b1ac235d4166849d1d113abe0cf833906660bac0f985b516a61bc4377859703e60ea419c833305d617e47578ef91a52389c784c2c512513be619583330dda3b861c987169d5f341464d8d6105ce35fa5a9c6ef16a53a666b086db1b713a261228ad29d071b546df4d698daa1b4c6b44e798cd234dc2f08d4c9cd3177c32f4e5d8de21bbc0cf83a70b82165a702c6d51b45365670287dd1b2912c62588e558db638226edc5771bb51f7e2cf859d1b3911161ff85a50fbe11126f2c35d1bc9394e108905c9ca308447284a8b888218445454e439c86284c30c89f89c87185430989fa9c3b175c2f181ee9c2b14bc884848884ab0da4137838d062a0952343c62f0d0d38461b5853d209d1de606087789c170d543098a8a9c0f1f3c3ea87671f662034701c87b1f7530e617d8c38876f00dc2d283b69c0300dc2e4921c9bfb00d403d4df98baa42426facfa30326217263fcc7f070d37c629484809bdf141c27c84809bd314bc2404de58e221c1a6f1c529099e3ed26efc5270aa640247dd4ddd97aa0ff40bc439986ba1c441cc4dd384e2304a6e6c30d239d372613f83031d1137164318a909b830d6c8a04dbb84e20e222acd04b0ab11c261ae870f0e1118862a5871c8c1318843044db7868a31626d9c54b0e3a09326d8c53909921552352ce0d0d4a46a2659c34f02d91d7e183875e97d315045f449c9822227223c5c3090f15074602d81d098af00d490d4a9986922a6260fc36f1965239e1848c568967042c473442f8a5210ba08ec03f02390cee03884b286530cec000860b065208d2133cc1f04cd36b61af8f5c9b53019c7a9443186a610c2545c5191515363e1a48d8e850f05741434da586d20d9c56c4d9f86aa1bd26cdc35302dd365e3b38d4895330d4c54c4d178326345a6c9c01d002602c26c7cbdd02dd0a0608482809b1714f429c8a749b0f16f41e34d838a7a26ba6bdcff3236535de2138251066a3eb26b9c36b20cd35be00e801301551dc63b885569ad717a42cb47c388261f0a6b3c349209d358e1a9816c9abf0cb419182ae9ab7412c1894d45833e35126accf9707c52a661ab8a988dff056c37f442d86a610b26a9c62d0d8d353e1d685930b121b0c2604d49869205ba6a2c1a304612d3e28b8515169d114e30580008503114c1404d418bba1a1269ec13b17a52da628c851516d134e67d88c129a6b27044e7826b13e934c626484cb14cd34ae26484cb175d349e1b086170e15348e08b8d0a99530c3c0888ca89a27067c689487f910209ac43f4d1f8a16286268ec0a700590a0614091629a3720242324d17831e228a422c0451089344e0d081ea9a1f1d9c28548cf8326233a3e1c5b90f851dc63b881789a1714f48f58178909f0dac4274d078992132c5b24d038d3e471267fc13509b212e267ec06900d62f4a67dc19323cd2d5e28c851716ad33e612382431d5d161e2c3857b0d612f360cf81a5179933de2658a6a97eb0d2c5fa8a90979b16542c18bcc99eb09cc1a58fda99e7266c135899c99e314f40bd4ced9caa085c77d4ce98a7a0dac673c5570ee205ea672c3691e96304c5114ce38a7a0dac8f64cdd9022)) (q (ReplayFast.packedGroup 6 0x3ecc3a98bd48b1f10041ff89668b0f3fcc46345778ece3ecc5ea84631f7513ee1d383ad0a5213ec241850d8d3603fc46244fb874e0eb46f844c187560e9c8ff84170c1612c60488966893b3cec24e8e9c895f015c6fe43d580b600d43a743b38b4217b219fc6af1b910ce61aa86130a321bda173c5b70df642d216fc2df1d1e125c76442df892a124c74842cd8b4e394a163c5290ac50b161cd839306ba1c52155c5a10aed09662968de483f720b41c741bb86ae3f6c463406180c24192094c5cb0cea163a032c245035d018609485a880bf01842149088809f016c78e401b809e006c02f8daa8037067c00d81fb0b7e017c0f181e51b8e34bc6b2405f809e006c0f181e5033e017c2df81fb1ac236bc0328d851cba179c7414065833e006c02f85bf03f607941d783e280bf017c00d81e5033e01940dd82590bd207ec72e859905560b143379192858b3644653803707fe1eaa155c0730bd2440c1f442598376182c032805f009e006c0f181e51ac236bc12c8d36841700dc89741bb8376019402f801b03c6082c2dd8d711a8e09668c284b0841706ec027801b03c6067c74c81fb8de21bbc1d48d6a8377013c00d81e50de21bbc0cf8daf1be60ea42f481fa80cb017c027801b03c6079437886ef033e170c72e8065037636bc6f983a903f716ec2cb41bb803607940f1805f0b8639740cf80650de21bbc0fd85bb037507ee72a8d7080cb01940fd41bb8376165a0fdcd5d1b221b6c6ce40658ada00dc1ff87a520c9017e027801b03c6079437886ef033e301c5f98bfb075217a40328596809f013c02f8bf70036079460385c903c62fcc37786ed03f61b6c6088c19164e1ac41558ef908aa2f7c33090cc83f7006c0f2804f180e078c5f980658b7e341202fc01b03ca013c60381e317e639742f38cac809f006c0f2804f0de21bbc02f85c30ba217346ff8df70d86073c32f405f803607940f1804f1ada016c02f85bf0b8237ec6c886d1006e07ea02fc01b03ca078c0278d6d00b6017c6c8803700ca37ec36881fb9bfe074424681fa80cb00dc00d81e50de21bbc3768b270d6206cc22a807d0e7640341db83b31be60fe431f405f803607940f18d6d0dde1bb472e85e7098237fa027c01b009e39742f3805f0db61b7c36a8ded059a387a02fc01b009e39742f381e30b0e35fa027c5c900b6006c0f1805f1aba0194027907280cb00dc867405f80be006c0f180650416016c70086611df23882105c05b0dde1bb42df919f0e76403435884550cd901962e487e500ca38620f0c2ab04810196246801b00ca327c70286ef0bce0ba43654065891a1bbc03283d51b45017e00d81e300be1b6c6ae405f8036078c02d8037219e017a0e8c6ef07a9017e2e490730db6013e3308c9a8037006c027805f1a02082c68481e11a1a096441f900d03a109662cf85771a21074602f804f17d6082c684801b03c234340e88d150b6a348412c814d18e907861628d150b6a34840f086cd1a49078637781e0858b0ea4378850d067e140c27d819f0da6349434b85bf0589082e02f801b009e082c6868503074e067c2e084fb0de2143419f86971a4a16d43668d208417017c5f5801b1a02082c02742c58db23482105cd110b6a34842ce91850aed059612080e880bf082c41e865b0036017c5f7804f0b6a304436686d9182a300c0b282b905be431c5f141658dde05947f78bfb22b23032105c01b00be2fbc02785cb041616d45428c10841719d45ff41e18bca12a4360405f803616d402782c70cb620f402f801b05ce0ce4162878f05e6016410585cb0de21bb43ef85ed0cc207843668c3f095e38220f0c04f058e196c41e805f0b9617b4330805900360b9c19c8865058a1e3c179820b0fd637e424681e10bfa1b142ef83011b2a090461d45fd8de21bb40438c43095f08ac31c41e18de219540f08e16867301642da8d510d9a0ce40f08d5685cf013c02f8059003639742da82e706723542173c01b009e0b1c3c782f30cb620f402f85b50fd637e4246805904160b1402782e7009e006c18084af0d8a16743668dda85cf0b9c2bb859d187e090470442e79b960904617405f858e196c41e878f05e6013c2e5801b0dde1bb402f8b5305ce39742e083a70de2143419f850309f6067c2fe859d1b72379c34b86d31c3d2d4e2da8059233e367436c8d8c8cdb167c840405f858e196c41e804f0b96006c0cf85b500be0e9c2e08e5d0bfa16741eb8db88bfb17f42f686751cf117f6378850d067e140c27d8dab1baa1a5c838405f803616d4163865b107a1e3c179804f0fbe172c2f6805f1a6619d46c442c780361bbc37682e70036013c16385fd0cda2104179805f00b2006c02782c70bfa21041798f0d035e08ec5a990d3193e051c03d803318f92d4e6cc86f11cd2368a336c7df00b23c342e581cd057206bc11d85ed0cc22d4c3668c35006e06bc13785a90e7640343369080986b1bbc6d18fef1b312d4e06e8e128cdb1bb4351869f16f20c2c59645fd8b9601640e682b90dde16d46a886cd0db2355c69f86c302ca0ce469b45b58dde1bb417342c7809e006c378850d0dde0cfc28184fb0dda067c1d385c1058e17f434b8d570d9a16d22fece5d00b21bbc3768d37067216d61738d50867316743668d570bbe353478c8d3a81b301b406c42c780b2013c2e5801b1e1a0ce46e88675058e) (q (ReplayFast.packedGroup 6 0x322e64a86a1191532ee0678260995b3c2c797820f1cad03de0d0819f01ed329e0d181a506b635142298340920f241c3508984994318d41b18d44993f345c8cc400386b600640d1819f004e000c6a24c9b85ee30f64018c3c99330dac45a48d5831a220a460c8c10d422352427c53d0a862e8a189c84f0625325648486a312e5322e34f8902990b10f47514c81836a07aa63ec6af22c92fde2ed8842941f073c7a849bd9c8626e44de8611137d174626585d0934f269c21d89a4867b283c21d8a0084cf006c19e8bf7045e19f4133401d803a004c056439986ee0e6263ac12105f21af41b78fbe97b7131c5ed489b913605e23dac52907721ed426d8507090531ae13f83030561317e1b4826b182d18261be9048840b08143044c5186fa033c0c14c4b9f6241525fdc26b10dd2ec62d8901096a714e4480499981223f524c6c34b21420e323b8c1110ee105d60fe8174930307f4811817584c23f8c0ba822e92f703fc3b38bd492e32d4c20346f58ece3ecc5ea8fcb0de9257e4af816c92cb3ebc82a49298d420bf46e242298a4204144b24223844608a41a04061806e0182488c089008a008a0ecc1d90bfe1a9c31f49018a2a1552172cbd505ca094247dc12d026e0ea2467c1911a15022e02487c3078e16f438540238046022a466c0231a4d211601188449173008c48048498046212241ac0231069099e01182668d93008c36441d98046076230fc0230c3d18060118600821f008c08743df80460f7a30ec0230c39185e0118616912f008c8aa48258046426a352c0232115179e01190528b2f008c2cb402d804600b22efc4490b87147c35245bb8046344c5d845b580b237f22ccc01b19c1161e41d87ce880b008c11a82310112409a1d6c02306f207f413f8fc7119a057c1948c2b005a33f462843ab866a0c9c15643a98046028468e4175804616ec364400d804605d400642d382b20b4c0a84009919e002452a43a7860645b2011c89707520e9c01184df07c1008e01183490bce263428d83ad11720eac2da8ce30b3202d4416876717fe05ba1d6c587075a263426e85de875b0eac20289990b0e008c1d6851b0756166441687671f4603fc4128349106e1f5c61c8897122224a417e91f70716033c1b488fa875b161c0ad83ab080a13241d686ed0a623f4c2a48980875b0ea41d687ab12f5164e3eb8589869230e22c3c5e7131a146c4b883ab004616242c985c30d82166441688370ece1f5c2c38349187224a44bcc37b02660c0c8c143ab989626342ef84c309ba135c0118979031a22e43df83ab12522fec4cc82fb1a05312e0c980229887033c8fb42c38d760b0a4a2c5490311008e011894498830d5c0b845fd816a17f261fc311229d093e736824f1e8530ee1ba8ffa986b0d6c8e945fd99f22f422e1c4cb0b8515ce3ec84c91c5500a67158338804717f42f385730e2a225c073802300520d748e98c7b01bd16662cc8554985f02c40744bf7867a2fda60cc3071fd5305606780e68b0f161c4bc4c1186b631ea0c4c0cf0311303664085fa980f0dac6e94c03816a2ffe04880e497f724a435e898097ef006c1184bf3a3de142a5f7c353042a05ba22cc35308b10cae00d833d065608c25f5c1170b012f8e28d83491c212f7e665875696a71fc441847f78fee154a593d04b07152bbe687882c950b10ec2ab447d887a0fb423e49718752152409a91fd1a9d25be29086a31fa11c161b1862d0e092596622895f9f0a11a24adc27d1941253e11e84be929710f48d749498a621c3c31691d0915718b430648a78e1e208a432cfc1119120f61b082b0904b0e9c1d686af0a621222168c27d05f21af416847eb861a0e6a3efc34b21610d461a88fd71c191eae2a48cfe8f4b09dc287478f887620923b8c1b305651a5e26f8114875714b437683ab075a056c34b475384fa310224ec49d1e651d3e1bb80b28d970cbc11745618a5a15142b046978a8e1442336c37d23e518e61078e588b1f3c5c23345879222041465945818a7a0dbc3b8418986fa06222bbc4e10ad1157e2c38bd489f735ec28544c1860634f2231c19b033a1d22202c4fb080a157c4b8858f09821bcc57789710b02164c23186b11da1157e26085df198a33242af8ed489f715dc26d84fa8b970df40c34577931a101626085270b9610142bb83a7105a1d9c7d98251118e024462544058b1e18e441687671f66094420288c68c73130429385cb8aae166629b853d0a7214ec1d483ad115633fc4b245778982149c2e5858f074e20b42bb894909be16622c7c4c10b1d17f61d483a7244d172e2ab85370b95174634f8dde8b970ea41d685570f7a14f44a58cff114d169e07f8bd48b1f0e9c75f44c18982163c2ef83a70b4e172c4b88cbf1d8a32ec2afc55f0aba3f4a2e5c5df0b1e136c4c645a78de616042c984550d620e9c34f8ec08b1f177c26185270b1e169c41684d90b95163e2fe83a70ece09440488fb3118e182c20c895a8983177c2c786390ba21304293866d105a3ecc46383a70ece0944048860b0832137c4a4466d898615542e5853b09a2257a2e8c5df09b617444a444c192e2253c29784c08c7315dc2fec82d0bce177c26c85df0986149c4c685cb8b9615522f3c4e10bbf0e9c1d483e08ba314ac26045cb8a7614e44b245c3899225ba2dac4cb12f1169e1ab87671f662b4412845998ece) (ReplayFast.packedGroup 6 0x24448681ed0b1624f20f6c90d0122035c0f68369045a02a44b98916845b224429382fd1b1d07b62c588f48043000c46c894103da0c8c1b28021049608fa010c1a3033e08bc048860b0c5a18bc01089730cb107b63058001034606940cf828d047e18bc0f6802101ae149411688f511da259c4018091105a08bc1af890d1a0236c444e91f311d508b6159822d01d107b630581a503460004146823f0c5e07b411e889083db06940d18001051a07b4472423f847e2204137888e851b1bb4652423f833e00bc1af890d047e09bc4c788a1115908fe0cf88f51142283c46e423d86d20d2430581a1033e1b9c46381bb10da21dc17a839112ea2f54486828d052612fc11e823f1de219f4777402181ae0064010802b004e2554472894d06d225cc2e941ed913e22441a585230bf21bdc0f688790c6f0bd43ad42b38c1600047f281a1196a336c122867d0c7d000e15980031281162e2938c4d04a1000e46c81a11876230419580030dda0d6c2c5802e8b23068461d80038006321a2c5c67d19b50ace46c819f1126230c2c588ab193225cc1a4819f07161f3c40182b28b17224c46185910b1606840d186570c6e0de432a82628c6f1b0417d8cfd069218dc65082b3856623c445946378b22160c0d1819f123e0244119822f06c618da48fccfd06920e2c3e787671b1e245c2898bcc922f0064010802b004e363c32c851b12991b0667e81a3033e24841b18ca11a260c3c11789170d82264232bc19f0346224c46181a10de6200c01780d70ee60c8c1af8261121a02d44508a0f19fa195a456ca0f123d22861a48c9a805f16442c181a3033e08bc0178d448caf2284678891c8977064c4c141c981ee250412581c909764794164c52d049f151c270856284970d9407b88930b22162c45688c30cae25f44b9834907161f3c12788f71d6a32e40d08ead06f60d941258bd10e9205fc74682c91249093e1b283230346067c1278ca1045e02444a88938915b224c07b81c912fa22b41bc897306ca255c29983490e3a0e2c3e78767179b008401591d909c203a40a28a3d02a1255e4be897312ae0d9419181a3033e19642168091045e2362456c5910b1619540d08021004e037c47b85fd8bfa22b24c8c0910cb125f607b894092e70bd4689495184de19644a8493991ca19662928d8e848f19147a141c99272224c191865912e6230c2c8858b0cae3d0c2ca837b0d863d1c0d08f29033e3c1c71e803503923a840bf824692e703dc2c18595193e14b43838d13061e1adc26e85689273224c07b86591272230c2bb8c9e848f068412388f69273250447b826f132119662c8858b0342067c7598eab1d7638c401a92231dca039c12f86589213064c4c4490385ee09f465548fd8c5a3512455c363115523061ba8ca6915b397c73182451cc122961a48df4913f0da447b487d90fa222c0c88882913310fc5f146b1869214940b644bb831a22d2159c0d7130908de34d893881af08dc06b84bb061e0bd48628c8b06920acc4b98bf106ca0dac8f988ac85670d241598909188a2cbc3b38319234d0ace1a48bf119060d941b591f3113d035e2c1859501ae1acc25d82370d620acc4ca8899114a231407f8de31182320c48648c185fa240a452c23701ae151435a8c8a9133149c1a4819f07162fc40dd8d8f0f9e085440188c08d830bf417d88fc8567265415986b186ca0dac8f988b48567149c2c185950d660d241c68bf50f9e322c3b38cba81af265406b81a1046e1b041918d3d23e6331425d819f0565035e11b86c1064647cc1af80d70d820d7c00c802723b214ac61742b38a4e0d241c682b317e918fe0d181a5199e33441a044bb846e135c2a2858b0b2a18fc3df81350d8612ec27b909e8c7f063411b83490b22160c2ca88b312fa149c8ec90c50a5622b4358872b0d3e21dc1c888990c7e1a340d2819f0bf605c444f80ff19d522664528019004e2f3444c80b10c32026c72d4bcd8346067c7d28233113e02442fd4a0f8342067c8d8497586be25d24bec18d10f9114e2298d4492f70c04507487f990e098a159c69b0f9e25ec15940d781ae21fa4bac1a5033e1ed6157850d055908de11b897c8d8306940cf8bcc846f16542c586c1132a1ed411b818d0f7e22d23dac1a1034a067c17a82fd05da340c48642378a4e068c0cf87b511b225d43b38fb304a2231c3ec80910c1608dc486497586921f3c464838b116a0da447b857911251ed61a488930f6a1f3c464838b116a0da42bc88f68f6b1d9c7d98bd504a2142c39580ff0122255c3da897492fb16542c586c1069206940cf8d0d132a25f44928d0f0a4e0d9c35e85891b1e06ec5f887cf0d361a843b3890d17aa03fc15a835f11b2085c7544d0d9a1a343e17d89249a1b06344ca897d116a249435e8d0512ea342629484dd213d08de1af82369a0b147c34f84c71b89340e1918bcd855a04445e64d018a320644432c34b05fa21943ec4cffa01236c267ec36706d2331446188dc99f314645484ce184d60e1a5f8cbf107152f6e0908bda9993132c48048f18a7a146c1c58d8f0f9a02447d788f0998b0dac1b388a0997f14642aa4cbb97aa24e607f8de291e305ec468c0b501c9230e0d081a306fa32ea45ec51917e9093e12788bd11c209c4478424f849e230c13788d0849f09ac1368938848f190c1278247048a39aa64ac1f920d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc47618e2f03ce3af40f281231d51013e22d8ee8807b00f472540319c5e017c76d86f1009e017c76d80611d5207a475e8cd3009a019c74881e51d6201640cc80f507ba3b5c0cf80ff19ae33541d0811d1cca01a448880231c96020c046803101022f9c435813f0e761ce4246848f0e9a196c88082b9057e0aec0a28745030211c47cb83f9013a0d4c0fc8320823b0184754805f1db607947588eb90f120b5a033c05f1db60f740308ea903d2045c0ab406180be3b6c378805f1db60f7476b805b079200d40338eb100c23a4416f807d0e761ce4818906322860f2c2e68ee3023a39942148ed2823b097475c8213059a021a030c0671d620684027805b00c20fe401a804d01ea01bc0168c5701061cec39c873d0e9a40c43a888051da60474732842908460314221856d1d7209b482e411d8342244475c90eb1c950186032804f00be3b6c1ec8ec903563b9c03081e71d7901862d5803518ae0a540d4405f823a3ac47698061023a3ac402f8ec916823ae208ec1d90772020439c865b035e08ec08e804f009a019c75482a309323ae47db8e97022a32dc80c8e6483b3013c0d58ee70db23b5c23a8f970253019c754406180c23aa208ec50900c217ac0fa40619d72017c764804f19a617040f18ebd00c23b8c08e8e4b00621d8c04386c90db63b9c0d591610d2a088c317825b01b9047676486570b92013c2e988bf010d018632b805b009e11d47698f1922f2166c72587c3010d017e769805f1dc619a42e283d71dae013c04086df0db20bcc75e8ee71dd22104153847f0c8217b437d859b010d017e1eb8ed7009e018423f805e80c30f5c76b805f00c23af475c8ed3009e013466985bd03560fe408e80870d92104c208840f0d26392c19d8e9100ae3c444438ea90c5e458208ec59b0cde078c754803504220b343c09031108e20fc30d85750bd901960338eb0809f013c75c405f8db23b9a027c5ad1cfe38bc019804f00be3b247178eb100b23b6c76981290b3601ec04387390cb601940d78ee3047617841d9405f9c5e013c75885ad1db639fc0198ed31ffa04a4771859d0b363b9c04382251dd1013e08e80870b5a3b6c02f8ea91cfe078c75e804f00c23b22027c5c904f2013a08ec05f1d5216b476d811d1dc6078c75e86db1dd20894773411d8b5a3b6c73f803300be3aa476986030ca9018636f83d71dad017e02f8e650b5a3b6c73f803f00c216847588e2f05fe021c2dc82ab107e40c481f8827023a392c1038ee708261f0c0ec864b1dc50aae76d85ff1d920aac76945ff80c23ac476d866b0bd209741d9c5ff0cbd0bfe71780611d623b6c01f81a70ce20b343c2903105e620fc1d984af0b8a3a44771923502cd017e717805f1d52018475885ad1db639fc01f805522923c4417f873b05e6392c0439031108216e420987c3104e04741038ee703b219ae77185c50cd60eca17fc05f1d5239fc01f82ff05990e7616682110739017e73f805f006638ba02fce2f0b5a3b6c83d8eb100be195676483d703c6195476b405fa2921ce4831805f1da516b634e85ad1d52130c0f481588b5b16b434ec3dd1dad16b60338eb10986079c0ac40679d72018671786c11db6019c76185ad00b23b4c34e80610efa3b8c1fc83ff040e3a9404346c180ce3b0c2d686c080cf00d40338edb0b421a92033c0670de30f6476442ff8f0a0bcc8a440679c5e3b4c01a86f10baa019c7fe8ee30b6a175c39d87392062196c16681cb05fe021a378cedb0b4238bc360c0350d4b04a4769469d8b6a42144a9464b8cd6192a32bc6df1dad195636f8ebc8c7f140427f9057147a3082234c521020a11a2312c5190d42218c3ec45d388ea1f0a2c8c15d112e0ca22c5c37903fa098481186ef0de20cac35286291fe9139e1bc81fd04c2076c376836309ce225c0ae8c4e89cf0d8c376837903fa0ca47bb898089770d24826445385fa06921c1c34b0ee63ebc7d987cd10562e341c686730aad088e00d82228703134c63e433f86de2f6a18ac10512dd0ace1368778847b09b411e429386c20cfa133c6250ed9086e1a6821a84930db4124424b832233a211fc19119c508f61aa88e883db0c3c4e341c986d2138c27384370ae21ffc18a8722834b2c9c2aa41a392ca20aa017c283025a42ba015c3630c6a383a001c8d90006008611e81a48007072400188d9005e00ac1ad822d0042220c06b8193111500ae6a2862f0346067c1178019004e02b4015822d0043230c0108c9e8057006401588f70d3a0dd413388c0805f072400188d9047e00bc0f68591110107b60f6822c847f06840d1832306b621fc11641ed991207b2116c8e10326035c47641c98006236407b81c9045a25020d2c36308a60692116c26f0976035c0c681a502b622c20e4c8d9000607242c181a10b2a08b411e897d07020e0c0c989851a261b9c1878309121a1acc483891d1fbe3cb413e894f10d908f61b188fc845b236400185770393072444941ed90fa235406b88a2839303dc0e48c9f03da38dc01041ed83da3514017860b000206920f6c3630e2d072607b815b03da1c5c0d2c1a3034a072414641ed81ee08b41b181ec845b03dc47e81ed8e32008606b8940800723640d181a500060d6c6a2860b00020084316824b051900861ad8d450c16068c0cf822f0122259c4ca4003800623640d1819f004235141198fa506c6) (ReplayFast.packedGroup 6 0x502271c3a507461554271882b062e1f1a284c51919fe1f62273c6351fc211fc8b344e3874a0e8c0d2831d227d12c61d283a1199a402c5a944af887e25aa255c33d131511be1d283a108dd128e5ea85272251128629687110ac908de7d9876717aa08dc7dd449f821e00b41e28482891f02a431a89ee88eb1abc7f0447182421a6482284a088df0afc237444b831a0cfa221caed024d0e66137834b087a112a19ec33d0a8e1ad41cc844305920cf2235c4d523b2116e16c8568889719144344443873e0e944cb89770a3e0ec4139869f0986131c439897f101604d41d6846a84531a8c11443f98d8a0602155c3b905561a6c3288def0c1612c482b43b385f633d21ccc3f912860cf41cc84c708ee25fa1ccc3b312860cf41cc8996881b1fc420643f9867a151c35a8976867b0cf445b433b8a3e131c19d433d87f20cf427084131285108e2ad80d687f3225419e84e10ad214b48ec897f0e1a264c2b1896b07f20dac2118349088625642d188db180e1f343e78faf0ece20240bc86990c7e045c493897702ae0c0c18a890e88870d241cf83a507420e8c21e8525198e3b347638ebf0f8e0f643e68ecf0dbe0e2a211c423031a250a211c33d09c2104e3888568881f0d2c46444058d3e2fd219ec4e1067a10142b48713128510164cb84e1080a45bc28085370dce0e941d185270f8e21b4463860b0f521cac4bb440587f21b9c1d283a30a4e0d5c3e3886d12b219344c9433d87f20cf21efc7c7181d0cf64cb833d0a4e06341a586e7074a0e8c3e387cd10da232436e8a90867b265c19e83de88030fcc08743df87be43144bf43f98a8625aa1efc3b312ed0ede30888c687670e7c1d2869f0a3e119440588731f750ec61cf83a507531a7c28f906f04e50cf61d483a50a820e8435e849f10260ec419e82be87631b9c4cb43a9924e15041d283a107460cf44cb86e70eae204c250849f022e0e8c1d286e70f8a21dc3ab87cf07520d2c1b58a910da206341c543a989c20ea21d6c0ff02a10ea64a1830702ad0cf6293899686770e7c1d283a30dce1a7c392881c8643152479542ff83fa0c9414182311fc6011c01642df84de2f8a16bc27f10790afe1d183a50ead0aee5ee8168855714bc4628fbb01fe21dc56a910a854714b4385429f868e36ea14ac379060a43f213cc4cb14d9096e09991f7029e031c065810e845b21740b742259b2e20b2111c2711131000e00184e68427000c2c8420f80062442105c00311f5078600183ac83b3000c20241cb80060ea20e4c003119906be00188448353000c45c41a1800621220cfc0030c3d06660018600821f000c087419780060f7a09fc0030c3904a600186168247000c44b40f78006215a06bc0030bcd02ae0018596805b000c01640278222137c010c7a90a0e308200cc5f903dd000e07b81290246065c001801901d2224a00cc0d700420d2400c8027012202ac68982f501ce02d41648d8f0716138c3e68faf02f622d2001c197027e04a40cf893d06ae000c04882510ede21e47ef8fbb0e8e243434d892f061e28a2001c003061e344a001c93d0b0616540cf88ff0d661a8475b8ea71c92083c0014197928204a409181a1033e07ac4c482f51126146c3468d8e83031af4011413f81ee220c6898309122a0c3c47f827d05ea14b407391d9016a24cc3dd824f114504a607b894102460dfc449812901ae064c64f89851186344c1878527045a241c17a87df04d6000a094c18d116a0b24484412381ee250464c889f1186224a08ec5470acd03c630980f081e710fc32280c10392092a078c43f0a32214a05dc4df1f11027630881ba80d714647158e0c80cf0bf43ef40658a322632030c37d0519017e0db860c80a314cc385404f80e2407a020c0ed00ba1c82018c05d010a1ca2011ceb9009e3ac471780311d8600dc020884105e64524732806b00460f8c1f485e900c101060118edb0082019404380511dae013c75880231db600c476187dd1dc6178c71780370b3e17b42e48ec900e63b4c02f807b0e7640348348e4b00ce039c0118edb00623b0c7698e2f006e017c03d873b201a417c80f84d5067a19f4774406780e6178c12e81670112407c8fe80de80cb014476b804f1d62008c76d80311d861f7477185e31c5e00dc2cf86710bda172476480731da6082c3f1874300c301ec02fc057203e12ac7484051804600c4711404f80463b6c71780311d8600dc2cf86a4808319d4769403d8df60492011ce2f007a3ac4094802303d23af2011c03d1d6201640188ec3006e432401e8eb100b200c476180370c8e013c754803d1d6201640188ec3006e008c76483db1dae03c47698ee7008215b42d281cb00a2021a020c0311d86419402083ff080239fc04381e11c95008e01e8eb100b200c4761803720ee00f47589101057604f411d8833009e3aa46fc8f8b0046021c1098ee312a63ae2011c05900623b0c01b81990b4a0edc83280230e7616a2028c23b007a3ac41098bcf1d71008e1f6853f1d22067c0188ec3073e335422483b10a3a207440a84a3008239fc028804b0e4e020c05d80231cc9014622580f3053d013e032803d80623b0c717803703ce3af475c81e51d5200f439d900d2062065c16680510c9e11540438207009e3b9a01ec05f1cfe00c47618e2f006e3ae40f28ea9034245242578e651d22244401e8ed280bf)) (q (ReplayFast.packedGroup 6 0x1d0e1b58db68e7b280c21d89fa8e6714f4673472989962b72393c1b31f491c9685f8b130d3e2c32391c53b14091c8627b916a8de327d450b827314111bbe4d489a304e626b2364c4cb14111b0626589a887eb146428a8a0681b31bb42a4844d195e0c8435385110bca1b0c06b814307ea03621e1c3c31bd11a962658b848cd30c3c0d991e0827304e4334469d89962d6a34ac62d1fc51a4e141828c8cfb132c52246758a2a145c52844bd89b212f2335c18f0c8626ba334c12f0059195e1e983e08cab27f421d8a048c9f13648ee802c8c9714ec21d91b8872f08bc11985af072d191e036802c8c8711dc31dc19313e918ce0d98fd504661bec42544db8772136c1f0440186322cba010c8510f5200846b784008c3f132c55a422d869208b21c2cfe1115616fc0fe815b06fa0a341c286950332099c05542b7824e0adc008461d8c8a42ea30dc8370fae328a30bc6330c4602aa306c645190917fe13e82f9165d179e1a7816e8b5b13848b744f386d213ca2d4c5190aae40248d945a589be0aaa2cec7671aed165e1b38b448b231bbc7bb404186d629d2003c007008100c6003803085cb001c17243bb800e0eea008c0070021163e00387208b07001c39345679f5e41545bd4465875e119228fc62f10a113ce1b38ad289c70da457d44b1984e008a078c35501e112be29d8ba080cf1a8403341a186fa18240c3812b03410bfe0cf82fe8957150c32280c120aa1ccc64244a38f9e1622238c35f036609fc3da444383fa32341608643016a3212206c747201233221dec26f06d2413a079c26f01e50ec602e80b7062f1d9c7d98316874b41547d783a38f9a20ac436838b073f32fc36e8cf886770bec0d2431d86d609ac69c85d2862f001c1ab852717aa05bc32680ed00721d2a16bcaef08c1003e1de91f8801702446c740078956160c00384b10016250c4bb83b1132e0cec2f3890f0956146c1cf83a51992163c271882d01fe0bd417d8809124e0b5c2324007800e056c18b86ed0a62003c4ac840d12fe1524226851107e20c7426190c318361eac2f280d6863b110c18b800b12860d2419d84ab0a360e941d1913f063a1552206c443062e002c4a18349067612ac28d83a5074613246d8913f063b138c41b831d05f6159a007c4ab0b06003a1d0d04b1871003e18b800b1286001c19d84ab0a360e841d1800f0d8e243c17e84e3099225fc4b5843b205202d48fa43178016250c1a4833b0956146c1d283a3132e1b9c18b8959081a110e2c184aa862f265c25585830dce0cec255851b074a0e8c89f84c3062d10363e3833d8eca20ac436825115a2155a18bc3570dce0cec255851b074a0e8c3e384a30eca21b407f82511f761bdc048869b0c162a92003c007116d0afe2c988368017001c45b847712fe164419d84ab0a360e7c1d283a10746132428f913e800f001c255853d0676146c1d283a3132e1b9c1ab84a309e61f1415f859d01fe1dbc43b882d098605bc7dd86f70aae0244568869b10f6182c4ac8aa512ed001e18b847109a60cec255851b000e332c2ce400788e2001c4118531062e12ac29e833b121e002c07f888d12b2003c8e8900f12860d8c17e88db06d610b2007c33b0956182c20685ad1325002e411890f069e14c419d84ab0a360e7c1d283a302da1d943b387c70f9e0c746d38c8f18b211fc6378942800f12bc1bf831708e2165c255853d0676146c19e871d000e065c2ab8959087625aa003c36b08e2115418b848d067612ac28d800f0016001c415882d106e3ebc3b387d71f4205b462c8c390886041a257c31708e2165c26184ab0a7a0cec255851b12861c3c4c984af0aae20b43b3816d01fe0c440ac44af895e12aa2cbc531069e0e044874471896212ac19d851b08e112c62d484aa862f0c5c2ff84b085af1a6c16b44b18956169419d8943096225fa238c59d0676165a18bc4ab067617fc18b893506920dac23888f1111111c617d82fd12320a4c48243178bfe12ac29e84c9067611c428d859d063a0c5c6d888370acf1f5c2b3460189be05522b3c33b1286249c62c85668bff12ac29e833b12fe1324238846f124d159e149890e88df0d748a0433b8956064c4a186010956146c1cf83a106ee47cc4bf859109920cec36289270d7a17fc237433b895618041bb91f312fe132444a896b0b220cec1ae851b23ee310c16580b511f21c3c4c986450acd0cee300837706760d6430084ab0a360e941d18997121e1b9c8f98fdf0b22451219dc60106ee12ac28d83a50746265c37391f312fe1644264833b0f8a11bc4bb88770d7a3f7c7dd8927121e1a6c6e446018956063c45b45918b2212aa2ffcdeb1b420f5c6de440d8956146c1cf83a30c1618b446d809b0a1610343b544a3874a0e8c25145e7874a08a22f1c349031a04842a0889a8bc306341b58d8e8ba7063482a45c18c7646da2dcc345187116b61cf83a30a2e11044b88460882f0ee46f784168b53132c4bb45a5899216922c8c5390b211696265896c8b1f0e7c1d285150b1e24022cec3a5074614f489f4597873e0e8428f45958a761e3a2c8c53b12c5160e29d896a8aeb10fc2a9456787420e8c21c843f0fed1596259855b0352060a2adc0cb018e00b228fccbd19860f5c6654471874a0e84238451d86fa06840c144b192ee14e41cf83a50a2a332425884e3105a1b4468d41418196) (q (ReplayFast.packedGroup 6 0x324066802c8037006c0b5433d86ae145c19e45bf8c8a09b407842a586a6026c30a82a489db026c1f6843b0d423302152c441054a1e648db42a58a2e20343e584ec85231c3c1ae87050c5a252411885bf054a0a4434148898876298a443c43b14c9221630c8bca910714ec5594881a0aa2c6243fc50b01362ff243ec1171bb921ee19782dc8c2f295c21f8a4e85e303045c042ef942e46cc4e042cb8a761fec42942858fbe155a0dfc629037d075617782f1066a0a0c14281d703aa067c16541c18246185c11a8233040220940e080aa8adb15b484b486b8a1626ea434c09b1381218e29d885290bb022422b48578a960b12133c43d04cd0c760c6831c81e7064407945e386de178a20bc52f082d0b7e0c682de90a7145c542484b86be4632424c4c516a5050e1b581428d2b0d8c34a4847804e2832422c1fd058120fe1bc897a907b064c4784833869230f2413c36b11351e0e1ab8e06807f00fc3c1481d86d6233a0f0c35f03c120561b1862d0e15204e1b4836b145d200e28c8802900b03048be480386960692148c2910d6d1ffe1b48ae88fef146c1a481a48fc71f8c5aa843b16bd1f8e21f844116991f7e29d8a648f770da43dd47dd8a7629823aec61100c900463ae80108fb30dc419d47c18a162a6a3ddc26b0c320192335c82d0ece19aa3d5c2f503c5192e1b4864a8cd7142c540464b84d6304a133c6450c2a099a2ffc34717f50f4613990090c950ca60918fd48597048c11a426784da19da0edcac70c222b220b5c1fd03b5009e0138c3502d500ee000803b065105ae165816b0d861954013866b08ee360c28d83d10aad05ae335802702d60b2c4a48477142e277462382668b3b17e417f43f5939e26bc0608a0483c73ecc0f142cb804e0fd43f5802707ea19ac1ad82cb141227742ff89e687eb009c0b584770e1e19ac6c183f50d9216723a7cfaf04cf099c4e745fd895a3e022d0c3570a7a10322cec55507a3273c4158faf04cf281482a89ae83c73da42ce416b804e0d6c0b587bb004e0d6c0b582cb0cd6081c1cd85fd202e078c0f38e311d563b7476585a107a905ae0b5802707a20d6c13343d18622009a133c39306ee036a0b5c7c1004e19ac2a5874f0a36360c06e82670f561c547f083d10d92155441687670622453c048816b01fe1f1626c815887a30ee41e845fd81ba17f44e747c18f8219ac4e78a15140a26bc25589fc8f8311dc01347bba262036a380c62f18e11a0e1ad862d0d0607a411842b58b6e0ad217fc31103e5076e0ed82ff001a0d02252c7010c4612923d5c62f214500ee305803a85ff0a140ee82fe8f4f1a8c535478f89ea43b23a5c33501fa20922bfc5d90f8113462bf8ff887a313441e8416782ce07ca375c1b30c430eac7ea44eb8bca122a047c1ff011d0f4606b83d10be60f9224fc33504020bbc35f80aa880f07bc70e902a87ef1dcc7d787671f6620ac70143ef87de08ca1c0c1b310963f52013c02713e90cee060873284eb132c5b541ada2fa03044f541a383460e3a051c5310701009e19d8027014619ac26c86ea804f028c013866b067608ec2038ebb0cc20a2c10381b30bf209d47558edd0f4e16840d6433b804e028c2a586210e3206cc455402789b2028c24f874b0c5e009c33584eb0e96028c335854b0e32354c19d86c907ee04ec181815687ef360c28d83f68677354c335833a8e97152c335849f01461c74375ced90d921b0e0888c2287ef0fdc2aa433ba3fa0cea275c6c91db1127e203874d01450cee6d286c90675101e335854b0e3a1d8c76a433b8a3628144f383490a760cea1fbc8370fae0fda200c35f0dd50fde2c489e685ab17942ec83e682870d9c51f40d989d63322059c5330391028e335851b0146274c4f5834f016627b422684d1028620ac4168faf0ece1fbc7d98cb302de03fc0488c2313d20fb421d8fdf13e60d8c298848524060ebc203860b201e03644d18fe30e950366298836309a2152c0ad81350e3a1a5406c41438a760e3c54289f113d21e240cb89f2816714ec3dd8c44814719ac4ee8345014602cc41b87d705fa23244d740b38a36100450289dd0146152c29d866b071e2a1405981430f1e27f20a1c9ad13f6284c17e836b0c5e002c42840b38cd614ec54287891a022692051c9dd140a1004268844d0cd6152c0ad854901461bb41b185310a221e3c059882d106e1d9c3eb8fa30b72050c07f808d090a04d43d590c307ee1a9c2f282010d860b540aa40b38a620d8c0ad853b0a3619ac1c78a8513f218b409a80b2814727745028401089a146c33580a3105620b441b90130ece1f5c7d185b9028603fc05a8c230f560f2421a87c513f510d629d83ed087610d2051c53b09a21134335838f150a1f1450989fb0c5e14bc61188510216028c3d583d3093d1f163c489fc880319ac20089dd0f8a20b43b38c4514111f1629d866b19922822200c9ff13aa31143b387cf221a10046db47bb8ece20b466447b59fbe2ee2059c0b301b21c2a3c7c24d032e1c723c4cc1b0a1a308a0a1c14313cd1df65b58c4516290e1619791f281670d8c1be838511561a543be80b28f0b2cb46228bb880c307f403047818bf224b23bec04721391de650489dd1906285a3b6c04d02a11d8e3b1843f087627e23b1ca01088227da3adcfb30ddd1d3618788848e97271482a89ea8e8b0f9c1f085b3078d) (ReplayFast.packedGroup 6 0xfce0678c51078704c409583878396038a190c36117b10bde17b834913b60374639827106fe0c843e68afd03f22e8c3228387061e1c747b043878e3a03745d18b29168e191413e8e1b097d0bde1a4807723ee050409980c705ee0c0c28742f7a3ee02d417b82fd16510bde138832105ee1f32190c86f15f90bde138879d15fa2e8c1b4861c80ef01dc53b42b789be0ee48fc421b862a42a40dd419b8d8a12c45a341698832106c1e283f3005901de0c6884f06d609c40b48c130f9a3ebc0bd817900ba1f3c3b382b7091a0d244c380a3176a14840b6816f01fe03b408180930b061d8409382b906d609c460987cd1f5e05ec0bc805d05f601da0b4c84f056e086c1b5837f012a0d245948169168e066c190416986d609c413e82f7070e1f3c3b38169188a03fc6118bb4864304ec46c42b784360dac138832918261f347d7817b02f202d408b8bbd0d3223645a3429d83ba448a0cdc0b50335086e0c6832115f9085e35583c2841b040415b41698f5e1d9c0b6816905320a742748217041a086a0cdc19b02f50e160bc819b9f5e1f346e9407786d60c3c6968e851c72066c076803300ed0ca62a0854317390c861598ba2863718c405941c19652070453b426986061c9c0d9840104d207fc46e429b8316090c57e8b29031a2e8c2e987730ece1ac445980ff0122188214bcb291aa62ed20ebc60f04021aa42dd41c1828209fc18181c103ae0a5a12bcbe9208a307a122cc4b1185090e145831b115e062c04a829b048507de3d781f70e91090e3ed8a7715fa18b41b18b4706522ed42988815174603a404880a5013e06a412184d3064213ac65742438a62205434d8b4704fa14941a2862d177a309c12b82430eca217c0b886e301fe325a121c53f07da404c3db82cf048a090c21c83c90f01095e13e834510de128c3e687cf097e1ebc0fbc1f704ad0ca62e0854f01222ef41c2823485371f6c1a2862d02e6063432c88c301221f3c11987670f5e069c6228b47176a0a6c298869b10290c6e04a818b06360ca20eac36303a90ca6145836314ee075632e84f5102a0dec8fe8133061210c40ea91fb22450c6e0c68173068a2bf417e88c30f9a3ebc2e98ba283172b140c5831b07322d1c17d83288733305453b432986d60ca218dc0950f16062e57e831b07322ca41b48ac504d62d1c17d809b0a4a0d840fc8347061e34b42ff87cd0f9e12fc3b3879504f6062a1cccac506362d1c17b8369051607e41358399031a29dc04d8525068a17045da884b0bfd22de087815090972d1c13e87cd0f9e12fc3b3817101fe128c39bc1350559128e61386c51aa90c6e2518ac516520c0c18d8a77028204cc8fb858d818e143e46e814e86370c6c5d144a3958a0da413588b7031a29dc8fe8bbd0136047c5da84318612096a1ccc8af08610ca60c6842c812b02545c742ad89a60542084c30f06520424425422d813e04e40ab419d8a4a08b20cdc3490336067448d8749094507061848363036609fc28782ad0d5204240e04095812a2dca0ddc34f18d905d61a785fb0d4630c208fc5fb1f0a0c5204ac095023e2f245e38175037629dc123cc51019e04ac098812301c106ee1a5864d10f21f5c43b839106d608745a3818d116616e404881bb165108760e788e7108a0c2439b417597922f1c57e83991745047e04a863d0b1a2f1c38d8ac504e23cfa04cc43d1f3d02565e3821d048e1c7404a8a7718a20df4067812b026205d204ac5250692261c1b5818d109e336471888db168e0bec6c788270132025408c811f00ed236e00186930612073c39bc0cd01923204016424795fa09bc38e8ba301ba091a2e0c3ab200617ea12bc36304ad153e35e8b050e6e0eaa194c1fd06510eae08288da843b08745e3431b831a30942e9421d974617045628525087a0fb413886150136153c205818d0fea1f5c3cd821d063629dc62183ab168d23863eb829f85fa0a7a2e0c43d07da2bf456283470c2a149404d85c108150b8617e82e080ef160c03b48dd8212043401648db8d46240a334c11715ad0ca6334832891b30c2462e462183660c3c31048d584e210c2467c2fb08592336197832d061e36b2462c2fb0bc5230e464838b06d228aa460c449098e08a2008c011020d22fe0cd819d097d1dfe07f877e87bf11241ef48b9837a00b237ac8090629143629f91de87570bec14f418b831605c21c0c3570de906ee4f783810c160bd40dd438183663f541c0850d075522de17e84308b0f0da417b827d0b0e22822a7c5250c2a026c285854f129522d617b85e2916714946a4469383fa0de434943ef9c9e0fa219ac6411dbd0ad61f78335056922c607682e48c4b1af431248ad887e00a2198c36f0d7a0cc2451c50b156522861a3836919c10fee43683fb10e5095e11882570e15227e298860b0df63e7c1d784888fb310ec3ec489d84061a0a44dca930c962b6244cca250c9628ba44bc853174122567d9834b19f21bdc0d2869b0c160bd43d24893941a0fe61fc89e691230fe451f488f8d8a0604599488d8d121a14316871891170cb421344af8a7212ba443c36b14b505d6811812306c63fdc0ba46718c2a09c4338487f9ab60e3a1e0c3c10bee0f923e5c589151906e60dc81f48f3314ec5b14705905a218a338c347182e0c6c43f46538ce2021a0e9c65303a51a0e1bc908e850b145c443828482d7)))) (q (q (ReplayFast.packedGroup 6 0xda40e08135083e06f408684c3029e0bd43fb853b1106317c5c0427382720da40c982730c5605a436384e90d8a34ac01184bb0a721af4147826b152512ee0c98369157e2e84135853b051d09ce09c81930a360da427484bb1a56156c29c8337051e20b41358fb3159209cc55c455b86d22afc5e18baf080b09ac20244bb83260dfc2a587190976153e26f8ed88977130c15584ba89d3070405380e8897713245e144b38876154a100c62f0d0e38a43458201221d12c60c98d66893f064c1474465836620ca0dec35f038247cc05281bd0d9510e65d48645179504e6054835f0c5e04e221bc35f06fe152c3178e29040210dc32f85d712d110de38c8686883f07040868401826a0542156c9cf055a27721f8c6bd1a090ab615684010326009c506851b07e218b46d8882d0ece282c6a44419887e0ef2200c19307ff0da41bf83ff0e4634d414743ff8992132c50680a314110fc6013836907620fc41378a1487e3009c5068539051d0ec62648a0c864314cc31a832087330d843578c2d10450bbe34d8464855b064c50b851b06d20ab4423853905dd0ab61bf8d35142e0d2c28d837f06d20e3445e87cf0faa1a6c7d9880d1b620ab450642ef9b62132415dc89510590ab637882ef022211342698eed13f90a6e2a58a9e81e319140784299887e280a14bc1e310590a3e28d84ba843f149c373834d0136087c8d9886d10ee12fc1c8828e852309f41b6883b083d082e10584510395087e30c809b043e46ca122c12d18f1090e1b5818d1e961f343e78faf02f60ec40bc4217963a3d920efc02b065e0d8c1c941d7814a1e420e9c6ed00063f1c0668212835f136432b419b82e2060e07f814e82eb0cbc181813b0502130424f81df104905860ab82a702a104e61198235037a0cbc0ff81a9030e060c27f80cb11ba1d2a04ac62d0e4e0c3c0eb87a480ef04dc0968122808714c435388148017010c03b80a90c6a002c61f8b728087002c021809518c22dca04ac04300ee304404a4043801601dc0218b73171602ce387839b10f60a42021c0b300ee0254021830d01af3e9c466839a808701dc53b8043013e02445c7852515822f1c5a3836316520d3c13e82f902ea2ed429880d71746213c8e98afd0802037406091c30c1a2ef43fc84d30ece07dc0b88c6501fe26d406f40d780ee2ca417c809104fa05d45da834f014a027c5c78525178e182c5d1894b0fde1fd43dc876f18ea05c45de80ff02720ab2021c07701ae010c61f40d7861a18cc1cd404380ee0d8c8e98b4716520be413e807715fa2ca41a7860b171e14945e382071746213c20083ed018210f425584370ff21ebc3f781bb12963e7c0b08043053102ce03b800b06c645045b9400b80ee3edc03b800b01660dfc04a862d171e2d1c1238ba30a4a090c17d8b29052e354c06b809f014a06bc0cd81c1a3ea0a042ad419b968e1b14613819b177906be0d484f709ea061c0c2832d0196156c0d780fc833701dc3168087171e0fb41b1881501161a6c648885f0a1a36841ff8dd881af27bc03b400b81660dfc03b8363001602a431a8fe314ee2d1c5d18afd05f6066c1a48244801702cc3f6837f00ee025453b8b8f03362d1c292829b05f6002c34a40b381ae01dc05980a90c6a24dc32e40b380ee035c0b9837f188602cc5c740d786920dfc03b836301ae02a431a8fe314ee066c57e8ba3048a0bf44f78b288317174c137885a81af2e3c0c5837f0536035a0c5c21d00ed035e1bf807714aa02ce12181c080ef2b14059817300ee035c1b0818b18021a6c31586c70e122ed45b98169168e0bec10b87d10e6232440e98bbc842f01dc0c5870916e62d1c17d85ff07322bf2059c18b016601dc384819b96e6063453b40b381ae0d8405981690336074e14091f323ea0cb40f6855a8167035c1b08077031618ac3638bb50a421c245b9853318021aa43568a771622074c5a382fb0b12363c3e680911f5e106c5d1884f07e20c740bd80b315fa02d40cc8d4104c9074e03b818b0e122dcc53b878b15fa0c745d1418b81ae062c03b817d8e1e1faa0b4d1f702660504181858c81af2b1459480771586035c21c8077031618ac07380e9018e032c053810f083206a42598151029e0c9419689ab180211cc3c740d796e610e40b48077031605f4457834d0fda2d1c53b88c5031a2ef46b984d3089a1f3442782171f5e05ec05a81d301ca024415d80ff1dda1a9c06b8199040905f60be8afc82d310e403b816902660504228818b083314c420c41c39b2602c408789b682d305f403b84390a622bf40c5862b0612073c473920903d605a42fa801303851146141810b08a105f65b98a7705fa06340be88a0887301dc5618b2916e610e45a38bb50d1a170221ccb29087212c46218afc896310e45b98a77176a2bf40c682fd0d4623046498bbd04f604ec18483cc89470634460443980ee10e4099865d031618ac3c7849906123ef41ee81f488732f841a68b7314ee2ed4135818d05fa31fa0c5cb7303162e3a20cc62b02d10af61358afc82d3072c0b4417d980a1f3203bcbc700ee05f4124c35d23a505f603b835d0622450463d839306ca2b1453b8afd168e09b40fc835301ba10045d1884f1e62352c060875504920af40be440195ce2bf2157c52104fe44ec15780ff0d36257a17bc4df0ca101de5b98bc7158a0dfc04a82f700ee) (ReplayFast.packedGroup 6 0x8fc0608ba68ae30fc42b2826f01e60dc429e851b069222941c687cd0f9e3ebc3b3817b1f42352405b80bd01da00e405184cb00232574008456584de0dc42adc53d051d147e20f83f10a3e156c26580a316cd156e28d837122fa03045af451f87e2147c20f455983462d8a28fc51b0a3e068c051869c8a3f2d8c278d055087e17ba20fc10d07e2107c5388a47082e297a20fc10d07e2107c5268a7906d209bc28f84f1082e293c3ae8a6289e3130c137836909e2113445280ff1841147e2a5871f09b23b6225dc0a913dd107e08683f1084229e405184f1083e09bc1b484170692293c1c684410ab1107e20f83690146083425d8a6909961f7424f44bb814612ec278c4cb082e297225dc20d06d212263ef828e88430434526420d841a09bc1358a20841b29241368a188207292421f8a42817f043467d8a0d004e26c42a58a7c81730d2428d836b0a7a132c6648103047e0694685882d017e02e417d8767041a05ba207c36b0a3614f42658cc9047e1fdc685882d00ba0bec3b3844687e30464565439f82b203fc43e815685df03fc278429786be0a5c65f41038a360dac29e882b105a3ebc3b38fa102f63e8c6a48103020200c208cc10d0a3e0464177810d145e0e7c186853508ca0f7e2698838873f14f41ab840d15e90e0e2a58dcc8233043425d810d05de28bc08c8383098614f41a5840d06d60e8c7d78fa115ea044408b862687070bbc1a5853d06d60e8c7d78fa102f6103428c86e70aaa20b43b3846305c90466177811907061ca421086c315b613ec3a68a7e8707237c08682ef145e14f428c8555105a1d9c7d9835702de05b47dd872b0d362b741c1835f1b922b341b78d0b05ca45f21c1cadd01fe02441ab851914fe13ec1ef8ada86730d7c1b5853d0a3215543fb87ab1059046608682ef145e14f428c811911de2b841b5834b074610347d78fa102f60b943b3876f0f9e20b443c839f081d0b9602e88b102d9046608682ef145e14f428c83390986132c1f8836b06960e0c0bc817b1516045c57a811102320c0c3004119855601741a58acf11c630e408c87cf0ece0b921f8c72908420d5c3c48a8b15b50ce629e85190aaa20b47d9833907e20dac44a43f1876e1cac4638fbb15b62b74305869b05ed0ce629e85190aaa20b47d983390ece1bcc1f888bb069608fc40e816f00ba021418b42ef821a1224177851f831e28ba20cc8dd02b10bbe5178b0105de1324265841915e60a4c23242ef85de146c18680d70a7a1554416876710563ebc1868a8106a605b407f84f106de2b64283c13b029d13c6186817909d3045c0a74489821a122425dc18f0326289a244c489160210642648afa8833028c20c4489821a122451744b180720042244c51b15ca14f42aa882d0ece08fc05a89cf17fe3522223c3531b36024c106c16d00720832210c4c915bd107e2a583208833132c57a441589b201e471f43f195c614643978ae1067229fa1efc3b910a21be470a42ef8a6a119209cc3f522f900a629c8a81160200a457a410d821a04e45658be515c9066e136861c827304e40cd82ef07be304454343df96322cac2df8b2d05770d7463d419b827204340cd8c111629066e09c82ef08ee31840cd8a87164a2c6459682bb162d066e1ef82ef18c204e45438b2d06a614646308b2d06ee039c0748c7b018e029c192856503362bac58f419b8622039c07480c70122029c0d4819a87d7032c07343df82722772177c139021a2c52014c4c5005109ce21d85d082cf15c42788754827304341f88be5027103c65d08bc1157e03c45e1413982d22ccc2a58b6303da1b145b886bd02721c745bb80dd04e504e60b48b3303da2dc435e84c90d8a2d8c3cc851b0a960bbc21d8b5902722a6c0b38b6b0732137c38c8f8c82cf0d4c59986bd07be18ac0b343df88921c645bc8e250e560f7c436842119b90bbe59986bd0992146c2a58553105620b43f788091f660bbc5b5811108322d641f68dd91efe1d5c38c8447113e1b1a177c4c90a3611243958b7906c2376428683eb07da2d64315853318020bbc20a441987321c647bf4167861e17e40b380e687e304345f289f487a31af44f342ad901a1fcc7d4855283ab19145b1416782ce1a120e0c52f0f520ee442885070efe12220cbc0a90a3d04360cb810d1595065e0cb810d1632105c59541bd85f60fc20cbc10d055a064c0cb8b19038209ac54381bd162e218c0ea88370b262c1a0dec193165a2c5c1e88863163e20dc3eb84310b122c1a0cbcfb71632065c543853b06d209ac24f84c91649065e7db8b19037a2cb40cb8a870a760da4135849f09962c7a0decb19150e09ac0de44178a760d240c9851b0831070629d851b06d212c421d8b16837b14ec1a481930a360da424f838d117a130c3e787830d361d9c0b78b1f0122105a086c2ad037a064c0b48da508ca04d420f81c109860434578814f0a760bd43fb44658d8a008c56c86bd15f506f60de82ac857713242ca42738c8a3e6a0dec1bd02d2146c0c981ed0d8a008c1398bc1168a16243ea880d071e2e82139c19306d214e426486bd051e09bc5a441bd82d209cc0de41ed838247cc196832303d906f60c981bd0d8a008c25d8c5f09d202540c986c50046146c1b484650a72132435e8db105762d2a232cbc3168a0bec23244e9957e1af454944bb97121af459b41bd8326)) (q (ReplayFast.packedGroup 6 0xfc40eb8065017e0c342a591cf061a035c1b8830d052e0e042858ac6870314f428b87650ece3ebc41681790aaa045c178c4c302ad0a5e28b87d90a7a118441687671145075e03280bf061a0fc4086854b239e0c3406b8a2508b229e205fc297031e019407180bf07e20a5c03289fd0d861c240eb42ef84322ae20ebc51b0d92075a0efc4cb1771075e1b8917d0182107c2d089fe817f019414b83f1017e0e0c0eb851b1726068c5c041d7861a077c051851b03ae2edc26583710a7a45f42aa80c102062aba0ebc0a30a36068c0eb81a306e214f42aa8ab3020720b43b3882b1f5e0d4c177816c817f0a5c1f880bf0a3627e40d189f6817f0fc414b82f10d86146c1c083710a7a0e64081817b017e285a1ccc1a314090bc614b810d07e2028c28d82f109960e065db81a313fd0ce68be80c117510bc61b88138852f019408689af01c70c3407141e3884e20b2071c4d901c505d6532864514f1038e3e280e901ce0256107815680cb038c00483f1021a01940ba80950e9a064428b87d918be2ab204ac19306d2025453987bb143e078c4318a5e812b317c04a8a1e82eb04340718a47031e038c1f88065021a291c28b87d916b90196071806500120fc40868a5316a214f41b88191069205d45c38567074505d60ba8095154105d618e8b7a81c7038c0ba83f100120a5c3a681910a2e1f6462f8ab2852f038c0ba83f100ca0024178874d052e115428d834903220fc41b8853d06723ebc0bd8fa120aa0d245bf8947153a0b947ec864a86731f3432583a3154d0a5e14b83f085e3028c14bc51b0d4a06441b882f122f905d6071818f00ca05d40518b5701c600245ac83f10e9a0a5c3ec84fb15290a5e3ec80a316c1092e1ab853d22fa342c2aa87fb05c905d6071818f00ca0fc40ba80e284330d5c2064175969e09d40ba40e38842064c08683f10012019421080e304321d3412541e386be0d2c41688370c6e078a125c7bb14490866032810d14b508063fb82f5052d038e53d8193014619d407182010c5a0da4125420186d21014265826b182e2942071c0a30cea0da43ef8555106e1f5c44c862d043102fe1ab83f680cb02fc032800907e2038c5068201067206441c0839909860aaa1ccc51b03220dc429e855b22fa200c13580c105ea0a5c5564381973e0c740cb8abc8673283428d819106e214f419c834b07020e9418b43818322123c31784ba86730dc45d68b9f09962012100c54b141a0e647db81910a360ffc19c831681c72dc405fc065031e02fc032800907e2152c071871904020e0421b811109a6272a21bc437091d107e0608a0284030d7c10088468703146c1c086c30a360d241b8853d097a05ec82a8fa1083e1f3c265876712ba0b945cc44bd86920dc429e8faf0f9a192c1d184cb156d0e06247844d0a5e134c1a4853d047e155435c80c1105a09ac1c08ab0891f0dc429e851b051e08fc2aa826b018220b455887e11555038e2a583990a36038c04a84378672075a20fc64b0f950ce682a8faf0f9a192c2658ab881c708fc05a833907fe02a407143ff8a7a155441b87d70c9608fc19dc0c115650ce601383fe83af132c5cd41bf811200b205fc06500120fc419c86c3017d05d61b882de817f152c38c8281017e0cec1af862f1c5202a40eb88250d0e06fc0ba90d509790cee5b5853d153210345bc40bf96d62da426580be86730dc42a5839916d6145426582dfa2fa099e0608b62835b146c1b8853d22fa155468580c1105a2d84495876715320b9205fc3710359019600483f1021a29d452681930d86099c52682df067610dc67b80bf06d20ce4202826b00ca182c10c44058996287219dc0bf06d20cec317824a86770da419c828f04d6289219cc0bf06d214ec52e8a1b080a298a16fc02719e633943ad87ce84d30d548f4840c84cf29340c98a4d0a360da431586c704971f7c10cca6d19920d242658837034a1f5c17d889904d228fa106c3af2009040e0608a0081e7110430b40bf8a321454535401190da21dc7d7839102f219a45ea400987e2043405f8011032600240c78a48801300240c78a4680130024079818f098619f408891ac81e7063c52591e91486040c2df85d11bbe2864522869b061e1dc2004c0a30012063c33e4009831e47a428d854b1486040c3228553105620c48098855061e03cc0048267190a286405a80e1014a136411640f3861e0d84079848f041903ce33b86790c1617ac02884d907ce055c7b782191e9100460088bc107e2107c008824b04de03cc1b8853d05be146c1a488a5071a1f343e78faf0ece05ec7d08d49016e02f40768039062e1154083875912c2163a18bc4cb172d0b7e2b2824b96da146c0d18b5c80230fc420f851f062e004416f8ba70692146c1b8853d20aa03043b98faf04961d9c21d8fa301fe0e8c19c8c2317210ce62658bb685bf0dc429e851b051e08fc13580c1174a0ce4557401186e214f4079826f0aca146c1a482df114a0e3422087cd0f9e3ebc3b3817b1f42352405b80bd01da00e407f84cb020e00443ac858f1846251a18bc3f106e214f418b8b750a320d5c2068b670f121f8c19d8b5e862f14f41f883170a36068c5b0835709962a2c5ad878916990c5e1f883710a7a13c428d8d0b22fa155402e80b7105a3ecc5b0892b103e0c5a28fc41f07e2147c2b8858d0996028c5db458d8a36) (q (ReplayFast.packedGroup 6 0x4a46988337105a3ecc0bc832f14f505e6145800700ca123408681291a620cdc41b87d7023205f43258a4d0516001c032848d021a04a46988337105a1d9c28d817d1ac603fc1b0882b102214e40bc811714da46ac35e9141147d05f61458007021a2892094c28b000e0194264828b0252146c0038065066e20b43b38d6301fe04641b88d0b022e05e441b87d70c960b7a0bcc30d029d04a6145800700ca1234017811906e2146c19d917c820f0a2c003806502320dc428d8d0b024245f40608a8c81a721b443b8faf0722034a02ec17b02f2017407681070eb2163c48981211261034e0bc80b99f5e1b9c0bd88bf05c9024e187827f039e239c5eb8cb1005a032410182c0800f32a4003408582b2053c2618d22807313a46854031942e27f432a85a88023076c554400781a6001c0088a24805f132430f4011800e0044264823b005e2ae446b80b8805f001c0ef8011800e00441b0802f069214f428d8555106e1f5c46482f5105a1d9c7d18d49007208fc042882b1f5e3e8407680ff022e017415f8031091a0a5c5494031824e1d8446b8582805f001c8e68a9a800f00bc06980070a36004401881c90986034c0188d31050208f4360809306c218ac13d8533180205f435480cd0332072c1028685083604a42ed857e8393034c0e48093047a362c2aa80c5905a1d9c2858a5a8127050c51f88cf14b500c60188a4c805f034c003827901260dfc069800700220d84376854b0e3a031451f827f06060de41cc8c6b02be302c354823d005e077466c8834805f09fc1818bd706f20bb4017911103e200b211ec36106061bb41cc8506818b0d9c53c82710911024e00380d3239a2932003c00706a6024c0628011047a0dac504883d05f61e2c1cf423d8a3614f42aa823f105a02d43b3850b02fa2e12062c093000e0044265836b06a6146c29e83610aaa08fc0d28d0b105a02d417a81170ece358c28580ff05f60314207848d047a0a5e13f837918d60e9c14e82ea847b05f459b40c5847a248a049c011000e00c413a851b006214f42aa882d0ece072419e403186c20c341ca4007800e08ec1458031176e146c1b5853d04e2374c11188a50f9a1f3c7d787671f4205ec6cd805d01da025c0498107018a1d443ac4031800e00c4265851b06d60d1c29e823f034a342c05a811705f608f45a4403186d614f413884cb093d001e003803084d3342c1b78b3c806347345b540078996001c8e68b76800f146c29e85551056204414b91cd000e00c4599830305862dc2080c43f16c500c629e851b0aaa0dbc1344007a39a08ec246800700620d941ab8b32806314f428d8555105a1d9c8be8d0b00ba24fc22340078a3614f42aa882d0ece358c0808d9b0126025c1b7917d1a1624fc02e800700621ce421f8414852f14f428d8555105620441878297141a0cfc16189e6852f0c3c14b89e706f20d5a14bc51b0a7a155441687671ac603fc1b78d0b022e0e0a134c82b1f5e14f40bd80b50a3620b43b3821997fe366a008c0d3002209a450e80d314460c6c10c426980220a5a0efd1cd066100460ef801101a60a6c1348a6d0fc220b43ef890084d3473414d81df01a609a214dc1df01a629ea0efc01103be473428d83530a7a155441687671f661bdc5f7829a83bf146c00881df0a7a15541a9882b1f5e08fc7d080b5022e0e8411e8b4a83bf47345bc40118022034c13c401183be0d4c8e686c904ea0dac29e84c3107a0bd400886dd1f750d5e0e784c0849714f42aa882d0dce0d5c206846304950b0e13f883f05860f3214bc53d052d0e7e2658b3c872b1c3c1ca439984fe2f5c0af88dc870314f43ef415f82be2272069cc150701034606880d308310e061c0827f02660c0c5eb91f701a2143a1c1c4d902a90e061be91f311250cf63e08b588663132c54b4269943209a452242c3822e0b0a197ca6d18122892051c60b01450c6e29d8a1a85df099454442d781ce03a406681ca84f715ec2be831a84e71dd441641c986c218ac60085330d5a1aa40cc82050d0a17c40e4426586a6146c0b6423d860231720ebc5f30bee02aa0e0c7670a3609446cd89be82fb0d843158c010d5a1aa40cc820504ca1a142ee812882a707f41af921081af285421f8a04817f1a640908faf10561ef46d884e50a9a0cc2051c69b0381019608680a301ae02fc051806506b20434186817d141a3e9c5e18d8b065a0d9453a84270ee605ec081c0b501cd02fe051810d017e035e0c78a74817f0fc40868065014629d42a580bf061a0e6c38a88471f4e0cbc0158bc1171212ac5d040bf821a028c53a80bf178214f416b8abe817f04341f88065014629d45c4830d06e214f405f851b01ae2aec5df81030aaa130c1cf40d78a36068c55680bf0a360c341b8853d06b2040c06b85550986132c41c8bac817f054c55d851b017d054e1b8853d0a36040c2aa89c91a55035e1a981f906e21b9c40f886d10ea21dc25f8797072209ec11e8b8302d902fe0d18aac814701941f8810d017e035c051818f061a04341ef817d0fbe29ec536827314c9028e0c78383061a0d64051839b119a0e4a051c0a314f2289453684cb0549035e03280bf061a145c1f8810d01ae075c1b8817d0fb214f45d48357067a10347d78b9b02f2134c0888152852f0bbc56441e38bf20f9a0ebc30d06b205f47d3832d14f629940f1886281af) (ReplayFast.packedGroup 6 0x3c20c0c10d128a2c920bec1930b71047e01484310252047a0bcc0fd15b1059e135849e8253152409a84d3089a12e486184eb1835047e1f582b6823712fc1888d7c81e3064c0c040d995ca11dc57d40d785762b9206acbcb082e2ea205ecba1082e2f0205bc27110fd028e6228767105a132c06c8228805f09c430d838e805300bc0148a08805f00a40518007005e1d9c41687230d92240201cc00713b900be62289dc8053028c60a810d0a360d3c01c865d026614dc014830701e2130c2aa882d0ece060c0b640298072197429b91fd182a00a40518af515722dac1358369005d00e660a8029014600e423b837f021a0d3c57a8ab9175e2cf408f827d016e02d405e882b1a560cda05ecb3d06da07e45cd879d097e066c3738bb718c22ee205bc3c3222500e65b5810d15ea2ae459e826b1972161a017cd2b051d00a60518515182a0434622834f0ece1f3c4168029005e02dc23b84af199100be424810d0a2a046c27180d50716197409982f50a6e0bc42aa4029814630540868c450ece20b44248515000e00e423b84af0aaa155c017846f017a00a2017c477021a145406b8c61005d035e23b8bc1087e0c5a01cc10d188a1d9c3e78c830a2a035c08d803916f1046e8fe810d0b72226a06bc10d188a1d9c41688490f9e320c1a78515095e155426180d709c60e2c06a82f50266055a06bc03916dd03562dc8ad30c962a3a051c11b1412046c051851b01ae18ec23b8a0d0a721124094810d020a170c0b3846f0e7a03520b3c63b08ee283408681670a72035421d805d13c5059e02e89e08253046c31d8477141a112406b800713ba04142e18a170236092431d40fd899203f208dc11b032604a45b58477175d04a60c9811b0146047e2468b8516d62ae46958b9b0b2a0aec5dc411b8146146c0c980b70236047c23b84af157e2e245d0860508761d9c4168d2b0aa5047e23b80071649035626280d48237046c0828449098a170c23b84af0dea20b42a9811f088210ec5d38c611751047e5c08b95087e31845c9411b982a043205bc00716b22a6c58a86050f322d8c3b3843b105a09d42a940a38a36064c05b80a301ae27b423b83b081af13143218a0c814702dc50480a3016e001c06b863b08ee283422489dd020a170c50b40d78e1218ea051c0b7141202dc06b863b08ee283429c80a281af02dc31d80d708ee283429c8553105a202412483150219046618382c4816f02dc1f9810d08ee001c15d8029017a041e0178baf177234ac59e80fd85f21892017c1051a5600bc5a28bc300d70be4852402f820a11242e1805d169500a6014802f00d503c60998fbc80d72ae45cd8bb70b7e2ee2017c02907e6043423b8105005e47dc23b80f1098a11242e1806a81e303c455f406b816a11dc257843917962ea4564843f055a09b43d08253038a1d7a017c10501ba0d3c03584c5005e03c6078826d178101ae0358bcb0bbe2f02035c4af01fa170c0358449087e2e8207ec43916962ea4564836d04fa10fc0fc826d0aa620ac6a584be81ab154c37a882c80530fcc57a80fd08ee0fcc0868007005202f406a402988ee2bec57f8af1087e00a207ec3f3021a11dc2378af501ab2bec02e8ad8817b197418384f50a0203a405385f901aa07d205bc3f3016e04340c98ae5017a2dac8fe8193020a2de45b880d3898a177a05ec10d069e064c5b58b7916662a6c3738e0d06da09f464a40b787e6064c01c405d84fa0be410d4039821a0d3c01c862b00ba19748fe8141026613fc49b878f0122072c1d7828301fa03fc68381710ed2202c5b58c6316e1017601c810d15ca0d3c5b58b33153604141b6827d03f201745b891f30646300434d827505f206ec32487b309de1ff4234405d81d2024408f4039821a00e432e91f723fa140405a8ae50f322d8c5b58b7715362dc421f81050c8a09b426284490aa60ab441688590ece202433b85fb08ce182c048820c807304341a78ae5007247d48f980b506ca1e645b18b3316ee2a6c21f827d0c8a09b40fc816680732b9406e8799069e2d8c5b58b3316ee2a6c5b8836d04fa10fc32281f9098a154c4158dcf097d001e1458007021a305405b4007800e00e402e80b98326293205bc00700ba18ea051ca05138228544568a1680bb0d64145830d016e017405191cd0b3a03a442e80e6816f424c086405d80ba14d401c8a790516473408c826d00ca00e424686c5147e1af479b843f14c9028e01c89ae80bb0a2c02e91cd021901765128039831e001e05b828b000e043402e80390a3604a403281191b6220b441b87671f661f5c32580b91496347c1aa88c71b3e028c52040b985160c341ac800700ca043402e80390a3636c44168fa7111629ea05bc03902f901761458007021a00e4094829300ca123444840398516001c03284c90a360a2c00380650a72155441b87d7105a1d9c08c83711a16046c415917d017a02dc01c805d02521154069837105162a6405c816d02de234c25840d38c9606b201cc28b000e01942648038812f034c7dd40398a360a2c1868129000e04641b8811100710176145800700ca146c264828b025205e4149800702320dc422a80650a7212348be85551a1602dc415882d106e04847d787670fae041c32582ef1b36025c02e410782520a4c08341798252152c453830d084a0cb416241298516001c032848d021a))))) (q (q (q (ReplayFast.packedGroup 6 0x39c042c09502b101ae0178085062206ec03540d38a7a063c139855480d701ac29e802f0622034c28d825b04a6063c2aa8c8304d220b408b87670b4e053a12dc06b0a7a034c0038b2d06aa096a035c02f0622034c0428021000e28ec0dd851b004229ec5368a3f020a01aa12dc18f081a2c7a129c18f01462ee2069c02f1586034a111c18f0145034e0698253005e0d748a0834d0a36063c29e8555105a1d9c0b780910146088c59e425381a600bc0038b1f06ba094c8a08b0684a70d4c28a818f0a7a1554416876702de0244111c36f11a245f2069c02f010a034c18381bb8276232a069c0070042146c51d8a6d147e0be413e8a7903761ecc406819114c902160108007010a146c11180d304b62eb453391d50a7a094a12dc51b0a7229b40c785550a1220b43b3878481a7028c0c780d314e6475443b83910d1a17ea069c0a3031e04140698a7a84470d4c111825b163d088e51b853d031e088a12dc5391476063c2068b2c810b00bc1ae808504b6450428d853d031e155441587b701462ebc63a8b3c84b70214017835d22820084536802114ea017451f4085805e0d740108007147614f428d818f0aaa20b43b3826501fe0214183825a810b424c1f883710109096e003818f164a02fc5834253831e1cba124c13b1f79080e29c8202847b0da451642239646103458d420d8e6a0a7a101c4c908a5060626f815082fb184c5ca40c591122962017c17d018a00bc10640c5805e03140be820302fa00bc0c041c796f22dac6418b148303001c58a812981462daa080c37115c903160be802f041a00bc4fa802f16ee00bc0808129005e00848f4817d0a36031405a80070e66155c1b8882d15362b943b380c9019a366c3be810f038d05f60c78129804200bc526411982ae1a5c0a7402f805e146c0c9853d018a02d41b5817b1f5e1f346b987730ece3e8c11f84c305ea03fc0ac402f805e07140108193000e077c04d8a5a805f0084017811918ce064c094412d825a1142062c02101ce05f467d80c50a7a19540c089c0818b1f7c28d899b134e03120bec0e713ea08f4111802101ce33ec003824913ba05f46808a168493001c4ee80a3141108f601080e7135d088e07389f501ce08a44e08a05004233ec1118a14845300844d7421f96121f641f8420d867a08165ac82cb16c5080e0fa85a516f107d626f83b907de14bc315842305ed07c628b87d883bf146c6a487670f9e20b40ed8285110e36da0edca3110c628ca062c0c50aad07261a4883c8337146c6d840fd8772308c1f083d3021d00be0108a7901fa07140cd851b004200bc53241c78122137c62441c5804228920d6c4c916350696431838f14ad066e0108118832314ec2ba413f8a7612ca07ec02101f904a60518a6c8233001c51d40fd832202e207cc0910bcd03c608a815d01f102de20e9020805304cc144402181fa03c44e08a0d08ee008432a87230301008601480f101fa2834269844d0a9204d425c90db0bca11dc4fa800713ba270450282fd016e285409486bf027e008207ec11901e203f432a411981e2270407881190a36066c1bb8539000e27742b982dd142d066e29c80fd01e2060628d89fd0c762fca0bec62b0041047e0038a8681fb03c44e080f100520464003811f0e12277450b80fd13ce04cc18384df02ad047e003802901e2047c08c402189be008208fc51b13ba18ec08f81678a12285a08fc9f50a72059c2648db113ce047c41681330cba273c3b384510a3a14046cd83c5012215420a0c86913f904660be83770a9604640a080f113cd05f60a0848d01e200a42a5817d13ce04cc8fb871d1d26137c76c8495092e3b2c01185e5108505f6078863a82cf146c6d888370fae05f44fa414181e2123415c83f90c760ddc1888856816f146c0c980b6823f0da40b340f18052060c0c0819b034a066c0c080f1023e00a40c181ad23ee310c0a08133095e031c271810f04b6054417a84c30326200a0d6cb35151e064c27d419b830203c408f8029000e071c08681c90a7214640ed81ad038a066c5b141db966e07145ac41c9838e043407881930a11071e0c080f1023e001c62181ad8a7214645838b39166e066e21d85728303066c078811f0052060c0038181157e2e242768ba0833703c460a80fd0219046e0fc821e81e300a40c180f10236066c0d2cb45038a2dc20cdc11f0052060c08d851b01e20d240cd91f71886050409984af018e138c087825b02a20bd426181930349066e0038b3516062a3c2cb82fd032610b208dc0f1023e00a408d819b035a07145a58b3715262b642648c61054a2d220e2c30704b506b601480f1023610c4599419b98862d2c15d8b32823714e4078811f0052064c08d91f71886050409980c7021e096c0a882f509861fdc19b83690cd61ffa08dc51b166e2a4c5778db081e303c4014818302362f0c15d8b70830747d406580c7021e1cda08dc0f1023e00a40038181032605f43e787d50ece20347d180ff0e6e12bc44b8b8881e303c408d8ac905762a6a08dc0f1182a060c04d810d04fa0d4c28d82b9091a1b1429c819b05762c045d4836d03f210ec17c84c90d7a154c08d882a833709f429c893f16c62b9417c84c90d7a10ec1f6836d03f2154c415882d105e1edc25f87ef0e620b3c374840b0dca071c1dd418381e2047c5ca82bb16b103c615c848d0d8a) (ReplayFast.packedGroup 6 0x1b14264837f012e037401880a3147e05d435e805d1f0e137c53640a3804230440044031945e05e406b8b008013025c01080310a961c7400480a307e202cc0328b150a7a063c28d83491656242c1de824308822cb41268b168167063c0b9851b1b6220b441b87670fae09ec08340a3801204040c780970a360314572855916ed002604b8021014600bc14980090166204c52640b381460fc4010802f012e2934264853903260a3c1378a78814702f41b280b3017a028c04b80bb03260da42848b00817b028c04b80bd01aa293404b851b16f23f7c43b880d16c62ddc5b88191030609d206ac0a30326316c04b80d5160102f605c80bb8a3609e42648877101a2d8c0c88b7681730d3c28d81930405028e05d8365014602ce0598a4d23e62dc2059c365102647cc27140a3817602e401080970a961c7412684c90146025c2a5871d01660da42a78af48177025c2a5871d0042093405c80bb017a29341448128817b0d3c28d8db70f9e1f543b3880d02da03fc07280bd09b210040d28a6481cb2bc44318ae881770d3c28d8203016502e604b80210a961c7412680b90326025c2a5871d01ba2b945268b6316ee2dc4322818309b209d47c440b9832602ce26485390a3603743f18553105a20245b1831515ca2dac5bb86450175025e28d80210172063c29e8097016603a40738091016a03941f8837102f645f43b984c90ece01941288b2c81cb179c3b2876f1f5e21e40bd8fdf06e22c0204bc0b90a96039438c813f0202063c28d8021012e041c0328701043d025e1f8853d031e146c1a481c902c6132c26486dd00ca025c5964163831e146c1258338827f152c07287190172040401080c50e02063c5728b5903e22d8a072c1630172063c28d80210a960394083806503ea087a072c0210e9a02e40b1813f07e200843168363031e05cc28d854b03ea05c40488235046603940ff8f97016a037c11f81af099606b209fc3f1031e05cc28d8021032e354c09f8091043e05c66a487651f5e22020b1c0b9020203142a58021051607d40c781730a3604fc04882050bcd04fe3168363046a03940ff80df08ae01b41394107820213248be826715c9031617e81c8817300840b180b9018a03a404880a9020e00bc28d8a7b04a21d9c4168db100ca076a083c51b0bce1d9c3b7882d10f236c47ef8bc308ee29ea062c0b902c60084062802f07e2293451d8065099229ec29c8200818b00840b1854b0e321c0405c8107149a0e0428d8813047a316c0628556820f02e405181630042146c07480e70122029404f80cb0bce014c3b7826510f21ed205cc021020e00bc05c826901cd041e1a780210172039c074809f014a02440b1851b00a6041c53d8fdf10ee0e442fd8171030229b2083c0211b82146c23b80cb04ca041a05cc021027e00bc05c413f804203a4054813f01cd058e01080b30042058c3a68293805e28ea0b1c16301460a2c010854b03ea0a4c01080e901ce029404f805316d6137c298826502a22054036847f07c10a4e0b180a305160bf414941f586c607d460087e723f617e432f888c8527008428d80e901ce0244052809f03be363c02980cb06d2099457a41638042064c0598163005e29320b1c02101d23edc07380b3027f02d4010809f014a02440c9813f00a706a4029413f85261d943b5876720261fc44168b5916c604fc21a84090986058a149c34f0a3617ec0b88b6b030303fc0c041fb986e07ea121c26f048508061b48200843f087c585423d906e1f5c4168fb31fbe08f46db428983062dc213dc51b00420d24409827b071a35247d183f104de024407f862116550a1661b8704850329ec49d8a3a84f7204c6db42799fbe2de2139c5f903de24b46ac426981d2027c22b859c84cb137c45b4229860607820e0c303073104fe28b813e82ef0d14170415d831a35ca080c36b0201054e0528152823f14f4194406b82ba1a4a030c15b00c100c6103803080cb0a2c03240398dda1292017c247021900860038031004200bc0358039023e26fc4cd853d13663f7c43b8391101a214c435411f806201ac0e089b88073063c4cd402f823e05dc017835d007200c400384df150e00bc01881c10a362acc554843b10c620b43b38cb3228203fc5498beb02a102de26f83b91966179c07f809104ca1e342db80b6838300c44e08229007105de0188021031e28920a0c4fb13f900c608f8177038205040c7853d0061050601c811f02ee07040a0802f031e14c438791d10c1627f42e78a04828307040bb811f031e146c29e87630aae20b43b381411b35070608f818f007200bc0e0870902ee137c1558a1684cb137c3c68c21038b113c35941c184d205dc08f818f0072001c0e08a1313b21e242848a0c838309a401c83b902ee047c0c7851b09be14f400381c50532155c41687670382099404880ff016e314c3c641c5838a382a134c177142a047c017835d02ee063c50282b323a6273a0bbc11f031e146c01c84df0a7a08a407380e9016a02240488d931b36043c3b2817702a108a607380e9011203f626f83b901fa0f845fb83e8838b0aac3b1411f845201ae017803909be06ea01cc039157200e40358223023d01ae0e2803980d628240358269044600e2134c06b0451096e0ba8a2e84a7094c67682151ca1094e78f86391e7101ae017806b098606ee188809581d2)) (q (ReplayFast.packedGroup 6 0x13742d182fd068a025c07c86c5014615040c688c502ba209c0118b39166e1f3c24d84970a4a0fb45ef40f9800e002c26e81088147001c00584dd14ca168c52d843d05fa050c3628a3f0d7a09f435a85691bb2375c27f80f901d23cdc07387d1014a1cc405140f9800e002c26e856905fa0d14296838901d2039c2b780a5013e043c24280a30df607dc430409785fa0d1404b8a2f0a82063441380f908c9025e17e834502ee1f343e98faf2026215404b8541031a23142e9882701f22ce204bca6514b6096c29f8f8f07da10f421985eb07920f9a021c0070016137417e8345174e29e40c682d11692010c0848afe808706341b588a8800704e417e813f00062ebc53a81050a4206340ae8fd91965000e04b815300860bf40af836b0a820634462815d11821f347d7817b016a000c59e415f94da299452d83150a42086c1f68807063e14320a9caf5094628ba04bc1770f9a1f3c7d78809062a025a09fcbc114f2128c5db4139800e0b24005412995b2017457a410d97822d2402e8bb68147001c00584dd0a5a05ac051810b0d8a121434d86fb0ca61b82084c003019a084c05140e581ca2a1a083c2c70ad213fc28083b90f521bec24040e5800e002c296824f144a001c1a2800b01ca137455f854105fa063445a8827152603e608b8fbc81cb039455f40f3800e032400540e589462ae206cc84f0e59035e06b8a350d3e28e206bc6a10f4d035606a85fd095a3d6436b8f9081ab1a6c41484ad1f061b747ad40d3800e190410b40c98e1a15da062c547034103060038bc8817f001c53b40bd800e2b1205dcb1f037a2c1a05cc007165102de0038b468167001c614403b800e2bf2013c007174500860038b7280132844003c007032602ec0108c11000e00240c789ae800f009c1a4851b017e02e400380b303fa36c44168767133205ba013c0bf000e02cc8e6800903fa009c01d837d016e223c05c40b786be1bfc099830312f207445e9403b817e02e4059800706be00ec61b882d033500ee05f8007016647342a58009017214e4013851b007602dc035832108ea1b1434a8d2b004602442aa822500c902de0048a16807702fc0048007007602fc00380b3239a152c00480b903fa0d7c1458a83017901ae376806b016d02fe00489dd017e132405c40bf801202fc0b380b8817f02fc01080b9004e0fe205fc0b30042306405980210a3602e419b882d0ece179c04886951056404c6d980b90a72008405989fd142a110c502401b83fa0de42c8819903fa0de42c88ffb03ba006c0cf8230817b02cc4ee89af0d0602fc4f340b98042002442340b38012273c059810d051600840048847017a0dfc1b480b8817b00240598021182227d205dc00913e902ce00480b2817327d405c89dc816726bc4e7851b06e202cc50684c9027102de1af830302be070413f913b17ae22e2059c0270041025e53685d31735019635e8b32808702a431a83631fc500be06e8f7a8057039c07480c7019602940d488b6801300840048c35004201941af802b0166010c0178097031e002428d8b7916ee07ec5b14065805602cc021802f012e14f40c78b33017e2c545bc81c716ee2dc41a78a8b0f122d62017c097004200241b5802f03920bec0848b06808702cc0158097031e008400481fd008601941af8e2916c62de41428b5880cb00ac0598043012e2c5429e818f0a362de45998fdf06de0192021c09700420dac01781c905f61d34583402b8042002401580b30212010c04b40b3804208740044043962a0dac0e482fb160d00ae04b818f005e04a40108009012e00bc0fe802b06c6152c29880430e3a403c383860b0d360004059834f0a7a063c28d87e30aae20b43b387af02de024411781a7237e2cca059c4df0145025e0108009186a00840048247149a02cc0c9809700420024123854b0e3228ec05d830319b60782059c0b3012e00840048247016e050c0c98381147e0bec53684cb0fed02de12381d3147502ce04b80090166064c0108247147602dc05dc0bb0b1228fa05dc2810f9d02de0a9812d060605ac2c581e08167025c0108009048e152c021871d104628ea04bc097004200241238a4c814707f41bc8003051a0324066810f05a5010e4558043036e17e40cc888c812f025c0108009048e08740c9814318b629ea04bc021001207f401581930516091c04b80a314b60e04230882b106e404c3eb8db714ca110c0a140a3804200241238a78812f008400481fd0056064c12386950122077a032c86d10ee3ebc1c8817b1806179a018c0e7016603a2017c36b0189002628d8021012e00246e0803107e200bc0c780a300ca2cac0d18b1881470dc40c7851b099202fc8be80c1167100be0188021005e002404b854b14763e9c186839b119a1c52018c009012e00c40518223031e00846e0851b017602dc0d18ba11672136405e844101d202a45c040bd8b02045c7b540b7831e0a2c28d802117822e9c5db905503e21dcc5c98767016e139c61140bb831e146c57f8af115b210fc1c7836f0e6620b405a876701f20382059c0b5012205ec1fe85e6814700241bf8031016600846e0835b012e037463d8a79147e05d405182f906223d3a059c0d9145d028e7db80f280630d3c01080091b82146c24684c90062063c11180bf01a6119459e80ff06e2137c7ca8d0a806300840048dc1091a) (q (ReplayFast.packedGroup 6 0x39c004417588f6048e0f383e681f7027c09180fb04c905ce386856082e31c4c2bb416f89ae05420b3c1630181033e07485f901ce1a2434580cf019609042034163801600220afc0870233046433386651e6d02ce89e8efc808f057c0598375060e0e4c8288325064e0f3402391c0812b138404a415f98aa0c140e7800b06ea0e4c19391c103e6052e33f8714826314b400540b3860e02cc14a402b80563072059d09306f20c94176825d01cd009e0d9823104ee30ac4124007829602cc01180b302961984013800b0e36060c00380dd018619047cc40b383da052c33080270165026e1af8233056a08ba013c027048e02f2013cc51019e057c013809b026204ac1c3805482bf002c060414b8016030460a815e8137149c04d814a82bf1984379871518ee02f433080dd000e00ec1368f428287050c5bb415d890a44ac151415389ee457a0a5c61108fa0eda049c093175502ce005871f02d21b1400380dd01663e6a0a1c1d515c904fe27c9104827b1c848ec4093976e04f40c688c11656131c224844b027e024c1b08349031a2d2418182af028606cc5634143863a2e9a049c13d031a2304595844b1692024c57f413f80be04f40c684c706fe1c5c2708ed8827b29e402f854706fe1384094413981a2182209bc54509ae1282096c36b18b501960328b70825315a416c856282333d043398f7a821b072c0744109809203a2083c02d026e0462008c011020e18540be4107910a2e4a072c9bd094e0022070c2fb1ead034e308855e819b00d42da85ab1b860f5439d87392062196c0d8813d0522440201fc45f007d001e0038c688017001c00540c9800e1112061c007163902ee0038ac08147001c5f04097800e2fb2041c007099901ee0038bb480cf001c5de405f800e2f1a02ac007171d006e00d8c8d0f1601549048041046607a41bc81cf064a0bb485780479fee04ec859401b839e006c11391b0803721140448c8d03fa0de4033801b0462017c0238199015a0a1c0b5401b8c1618a4000801a80cf323442281cf03fa0de403380cd0426048c14183411fea43941954067803a005c84e81d9036a43942d781ee80ab07f464e8fe2808713542a2916e808316bc872402b995a084410a8e4c80470084001c007000600ac011800b16422eec17e8fdf10da21e43db87d702ba17fc5378af71886314459f80b31789008e015800300820b242bc87bf164a342417e84f3068e008c13581f90bfe1f34021868f0dce2f0a021cb4306a22cea020c02b000601045928a75031a0bf40ae87cf0ece31145d7815d0f9e1d9c0c6842d068e13740648b888057001c015800b0006081c38c804302e602e417e80670476310c62880cf031202cc362812b026239f407084ff09ea391c7b381cb00aa052c0a38f8d1d16131c019807b0e721d44061808303862ed2033c00705fa010c005806708620c240694067800e02cc36282bd1e8d010e003800b0172001c5888bc9014629da015c02b0006025c021866109c2116c12740438af21efc6d28d090176043408e80430a4e019a05dc57904d604a204bc02b0f7e02ec164809681773424015409781762cb2015c0030056039417e8097020e29b418a821b101e0c6447041078cc213742948a6501f2296c08390bc81f309c41a38525087a026c30a83ed08161fd43eb879b0419025e17e83470a82063445a88c1104e045c04b8b3d09c23ef204bc2fd02ba1f3c3b38347031a137406484dd05fa15041a3818d104e045c1388313016a0dac46a88b50cc2025c46c8b3681cb00ac0018a3b04e20d1c1b58541031a305c60987cd0f9e3ebc3b3872d016a2c5c0728b1f0a420862072c4dd019318fc35a402b800600ac07280c914f200ac064813f09ba06341b582fd068e1ad40ae842d0f9e2e4c079c7670c7d032607980c914f503ce17e818d11820b44064818d06d62ee45a5812d17520c742168b0105ae2e52072c00300560bf41038fdf10da21cc43c87b710161f5c18a815d0bfe29b451784dd0a52158c07480e70ade13fc044810f038605441058117227228fa018c06d224d00ae0158b2b01922cb2015ca3b06d60634079400381ca000c0158bc3000e2ef417e8fdf10f21f5c0ae88730f6229d43df8547168a1ad41d58bae8057001c001802b179200ac07280030062010e2a387bf0d6a2d2c02e8bb8806329ec564836b0a8206347db8b950a4a00c2015c0e50a4e3f7c439880b062a010c07c8007176a001c5628431005602cc261892881f3001c17e8fdf10f21f5c0ae8a7680873f7c439880b062a21e43eb886d0dce010c2bc85470f7e1ad43db82fd068a2bd459e8da510de1af44ad404385fa3f7c43c87d702ba21cc405831510da149c53687b70dce137435a8537144a29947db8a5b07da1f1c0218a3f0d7a2084248892881cb000c5968b25000e039459440f381d2039c04880b504a20ff43a040e5800603943df85470d6a02ea072c52706922a1c51d8fb70a8223140c68b17160e039426e804281cb1b9c58f86410d3e1124263874707f63b42051c18d18b5010e07480771f79008e5798af90ea62b4a001c007001614b407980e500062c94595824f14762314583821d15962c640c6836b0692062a001c007068a002c17e8139000613742d1802314ea2e845c4818d0a861d0c41387cf022e1d9c1d686b0804704e402180070016) (ReplayFast.packedGroup 6 0x16c07f814f025604340558054809707ac0f9804b23b503b60b880fa81cb3fcc62040c386d60e1202cc009018626bc33680588187285c0c680ed13ce03944e080c3028103b60c6836b0696002461c83b30f9e08dc50440e5831a149c432811313b9030e0218008815702f408d80b880470024218802280b7149c620876f10f2016c7dd40238046017c003800880470dec8f9802302d20022011c0ab0de6008c18380c31f7621dc1c880090156149c099814f01fe02ce3468c408047008c00440ab8012042c060408d81ca18f4043408b86b20c2c7d381b31abe04943d1408581160212041ce770da239d2040c03521060b3203fc30f0005007e270801e80fb46b4187917b11b901e658786a316c9018e03186d70d9e39c2031ce7b0dba39ca02dc0b90d42030202cc54702b6135c8f9813523ea00545d98333006e0c3c02b811502a1015e294844d1e5602342884037826a135c0ab403389c214a408783bf09060714243400b801638cc0598efb00ae016402d8e951dd63bdc0198ef303ce3bf436980f6806738cc02c8eeb00b63bdc2f480571d2a02cc77d86dd0dae3c0c81c8f04801701fc00480331dfa38cc0408ef707b23bd401b807f01663bec03e8f050d9e3c0c36b8ef300c6002c03c873f1032020c077845516fa3a0203fc0331dfa01f403181231dee176c1ec8ef500fe0474506884301cd01fe719803701663bec03e8f050dae3bcc03181471d021174076407d9c66049c0198efd0bb2018c71980b31df6166466f83d91dea00dc3d6807d1e061cfc2d88691103202ac041845508ba2ec40a186b71d0214b41b082a72222122c03f81eb0c0e0b8a093c0811ded03b6041918f103500ce0598efb0db23c0c3698f050dbe3bcc09c82391d2a179434885eb00c638cc1f482a91d0200cc076807d0e721c0c6778126827302cc78a40f7a07a3c12077c45d0105018e0318e33016612340408ef70bb603bc88a804f1d2903be0318e33091a03ba031c0b31df63bf43698f0501663bec07b8e95092a3bdc2f28efd091a1b6478386df1e06447477987871c6a3c0415c83031dd6171417380631dfe07342cd8663203503de07b85e51dee048e0408e3281ef123477e80b31df61b6436f8f03206a3bca077c0811dee03bc1ec8ef481df03bc74a805701663bec01b91110f263c0a077c081207a3bda040c0b31df6020474a84950292016c1e480b3000a0f9c2b487e5029502060598efb01de051c779808101ee1b7478140ef81de016c0598efb1d0200cc03e87390e7e196c40c8123027203dc781845f21e2020a091ce8100660f240598efb1d2a0554215812281ef03bc05982d5027a3bd407b83c907ce1ce4831865b000a016c09c8585091a05240a5856882730ae41748138829303bc09e8ef500b605247798f07079202cc77d800507ce16cc0a587e91032020c36e845502863c0a0a5c3cf079617342ea84291e023bac733867f21f5052678380ef027a3bd402d814b1e060524004800b01860c3404f4149879202cc0a48efa82970f240598efb0b7a050c0a4c4550106205c83183cf0baa048e0918eea8287058c80840ef9e0a02cc77d87e501dd04f61e480b3029104e68808eea81671384719918502ee050c77b81391dfa04f477a859f000a02cc78284a9006244f44798f00816704e477e813d1dea167c00285c70bda1b34059866f2249050e09e813907920f8a09ece3307ae3bdc02d81391dfa172400284d909be04f40a68e810066002403c80e905e61f0c4208eff0b3619bc2f6413d800a3bf477986d50db63c1c7828f03223a0ed489e817c827338cc00284e11e0e0f6c77b83dd1dea00dc30180091e02002c0a54131a05e0622059cf210165047626b813c81cb182c0724119861e04e2064c0370191000e1bf8002807314c401c40418cf60102085c11d00150296052822c801f004c00740fb831a27d204fc1630e31022e24e849509263a7a042ce9b093a125c79a405380a6285203bc56b23b101ce2f480730a8a407a029ca050c8a273a01cc6a70ef5007e5fb83e08003000400f83e90072014c5fb80e680a704c48ec800a807300041f0801f89c2002a006c025003e037a000c00d000211cc01c400d801a039a01cc0e902620d8c054808a801b003404280e8801b03a4098800d1fc20d8c04580a50002002c073815302ba00e4085816a8073039c006836300023f8405281310016054c0ae820f0e164764115808b013e427c12c8e37040e037406f806d0222000c5bb81431f7a1b140328b591e4a3dec7b68e45087a063a000c13106c61c2c30580010e0e3f84005855d01d2027c045846d007100360988363001a11cc7db808b01d1003617a800b1c6e04c41b1909f01d2027c05480a5011606ac35786a70322476400181510ad2039c03b817500a61bec05a89b50d8a019407d8087001a097c08c8b2b16da29248eb8b308323104c005400d83220f9c0f7807104420034146419186c607a40eb86231545024e0498b66831f0f5401a856c831704c42968008831311ec421826083070f4450640c5982a0314004408d811a191a089c30108e1041605c810500f500b603781e702ea04bc0c180e901ce0224089802c830705d409a82db05ea00248ec85450d6a14b4188830f0ef205e40c689ae83030634377417d8d0a017a0bcc9df13da27cc3a989d282ef)))) (q (q (ReplayFast.packedGroup 6 0xe074800d003e039c00880a700160544074801f000602540f4800901ce02d40838007004202c40898bf70b66009404986c500ca079c00c808704123fdc35b802b000a021403c40058ce600140408e4080573d143398f7c804b029c7de4021803e029c005815101d2011407380a917ee1d1200fc009000e0392005c0090106002a00cc0e7016a0024003809300ca057a008c7c3003d002e053809503d217dc2f9830f0612039c034802d01d2083c08b82f50012001c08286c50142007c0a2901f00fe1f0c0758b7700ca021c0af8ff70d6e0044339800b1e763d146aa8e3b1e4e033479a4011814e00147438f75007e3df2007c00901d900360508009000e029c0824009814e002417f8011001211ec1f340098022001c00c802100120dcc183846f048a02540ac91410a6a00341ad81e5001e18f405789c1011a009436b802a801f00ec007811480130064010801100ce0c4404a8157007a00c461a80088087011484e403d8042019c188815902ae03d4008803b001e00248e68114804300443628307228205640ab835b05d214d402540198bb60044188804f02ad004605d801106220252008c311000e010c02381590186055c097810d007a006425a805b00223d340108f7080b7022c37e914e80ab131c5044009814e0254004807501420ddc071839306b600c603d809f00a9002604a80a70196056407a814500e201bc1f081eb10e20fd402f40078062001c0048a0c806301dc004c0e9014e008c07380070bf2016c03e83e900621a143e1800900e602e203bc097014a27f429180770bf2029c1f483af023627d406d80ab01b203b44d7886509f627743a689c0814b01dc2fc80a707d20ebc08d8c6701b5028e0de8a08812f285c03bc0a301ed016e05381e2804b08cc012404d861e126201ac0470801009612989c0800f029c05d8043000e05640ab8019096a17e41f4804d1b0e035200cc3e707c2013403b4007808602ec0538019021e001c05e85f909a20fa43b683c6800f029c08880bb003204745be830f021602dc25c83d305ea03042898043007a046c3308025000e046c05381110176006408e830f0cc202dc01e810b0086030428982f509720f4c5be802500b600d4074405b814a1c9201ac0a70032047418780ff018202ec088811b012200d45368a3b181a29ea01ac2f50a26178404b8b78804b016c04886fd004a005c07380df0476032401a8ed081931c942f080d6806b38b476f8eb701923b047cb80351d4d016e074805a816302bc02280230161016e4eb89fd00b63b442018e488033029c0168043017617e41f48f970031036e50489f5142e131c22483a8818727f4502843d142900560c2818706fa0052049c09316622db412b8a48815b029c0ac4035806a0e72052c18d01ad026e05e80ec811f09bc4ce402b840e18f4057802a8107011c05b85f9020901de2d9807680c7150c06189f480bf018c0418e6e8083113408c403d808e019c04d8123008e019c060818b00be042405d809b023e1a041f08249007a18f402080b702ae02940478feb0209023e074804707c2055c09780370492041c80b80db011e320432740a5825e011c10780a5008a1bf411580ad03d6357c90090168213030405d809b023e11e2003c007135d03b607d89ae8137011c0a88159005a03b404d80c100be02ec7cb81ee813703b405d80c1082204243e1805f1f2e011c0ac82f502a204ec09a80670316042c05b85eb07b21a0425b863d0d76026c188839702f2275c1a186e110c2219c7d987d70dde060446440ed808e056407680668247030405d8047023e03b607683e8823f013420840ed8d020c44072400781da001a08ec16f000d007e00f8006806700cc003411b82e2001a08cd059000d015e02b8006806f00dc003407380e6001a021c043000d044e8908006822305cc0034095812a001a087c11d000d043609b800680ef01dc003410b82a6001a083c13f000d041609480068207046400340f78aee001a077c5ad000d0396235800681c745bc00340d9849e001a067c609000d032e27e8006818f10bc00340c1a3b2001a05fd0bd000d02f63df80068177431400340b98d6a001a05bc545000d02ce2678006815714a400340a789c2001a051c70d000d02862a38006813f1c4c003407b8e22001a033c569000d017e295800680b7275c19a405583060232023c4d5000d00ee26d800680431b5c043400d86e63eac8a0400982ca07ba003c00d00be001c0718008801b003402d80bb00be001c0b38009023e008401d886d0e5601ea01dc811016e01ec5f4806680433e9c196830d06b20444158814f0d36045c7dd80e710da02d48a64007800e02fc0068167007602e47ef886d0f6e008201dc1670172149c0048fdf10ee0e440594021816e017c00480b9020a31d403384d30375003602f853500be0024023803b004202e400680070146058c06080bd02360152006c05f0012011c1838007001203a407380a7014200340834021813e3704010409f86fe017a04bc0e51f75017e02d8021031a016c004802100be040c06c405f8012059c3b98767109a03a202dc007017d008e0ca80e6800f0024011800700be025c02d809f019d025e07380cb018e305418788dd029e06a46588bf90371016e00480e90122039c065802302ce30540b183771f4e3fa4188803b012e) (ReplayFast.packedGroup 5 0x285450285430132110c1d780110042178c506400f800e000401389fd142a285c01580d3013a277407f82f50dd500360038001142a003413789ce801b0004006834906fe00541c6874f0f990036000800e801700041bf801901f6000400c837f01da000c00080a7004e002c0c2804302a1002e003800106fe003405e80330036029c0138017003a02bc09a81830d8a007c0bf909d0016022401281fd02620f941e081e704c620047fb81d906c61c5c619801313ae3e72012c0030002007c0bf87c8803f000405e81350d8a060c067802c8037001c00080bd003e00dc01781830d8a033c06e80531ebd0036654801b001a0c3c01b8024805f083c05640258002283405389e703061b1402a80e08037000400c837f013500660038001004e02bc0488a1513fa00d400c802f069214940ce86591a9209bc17a82fb0ede21e43268031003602f4035808e8037000405389a1004a270a00cc00700020dac01380af006a005c00e8091142a27f41a48525033a19646a4826f05ea0bec3b5876f0fe221e4326801b0032182c4a589e28037000401380af0076006c4e6403b800201ac4e740358002009c04889fd006a0dac32c82fd13b900d60008091004e27f401786590067000417d82fd133e02f44e8402f86fe0d9c0174031800226b405e89e4805f000400a80bd13cd00b60008007004e030c029802e805700040968a16804f000c0774013802600ca012c0d1019d008e0538102804302cc020401f814e055a00cc35f004d005600080150019000e0048001003200040018101000e028429b80ed07ea05ec3bb8faf0f3e1f3400f40038002001c50a8001000600561b589f4800700044fa8001002a27f40018a05014202dc0768a0d0a6e140c46289e7045227743a187cd2026110a00ac00100060d2405080b701da029c5068503002a23144f3822913ba1d0c07987ce802b000405080b701da28342828503141200547e3833f13cd00560008a0911822772001c001140a0d2405080b701da029c50689c100c6374c338811702421f3c4fe89e70ece18fc001852102da03fc00a401f800202841fa89f5142a014c12a89ce803302844d74015814e0c240aa4005800202dc37680a702b604d433691f5000a00545d98056802300044f3400d800226ba005c049037d001600080b703161bb409a8037006a47d400a85cb061e03c465b8f1a80072824000c0a70012001c05f80a700060f9c1f4809503160004060804d08f607ba001c0a70046042c07380e90012001c00180ab01fa02fc00081c28007029c01180e7012a03a4004800700160544022800302c22374150806d07c21d143e18051017d)) (q (ReplayFast.packedGroup 2 0x2c001802313b9000e00380030002029c0058027140a03142e589fd142a0a2c02e80f9141227041df8061007200a2005c00700020dfc01389fd142a03b433889c1001600544d7800f06c600340fe8fe3045e182c0d989dd0e860bf43e687cf20261d9c3f786b1188a03fc50480070002009c4fe8525135e) (q (ReplayFast.packedGroup 1 0x400580bd13ce001c000800b06fe000c379871700b2031c0518a0c800700040058a170006001450640038002002c05e848d07a21b140168001142e) (ReplayFast.packedGroup 0 0x4800113ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35205 : (runProg 6 (evenMask 217) (s35205,get4 s35205 0) p35205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R Z4879 u8 8) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R Z6002 u68 68),Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z6670 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R Z3994 u8 8),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1286 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z6202 u104 104),Z2183,Z2183⟩,⟨Z2877,(R Z7203 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z466 14),Z4436,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u84 Z1441 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),(R Z6404 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R Z7508 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z768,(R (R Z4692 u63 63) u127 127),Z768,Z768⟩,⟨Z1614,(R (R (R Z5795 u63 63) u103 103) u127 127),Z1614,Z1614⟩,⟨(R u113 Z2509 113),(R Z6532 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,Z7820,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z5218,Z1127,Z1127⟩,⟨Z1978,Z6046,Z1978,Z1978⟩,⟨Z2768,(R Z6708 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z277,Z4206,Z277,Z277⟩,⟨Z1345,Z5475,Z1345,Z1345⟩,⟨Z2211,Z6258,Z2211,Z2211⟩,⟨(R u60 Z2959 60),(R (R Z7342 u64 64) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z531,Z4506,Z531,Z531⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5638,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6440,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3317,Z7553,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4772 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6563,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1153,Z5259,Z1153,Z1153⟩,⟨Z2044,Z6094,Z2044,Z2044⟩,⟨Z2786,(R (R Z6861 u68 68) u104 104),Z2786,Z2786⟩⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨Z1366,Z5499,Z1366,Z1366⟩,⟨Z2241,(R Z6314 u80 80),Z2241,Z2241⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7450 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4550 u63 63) u127 127),Z555,Z555⟩,⟨(R u93 Z1499 93),Z5694,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R Z6470 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R Z7683 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z928,(R (R (R Z4812 u8 8) u63 63) u127 127),Z928,Z928⟩,⟨(R u100 Z1754 100),(R (R Z5859 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2558 113),(R Z6598 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),(R Z5288 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2154,Z6150,Z2154,Z2154⟩,⟨Z2840,(R (R Z7070 u80 80) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4378,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1400,Z5538,Z1400,Z1400⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6356 u88 88),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7481 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u14 Z682 14),(R Z4625 u103 103),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u93 Z1533 93),(R Z5730 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2482 u104 104),Z6500,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3424,(R Z7729 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z988,(R Z4840 u8 8),Z988,Z988⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R Z5966 u68 68),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,⟨(R u113 Z2613 113),Z6632,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R (R (R Z4888 u8 8) u63 63) u127 127),Z1096,Z1096⟩,⟨Z1946,(R Z6010 u68 68),Z1946,Z1946⟩,⟨Z2731,Z6680,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,Z5443,Z1304,Z1304⟩,⟨Z2187,Z6218,Z2187,Z2187⟩,⟨(R (R Z2891 u88 88) u104 104),Z7285,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z488 76),Z4462,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5599,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z7514 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4706 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1628 u64 64),(R (R Z5806 u63 63) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z6540 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7829 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,(R Z5227 u103 103),Z1139,Z1139⟩,⟨Z1984,Z6062,Z1984,Z1984⟩,⟨Z2773,(R Z6766 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z289,(R Z4222 u103 103),Z289,Z289⟩,⟨Z1352,(R (R Z5480 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2223,Z6274,Z2223,Z2223⟩,⟨Z2979,(R Z7409 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4512 u63 63) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,(R (R Z7577 u64 64) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z901,(R Z4777 u8 8),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6570 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,Z5264,Z1160,Z1160⟩,⟨(R u45 Z2084 45),Z6106,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2808 u63 63),(R Z6943 u80 80),(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z329,Z4336,Z329,Z329⟩,⟨Z1374,(R (R Z5508 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u60 Z2248 60),(R (R Z6320 u80 80) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7459 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4596,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5704 u63 63) u127 127),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2421 109),(R Z6478 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3370,(R Z7705 u104 104),Z3370,Z3370⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4818 u8 8) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,(R (R Z5868 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6610 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z5294,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2159,Z6158,Z2159,Z2159⟩,⟨Z2846,(R Z7087 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4392 u103 103),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1406,(R (R Z5558 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z6368,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7488 u64 64) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u14 (R Z692 u13 13) 14),(R Z4636 u103 103),(R u14 (R Z692 u13 13) 14),(R u14 (R Z692 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z5736,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6508,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3454,Z7761,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4850 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u104 104),(R Z5978 u68 68),(R (R u100 (R Z1870 u68 68) 100) u104 104),(R (R u100 (R Z1870 u68 68) 100) u104 104)⟩,⟨(R u113 Z2617 113),Z6646,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R (R Z4897 u8 8) u63 63) u127 127),Z1108,Z1108⟩,⟨Z1967,(R Z6020 u68 68),Z1967,Z1967⟩,⟨Z2748,Z6690,Z2748,Z2748⟩⟩,⟨⟨Z247,(R Z4042 u8 8),Z247,Z247⟩,⟨Z1316,Z5450,Z1316,Z1316⟩,⟨Z2193,Z6238,Z2193,Z2193⟩,⟨(R u113 Z2921 113),(R Z7305 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4468 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5603,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2328 109),(R Z6420 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,(R Z7539 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z787,(R (R Z4718 u63 63) u127 127),Z787,Z787⟩,⟨(R Z1632 u64 64),Z5812,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2517 113),Z6548,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3506,Z7840,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),Z5238,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z6074,Z1996,Z1996⟩,⟨Z2777,(R (R (R Z6792 u64 64) u68 68) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z298 u78 78),Z4238,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1356,(R Z5486 u103 103),Z1356,Z1356⟩,⟨Z2232,(R Z6294 u80 80),Z2232,Z2232⟩,⟨(R Z2993 u124 124),(R Z7421 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z543 76),Z4529,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1491 93),Z5659,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),(R Z6454 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,(R Z7639 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z907 u20 20),(R Z4799 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1729,Z5843,Z1729,Z1729⟩,⟨(R u113 Z2550 113),Z6582,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3825,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1169,Z5278,Z1169,Z1169⟩,⟨(R u109 Z2116 109),(R Z6122 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2817,Z6952,Z2817,Z2817⟩⟩,⟨⟨Z340,Z4354,Z340,Z340⟩,⟨Z1383,(R Z5524 u103 103),Z1383,Z1383⟩,⟨(R u100 Z2270 100),(R Z6336 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3056 60),(R (R Z7465 u80 80) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4606,(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u29 Z1507 29),Z5719,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2453,(R Z6484 u88 88),Z2453,Z2453⟩,⟨Z3382,(R Z7710 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z968 84),(R Z4826 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u100 Z1799 100),(R Z5923 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2589 49),(R Z6616 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1216,Z5299,Z1216,Z1216⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨Z2853,Z7125,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z421 1),Z4406,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1410,Z1410⟩,⟨(R u45 Z2309 45),Z6374,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7500 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4656,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1567 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6516,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3460,(R Z7798 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z4855 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R u109 Z1905 109),(R Z5986 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2661 84),Z6654,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R Z1973 u104 104),(R (R Z6028 u64 64) u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2754,(R Z6698 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u14 Z265 14),Z4194,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1328,Z5462,Z1328,Z1328⟩,⟨Z2204,(R Z6248 u88 88),Z2204,Z2204⟩,⟨(R u113 Z2934 113),Z7323,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z524,Z4491,Z524,Z524⟩,⟨(R u29 Z1473 29),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6428,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7543 u104 104),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4732 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5821 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6556,Z2522,Z2522⟩,⟨Z3533,(R Z7850 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z5245,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2003,Z6086,Z2003,Z2003⟩,⟨Z2782,(R (R Z6818 u68 68) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z315,(R (R Z4252 u63 63) u127 127),Z315,Z315⟩,⟨Z1360,(R (R Z5493 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2237,(R (R Z6303 u80 80) u88 88),Z2237,Z2237⟩,⟨(R Z2998 u124 124),(R (R Z7432 u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4538,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1495 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R Z7668 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z923 84),(R Z4804 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u100 Z1749 100),(R (R Z5852 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2554 113),Z6592,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1187,Z5283,Z1187,Z1187⟩,⟨Z2147,(R Z6138 u104 104),Z2147,Z2147⟩,⟨(R Z2836 u103 103),Z7017,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4366 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1393,(R (R Z5531 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z6346 u64 64) u80 80),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u60 Z3066 60),(R (R Z7473 u64 64) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R Z4619 u63 63) u127 127),(R (R u76 (R Z617 u68 68) 76) u80 80),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2460 u64 64),(R (R Z6490 u64 64) u88 88),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3412,Z7720,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z972 84),(R Z4834 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u100 Z1847 100),(R Z5954 u68 68),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2603 113),(R Z6623 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3879,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z5309 u63 63) u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2179,Z6190,Z2179,Z2179⟩,⟨(R Z2865 u64 64),Z7165,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4419 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5575,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),Z6390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R (R Z7504 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z747 u13 13),(R (R Z4672 u63 63) u127 127),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u93 Z1590 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7810 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4872 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,(R Z5994 u68 68),Z1924,Z1924⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6662,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R (R Z4881 u8 8) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R Z6004 u68 68),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z6674,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,(R Z4006 u8 8),Z194,Z194⟩,⟨(R u93 Z1292 93),Z5434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,Z6210,Z2184,Z2184⟩,⟨(R Z2888 u88 88),(R Z7207 u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u14 Z477 14),Z4442,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u76 Z1442 76),Z5592,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3202,(R Z7509 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z771 u80 80),Z4694,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1620,Z5798,Z1620,Z1620⟩,⟨(R u113 Z2510 113),Z6534,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z7821,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,Z5220,Z1128,Z1128⟩,⟨Z1980,Z6050,Z1980,Z1980⟩,⟨Z2769,(R Z6710 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z283,Z4210,Z283,Z283⟩,⟨Z1347,Z5476,Z1347,Z1347⟩,⟨Z2212,(R Z6262 u104 104),Z2212,Z2212⟩,⟨(R u60 Z2962 60),Z7390,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4509 u63 63) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),Z5641,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z7559,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4773 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1154,(R Z5260 u103 103),Z1154,Z1154⟩,⟨(R (R Z2053 u8 8) u36 36),Z6096,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2787,(R Z6876 u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z321 u8 8),Z4326,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨Z2242,(R Z6315 u80 80),Z2242,Z2242⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7451 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R Z4551 u63 63) u127 127),Z557,Z557⟩,⟨Z1500,Z5696,Z1500,Z1500⟩,⟨(R u45 Z2397 45),(R Z6472 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3359,(R (R Z7684 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z934,(R Z4814 u8 8),Z934,Z934⟩,⟨Z1755,(R (R Z5862 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2575,(R Z6602 u104 104),Z2575,Z2575⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),(R Z5290 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨Z2841,(R Z7078 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z4385,(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1401,Z5540,Z1401,Z1401⟩,⟨(R u45 Z2297 45),Z6358,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7484 u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u14 Z684 14),(R Z4627 u103 103),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u93 Z1535 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3427,Z7730,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4841 u8 8) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z5968 u68 68),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u113 Z2614 113),Z6634,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1098,(R Z4890 u8 8),Z1098,Z1098⟩,⟨Z1948,(R Z6014 u68 68),Z1948,Z1948⟩,⟨Z2734,Z6682,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),(R Z4030 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨Z2188,Z6220,Z2188,Z2188⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7292 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4465 u63 63) u127 127),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u84 Z1450 84),(R Z5600 u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩,⟨⟨Z776,(R (R Z4707 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1629 u64 64),Z5807,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2514 113),Z6542,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7830,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5230,Z1140,Z1140⟩,⟨Z1985,Z6066,Z1985,Z1985⟩,⟨Z2774,(R Z6770 u68 68),Z2774,Z2774⟩⟩,⟨⟨(R Z294 u78 78),(R Z4224 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1353,(R Z5481 u103 103),Z1353,Z1353⟩,⟨Z2224,Z6278,Z2224,Z2224⟩,⟨Z2989,(R (R Z7410 u64 64) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z539 76),(R Z4521 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1488 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),(R Z6450 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3323,Z7625,Z3323,Z3323⟩⟩,⟨⟨(R Z904 u20 20),(R Z4779 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5839,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6572 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,Z5266,Z1161,Z1161⟩,⟨(R u45 Z2090 45),(R Z6110 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2810,(R Z6944 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z331,(R Z4338 u103 103),Z331,Z331⟩,⟨Z1377,(R (R Z5520 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u60 Z2254 60),(R Z6323 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3051 u127 127),(R (R Z7460 u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4600,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1504 29),(R (R Z5707 u63 63) u127 127),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z6479 u88 88),Z2435,Z2435⟩,⟨Z3372,(R Z7706 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z959 u20 20),(R Z4822 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1787 u36 36),(R (R Z5871 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2579 49),(R Z6612 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5296,Z1203,Z1203⟩,⟨Z2161,Z6162,Z2161,Z2161⟩,⟨Z2847,(R Z7106 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z406,Z4398,Z406,Z406⟩,⟨Z1407,(R Z5559 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z6370 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7489 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u14 (R Z693 u13 13) 14),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u14 (R Z693 u13 13) 14),(R u14 (R Z693 u13 13) 14)⟩,⟨(R u29 Z1556 29),(R (R Z5737 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6510,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3455,Z7789,Z3455,Z3455⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z4851 u8 8) u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨Z1871,(R Z5980 u68 68),Z1871,Z1871⟩,⟨Z2628,Z6647,Z2628,Z2628⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1109,(R Z4899 u8 8),Z1109,Z1109⟩,⟨Z1969,(R Z6022 u68 68),Z1969,Z1969⟩,⟨Z2749,Z6692,Z2749,Z2749⟩⟩,⟨⟨(R u14 Z255 14),(R (R (R Z4046 u8 8) u63 63) u127 127),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1321,(R (R Z5453 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨(R u113 Z2927 113),(R (R Z7306 u64 64) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z505,Z4469,Z505,Z505⟩,⟨(R u29 Z1468 29),Z5606,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨Z3310,(R Z7540 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u14 Z793 14),(R (R Z4719 u63 63) u127 127),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5813 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6550,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7844,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),(R Z5239 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1998,Z6078,Z1998,Z1998⟩,⟨Z2778,(R (R Z6794 u68 68) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R Z299 u78 78),Z4246,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1357,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨Z2233,(R Z6298 u80 80),Z2233,Z2233⟩,⟨(R Z2994 u124 124),(R (R Z7422 u64 64) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z544 76),Z4530,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1492 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),(R Z6456 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,(R Z7653 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z920 84),(R Z4800 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1734 u36 36),Z5845,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨Z1171,Z5279,Z1171,Z1171⟩,⟨(R u109 Z2122 109),Z6126,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2820,(R Z6971 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z343,Z4361,Z343,Z343⟩,⟨Z1389,Z5526,Z1389,Z1389⟩,⟨(R u76 Z2272 76),(R Z6342 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u60 Z3060 60),(R (R Z7466 u80 80) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4608,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5720,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2456 u64 64),(R Z6486 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3385,Z7712,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z969 84),(R Z4827 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u100 Z1800 100),Z5931,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2590 49),(R Z6618 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5301,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2176,Z6182,Z2176,Z2176⟩,⟨Z2856,Z7126,Z2856,Z2856⟩⟩,⟨⟨(R Z429 u13 13),Z4408,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1411,Z5566,Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6378,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3158,(R Z7501 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4666,Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6518,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3462,(R Z7799 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4857 u8 8),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨(R u109 Z1906 109),(R Z5988 u68 68),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6656,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1117,(R Z5214 u103 103),Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z6030,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z6699 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u14 Z267 14),Z4196,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1329,(R (R Z5463 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2205,Z6252,Z2205,Z2205⟩,⟨Z2946,(R Z7334 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z525,Z4493,Z525,Z525⟩,⟨(R u29 Z1474 29),Z5632,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6430,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3314 u127 127),(R Z7544 u104 104),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4769 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5822 u63 63) u103 103) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6558,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3534,(R Z7851 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R (R Z5246 u63 63) u127 127),Z1148,Z1148⟩,⟨Z2032,Z6088,Z2032,Z2032⟩,⟨Z2783,(R (R Z6827 u68 68) u88 88),Z2783,Z2783⟩⟩,⟨⟨Z316,Z4313,Z316,Z316⟩,⟨Z1362,Z5495,Z1362,Z1362⟩,⟨Z2238,(R Z6310 u80 80),Z2238,Z2238⟩,⟨Z2999,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z548 76),Z4540,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1496 93),Z5687,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2384 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,(R Z7671 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4805 u8 8) u103 103),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u100 Z1750 100),Z5855,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2555 113),Z6594,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1192,(R (R Z5284 u63 63) u127 127),Z1192,Z1192⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨(R (R Z2837 u103 103) u127 127),Z7028,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4367 u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1394,Z5533,Z1394,Z1394⟩,⟨(R u100 Z2279 100),(R (R Z6348 u64 64) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3067 60),(R Z7477 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4620 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5725 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2461 u64 64),Z6494,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3413,Z7721,Z3413,Z3413⟩⟩,⟨⟨Z979,(R Z4836 u8 8),Z979,Z979⟩,⟨(R u100 Z1852 100),(R Z5958 u68 68),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2604 113),(R Z6624 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3881,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1254,(R (R Z5312 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨Z2867,Z7170,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4420 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R (R Z5576 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,(R Z7505 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z748 u13 13),Z4688,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u93 Z1591 93),(R Z5790 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3471,(R Z7813 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4874 u8 8),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1925,(R Z5996 u68 68),Z1925,Z1925⟩,⟨Z2681,Z6664,Z2681,Z2681⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z6006 u68 68),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4013 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,Z6212,Z2185,Z2185⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7227 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z478 14),Z4447,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u84 Z1444 84),Z5593,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R Z7510 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R Z772 u80 80),Z4702,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1623,(R (R Z5801 u63 63) u127 127),Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7825,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R (R Z5221 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1982,(R Z6054 u88 88),Z1982,Z1982⟩,⟨Z2770,(R Z6711 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z285,Z4218,Z285,Z285⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,⟨Z2965,(R (R Z7403 u80 80) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4510 u63 63) u127 127),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6444,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3319,Z7562,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4775 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5833 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6566 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,Z5261,Z1155,Z1155⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z6098 u64 64),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2797,(R Z6879 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z4328,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1369,(R (R Z5502 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2243,(R (R Z6318 u80 80) u104 104),Z2243,Z2243⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7452 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4552 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1501 29),(R (R Z5697 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z6474 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3365,(R Z7685 u88 88),Z3365,Z3365⟩⟩,⟨⟨Z936,(R Z4815 u8 8),Z936,Z936⟩,⟨Z1756,Z5864,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z6606 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,Z6155,Z2157,Z2157⟩,⟨Z2843,(R Z7080 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4386,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1403,(R (R Z5541 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z6362,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7485 u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u14 Z685 14),(R Z4628 u103 103),(R u14 Z685 14),(R u14 Z685 14)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R Z2484 u80 80),(R Z6504 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3451,(R Z7731 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4847 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 (R Z1868 u68 68) 100),(R (R Z5970 u68 68) u80 80),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R u113 Z2615 113),Z6638,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1101,(R (R (R Z4893 u8 8) u63 63) u127 127),Z1101,Z1101⟩,⟨Z1949,(R Z6016 u68 68),Z1949,Z1949⟩,⟨Z2744,Z6683,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z233 65),(R Z4033 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,(R Z5446 u103 103),Z1310,Z1310⟩,⟨Z2189,(R Z6230 u64 64),Z2189,Z2189⟩,⟨Z2893,(R (R Z7295 u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4466 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1451 76),Z5601,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3304,(R Z7523 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u14 Z780 14),(R (R Z4708 u63 63) u127 127),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R Z1630 u64 64),Z5809,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2515 113),Z6544,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,(R Z7832 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5233,Z1141,Z1141⟩,⟨Z1987,(R Z6070 u104 104),Z1987,Z1987⟩,⟨Z2775,(R (R Z6790 u68 68) u80 80),Z2775,Z2775⟩⟩,⟨⟨(R Z295 u78 78),Z4226,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1354,(R Z5482 u103 103),Z1354,Z1354⟩,⟨Z2225,Z6280,Z2225,Z2225⟩,⟨Z2990,(R (R Z7411 u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z541 76),(R Z4522 u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),(R Z6451 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R Z7631 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u20 20),(R Z4782 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5841,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1165,(R (R Z5267 u63 63) u127 127),Z1165,Z1165⟩,⟨(R u109 Z2110 109),Z6114,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2811 u63 63),Z6948,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z332,(R Z4340 u103 103),Z332,Z332⟩,⟨Z1380,Z5521,Z1380,Z1380⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6330 u80 80),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u60 Z3054 60),(R (R Z7461 u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u76 Z607 76),Z4602,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1505 29),(R Z5717 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,(R Z6480 u88 88),Z2446,Z2446⟩,⟨Z3373,(R Z7707 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),(R Z4824 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1788 u36 36),Z5899,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6614 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1205,(R (R Z5297 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2164,(R Z6166 u64 64),Z2164,Z2164⟩,⟨Z2850,(R (R Z7117 u64 64) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z408 1),Z4402,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R Z5560 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z6371 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 (R Z694 u13 13) 14),Z4651,(R u14 (R Z694 u13 13) 14),(R u14 (R Z694 u13 13) 14)⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z7792,Z3456,Z3456⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z4852 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z5982 u68 68) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6648,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,(R (R (R Z4900 u8 8) u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1971 u104 104),(R Z6024 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z6694,Z2750,Z2750⟩⟩,⟨⟨(R u14 Z256 14),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1322,(R Z5456 u103 103),Z1322,Z1322⟩,⟨Z2198,Z6244,Z2198,Z2198⟩,⟨(R u113 Z2928 113),(R Z7308 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4470,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z5607 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6424,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7541 u104 104),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R (R Z4730 u63 63) u127 127),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R Z1654 u88 88),(R (R Z5816 u63 63) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6552,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3528,Z7846,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),Z5240,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1999,Z6080,Z1999,Z1999⟩,⟨Z2780,(R (R Z6798 u68 68) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z300,(R (R Z4250 u63 63) u127 127),Z300,Z300⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2235,(R Z6300 u80 80),Z2235,Z2235⟩,⟨(R Z2995 u124 124),(R (R Z7430 u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4531,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1493 93),Z5674,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2381 u78 78),(R Z6458 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3337,(R Z7658 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z921 84),(R Z4801 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1735 u36 36),(R (R Z5846 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,Z5280,Z1172,Z1172⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6975 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z347,Z4362,Z347,Z347⟩,⟨Z1390,Z5527,Z1390,Z1390⟩,⟨(R u100 Z2273 100),(R Z6343 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3061 60),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4614,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u29 Z1509 29),Z5721,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2458 u64 64),(R Z6487 u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3408,Z7715,Z3408,Z3408⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4830 u8 8) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1817 u103 103),Z5935,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),(R Z6620 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3877,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5302 u63 63) u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,⟨Z2859,Z7155,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),Z4414,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5571 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6382,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),(R Z7502 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z729,(R (R Z4670 u63 63) u127 127),Z729,Z729⟩,⟨(R u93 Z1581 93),Z5748,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6520,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R Z7801 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R (R Z4858 u8 8) u63 63) u127 127),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨(R u109 Z1917 109),(R Z5990 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2667 84),Z6658,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,Z5215,Z1119,Z1119⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨Z2763,Z6702,Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),Z4198,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1330,(R Z5473 u103 103),Z1330,Z1330⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨Z2956,(R Z7336 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z528,Z4494,Z528,Z528⟩,⟨(R u29 Z1476 29),Z5633,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),Z6434,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7545 u64 64) u104 104),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4770 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5823 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6560,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7852 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1149,Z5253,Z1149,Z1149⟩,⟨Z2033,Z6090,Z2033,Z2033⟩,⟨Z2784,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z317,Z4314,Z317,Z317⟩,⟨Z1363,Z5497,Z1363,Z1363⟩,⟨Z2239,(R Z6311 u80 80),Z2239,Z2239⟩,⟨(R u60 Z3009 60),(R Z7442 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z550,Z4546,Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2386 45),(R Z6466 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R Z7680 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z4809 u8 8),Z926,Z926⟩,⟨(R u100 Z1751 100),(R (R Z5856 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2556 113),Z6595,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R Z5285 u103 103),Z1193,Z1193⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R (R Z2838 u103 103) u127 127),Z7029,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z351 u103 103),Z4374,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨(R u76 Z2281 76),Z6350,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u60 Z3068 60),(R (R Z7478 u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4621 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5726 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2467,Z6496,Z2467,Z2467⟩,⟨Z3417,Z7725,Z3417,Z3417⟩⟩,⟨⟨Z980,(R (R (R Z4837 u8 8) u63 63) u127 127),Z980,Z980⟩,⟨(R u100 Z1858 100),(R Z5962 u68 68),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2605 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z3982 u8 8),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u29 Z1255 29),Z5419,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2181,Z6196,Z2181,Z2181⟩,⟨Z2868,(R Z7172 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨(R u60 Z1426 60),(R (R Z5580 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2317 109),(R Z6398 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,(R Z7506 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4690 u63 63) u127 127),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1593 93),(R Z5792 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z6527,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R Z7815 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,(R (R Z5998 u68 68) u104 104),Z1930,Z1930⟩,⟨(R u49 Z2682 49),Z6666,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R Z4887 u8 8),Z1095,Z1095⟩,⟨Z1945,(R Z6008 u68 68),Z1945,Z1945⟩,⟨(R u113 Z2726 113),Z6678,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z218 u13 13),(R Z4016 u8 8),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u93 Z1299 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,Z6214,Z2186,Z2186⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7270 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z483 u12 12),Z4450,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1445 76),(R (R Z5597 u63 63) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,(R (R Z7511 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4705 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1627,Z5805,Z1627,Z1627⟩,⟨(R u113 Z2512 113),(R Z6538 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z7828,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5224,Z1138,Z1138⟩,⟨Z1983,Z6058,Z1983,Z1983⟩,⟨Z2772,(R Z6712 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z286,Z4220,Z286,Z286⟩,⟨Z1349,Z5479,Z1349,Z1349⟩,⟨Z2220,Z6272,Z2220,Z2220⟩,⟨Z2978,(R Z7408 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4511 u63 63) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6446 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3320,(R Z7576 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z883,(R (R Z4776 u8 8) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6567 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1158,Z5262,Z1158,Z1158⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨Z2803,(R (R Z6883 u64 64) u68 68),Z2803,Z2803⟩⟩,⟨⟨Z328,Z4334,Z328,Z328⟩,⟨Z1370,(R (R Z5505 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u60 Z2245 60),(R (R Z6319 u80 80) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3049 u124 124),(R (R Z7453 u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4589 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1502 29),(R (R Z5701 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z6476 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3368,(R (R Z7687 u64 64) u88 88),Z3368,Z3368⟩⟩,⟨⟨Z954,(R Z4817 u8 8),Z954,Z954⟩,⟨Z1763,(R (R Z5865 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z6608 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z5292,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2158,Z6156,Z2158,Z2158⟩,⟨Z2844,(R Z7083 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z4388,(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5555,Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z6366,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7486 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z686 14),(R Z4630 u103 103),(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u29 Z1554 29),Z5734,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6506,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3452,(R Z7732 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u104 104),(R Z5974 u68 68),(R (R u100 (R Z1869 u68 68) 100) u104 104),(R (R u100 (R Z1869 u68 68) 100) u104 104)⟩,⟨(R u113 Z2616 113),Z6644,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,(R Z4894 u8 8),Z1107,Z1107⟩,⟨Z1956,(R Z6018 u68 68),Z1956,Z1956⟩,⟨Z2746,Z6684,Z2746,Z2746⟩⟩,⟨⟨Z244,(R Z4034 u8 8),Z244,Z244⟩,⟨Z1315,Z5448,Z1315,Z1315⟩,⟨Z2191,(R Z6231 u64 64),Z2191,Z2191⟩,⟨Z2916,(R Z7298 u80 80),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4467 u63 63) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5602,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2326 109),(R Z6418 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3305,(R Z7531 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u14 Z781 14),Z4714,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R Z1631 u64 64),(R (R Z5810 u63 63) u127 127),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2516 113),Z6546,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R Z1142 u88 88),(R (R Z5234 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,(R Z6072 u104 104),Z1994,Z1994⟩,⟨Z2776,(R (R Z6791 u68 68) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R Z297 u78 78),Z4234,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1355,(R Z5484 u103 103),Z1355,Z1355⟩,⟨Z2229,Z6286,Z2229,Z2229⟩,⟨Z2991,(R Z7419 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z542 76),Z4526,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),Z5658,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),(R Z6452 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,(R Z7638 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4783 u8 8) u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R (R Z5842 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R Z5277 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6118,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2812 u63 63),(R Z6951 u104 104),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z334,Z4342,Z334,Z334⟩,⟨Z1382,Z5523,Z1382,Z1382⟩,⟨Z2269,(R Z6334 u80 80),Z2269,Z2269⟩,⟨(R u60 Z3055 60),(R (R Z7462 u80 80) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4604,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5718,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2450,(R Z6482 u88 88),Z2450,Z2450⟩,⟨Z3375,(R Z7708 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4825 u8 8) u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1789 u36 36),(R Z5907 u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2588 49),(R Z6615 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1210,Z5298,Z1210,Z1210⟩,⟨Z2170,(R Z6174 u80 80),Z2170,Z2170⟩,⟨Z2852,Z7121,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z420 1),Z4405,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,(R Z5562 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2307 45),(R Z6372 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7497,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 (R Z695 u13 13) 14),Z4652,(R u14 (R Z695 u13 13) 14),(R u14 (R Z695 u13 13) 14)⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6514,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R Z7797 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4854 u8 8),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u45 Z1886 45),(R (R Z5984 u68 68) u88 88),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u100 Z2660 100),(R Z6650 u64 64),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R (R Z4903 u8 8) u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1972 u104 104),(R (R Z6026 u64 64) u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,Z6696,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z264 14),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1327,Z5457,Z1327,Z1327⟩,⟨Z2199,(R Z6246 u88 88),Z2199,Z2199⟩,⟨(R u113 Z2933 113),(R Z7312 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4478,Z512,Z512⟩,⟨(R u29 Z1472 29),(R (R Z5624 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7542 u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4731 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),(R Z5817 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6554,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,(R Z7848 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,Z5241,Z1146,Z1146⟩,⟨Z2001,Z6082,Z2001,Z2001⟩,⟨Z2781,(R Z6809 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z314,(R (R Z4251 u63 63) u127 127),Z314,Z314⟩,⟨Z1359,Z5492,Z1359,Z1359⟩,⟨Z2236,(R (R Z6302 u80 80) u88 88),Z2236,Z2236⟩,⟨(R Z2996 u124 124),(R (R Z7431 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4534,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1494 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R Z6460 u88 88),Z2382,Z2382⟩,⟨Z3339,(R (R Z7665 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z922 84),(R Z4802 u8 8),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1736 u36 36),(R (R Z5849 u63 63) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2553 113),Z6590,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1173,Z5281,Z1173,Z1173⟩,⟨Z2145,Z6134,Z2145,Z2145⟩,⟨(R Z2835 u127 127),Z6987,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4365 u63 63) u127 127),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1391,Z5528,Z1391,Z1391⟩,⟨(R u76 Z2275 76),(R Z6344 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u60 Z3062 60),(R Z7472 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R Z4618 u63 63) u127 127),(R (R u76 (R Z616 u68 68) 76) u80 80),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5723,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R Z2459 u64 64),(R Z6488 u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3410,Z7716,Z3410,Z3410⟩⟩,⟨⟨(R u84 Z971 84),(R Z4831 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u100 Z1846 100),Z5939,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2602 113),(R Z6622 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3878,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z5306 u63 63) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2178,(R Z6186 u88 88),Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z7156,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4418 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,Z5572,Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6386,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),(R Z7503 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z746 u13 13),(R (R Z4671 u63 63) u127 127),(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u93 Z1582 93),(R (R Z5749 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6522,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,(R Z7806 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z1042,(R (R Z4868 u8 8) u103 103),Z1042,Z1042⟩,⟨(R Z1920 u103 103),(R Z5992 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6660,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,Z5216,Z1120,Z1120⟩,⟨(R Z1976 u104 104),Z6038,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,Z6704,Z2764,Z2764⟩⟩,⟨⟨Z276,Z4202,Z276,Z276⟩,⟨Z1337,Z5474,Z1337,Z1337⟩,⟨Z2210,Z6256,Z2210,Z2210⟩,⟨(R u60 Z2958 60),(R Z7341 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z529,Z4498,Z529,Z529⟩,⟨(R u29 Z1479 29),(R (R Z5637 u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2335 45),Z6438,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3316 u124 124),Z7547,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4771 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5826 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6562,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1152,(R (R Z5257 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2038,Z6092,Z2038,Z2038⟩,⟨Z2785,(R (R Z6856 u68 68) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z318,Z4316,Z318,Z318⟩,⟨Z1365,(R (R Z5498 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2240,(R Z6312 u80 80),Z2240,Z2240⟩,⟨Z3041,(R (R Z7445 u80 80) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z551,(R (R Z4549 u63 63) u127 127),Z551,Z551⟩,⟨(R u93 Z1498 93),Z5693,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2393 45),(R Z6468 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3355,(R (R Z7681 u64 64) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z927,(R Z4811 u8 8),Z927,Z927⟩,⟨(R u100 Z1753 100),Z5858,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2557 113),Z6596,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R Z5286 u103 103),Z1194,Z1194⟩,⟨Z2152,Z6148,Z2152,Z2152⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7069 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),Z4377,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1396,Z5536,Z1396,Z1396⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6354 u88 88),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u60 Z3072 60),(R Z7480 u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4624 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5728 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6498,Z2473,Z2473⟩,⟨Z3422,Z7728,Z3422,Z3422⟩⟩,⟨⟨Z982,(R Z4838 u8 8),Z982,Z982⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5964 u68 68),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2612 113),Z6630,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R Z3990 u8 8),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1281 93),Z5420,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨Z2871,(R Z7200 u80 80),Z2871,Z2871⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5583 u63 63) u127 127),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),(R Z6402 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R Z7507 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z767,(R (R Z4691 u63 63) u127 127),Z767,Z767⟩,⟨Z1606,(R Z5794 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z6528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R (R Z7817 u64 64) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4876 u8 8) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R (R Z6000 u68 68) u104 104),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3688⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35205 ok35205)
