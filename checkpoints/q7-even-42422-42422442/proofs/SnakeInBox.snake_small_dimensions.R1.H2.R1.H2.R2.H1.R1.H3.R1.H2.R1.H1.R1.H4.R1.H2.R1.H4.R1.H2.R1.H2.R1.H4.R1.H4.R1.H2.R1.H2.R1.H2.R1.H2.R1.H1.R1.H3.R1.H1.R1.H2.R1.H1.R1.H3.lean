import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s34042 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 9076680864566774104072) (lf 57349)) (node (lf 794641) (lf 139646433034307) (lf 1153055660864077932) (lf 794641)) (node (lf 1153027620231151800) (lf 8264916049926136627228) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 8265060179407863906358) (lf 1990819) (lf 1990819))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 1044913185855504398) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 105562780467216) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 123156845821996) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930605) (lf 123153624596564) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361898509) (lf 107212048072720) (lf 972867685371740196) (lf 44531361898509)) (node (lf 134702591025331) (lf 79173159387152) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 16107143280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 828747553654112278) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870386017198226) (lf 13087801408) (lf 1153040265016705092) (lf 963870386017198226)) (node (lf 499755) (lf 9371756720948718764056) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 95663149350958) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 138004547862608) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3440955) (lf 8560262102494514708488) (lf 1597587)) (node (lf 1351717) (lf 1080981569252753494) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7896017197248293535772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 918839885421969472) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3359083) (lf 9002839851673342902292) (lf 13624254603)) (node (lf 12819226791) (lf 8855211853688846254096) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 12080283700) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 1130504670667014152) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422740499) (lf 864774695835664408) (lf 9003074048749571244070) (lf 3422740499)) (node (lf 31339772698647) (lf 7895909108658213191704) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 9371756731943835041836) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975031351) (lf 1130537657895387172) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972893717) (lf 864785690951942188) (lf 1062958370958999622) (lf 5972893717)) (node (lf 1466523) (lf 9371810764144247308312) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 9371954891426951331886) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 1130537662458789992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 7231952416195958210572) (lf 13221568645)) (node (lf 127005875298439) (lf 5756068777307456864272) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166964805) (lf 9371810766343270563868) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 112155823800392) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3187075) (lf 738672807629848598) (lf 112709673787531)) (node (lf 16174817453) (lf 810727103401459728) (lf 16174817453) (lf 16174817453)) (node (lf 130856783528134) (lf 112163071557696) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856946281) (lf 698140415009931276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83417800140907063963435012) (lf 774708756574732316) (lf 1107986671322398776) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 10201563160) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603545) (lf 7896125292435443646508) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815065) (lf 1130533261190987832) (lf 7986815065) (lf 7986815065))) (node (node (lf 119309428007049) (lf 1080962877555081268) (lf 1044953867785797712) (lf 119309428007049)) (node (lf 12953559221) (lf 1143997876692221976) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 918833285130944564) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 1130538762775740532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 1153051256375050252) (lf 4764917767)) (node (lf 59926403964965) (lf 6346382602065745772560) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 1144000075715477532) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033582820) (lf 1008918473160163404) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980976582794) (lf 684626310546522128) (lf 8781623039076013375510) (lf 7527046286980976582794)) (node (lf 8929043885775664726162) (lf 8855301925681393827856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396644407632368042000) (lf 123158993305676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248952557) (lf 1071941932995690510) (lf 17248952557) (lf 17248952557))) (node (node (lf 3691192343) (lf 1008913529384468508) (lf 7969885260326791331908) (lf 3691192343)) (node (lf 35737953542169) (lf 7084333434206809341976) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687640) (lf 810743596075876398) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347548) (lf 1130538759554515012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 990878240020267148) (lf 1008913531800387648) (lf 9003056061838852423768) (lf 990878240020267148)) (node (lf 1040447) (lf 10469572636) (lf 1040447) (lf 1040447)) (node (lf 843877) (lf 8855401024664405458996) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 675614716265152520) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8560181037701221892104) (lf 1106053)) (node (lf 4362313745) (lf 1008918473160097859) (lf 1153056760912593012) (lf 4362313745)) (node (lf 680003) (lf 6641611578635998052380) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1008906380411404342) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3440993) (lf 8707908115977032499214) (lf 84122371432583)) (node (lf 25841409253391) (lf 117657408552976) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 105564793733166) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 139646433460308) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140957193) (lf 79173159247888) (lf 1098968476817162276) (lf 1140957193)) (node (lf 101716973625493) (lf 9371954874934276915216) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 783720897994670124) (lf 1761367) (lf 1761367)) (node (lf 16443654324) (lf 1062934734277804054) (lf 16443654324) (lf 16443654324))) (node (node (lf 1253401) (lf 14362001475) (lf 9076843027138708570180) (lf 1253401)) (node (lf 417835) (lf 7896026202248525037592) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1144009971320029230) (lf 1826971) (lf 1826971)) (node (lf 141304358904001) (lf 17181139024) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8707908112678497615880) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 1080987063388209187) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026932878448541828) (lf 9371756723147742019612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 1080969471202066496) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217674763) (lf 3408241) (lf 891794095449096212) (lf 42334217674763)) (node (lf 16040583343) (lf 7084333429808762830864) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 12080611380) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 137997836746760) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 882806687403638840) (lf 14161191059)) (node (lf 65424633258023) (lf 9371648634557661675544) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 864785692092792876) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 1130522264866586662) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972893705) (lf 94563637682220) (lf 8560262136579375169606) (lf 5972893705)) (node (lf 9224227824150015983770) (lf 1080947480969412632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 819754093865517108) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 140754334580840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 882782498147827724) (lf 11074183301)) (node (lf 1035927981061849222) (lf 6641512492847125954576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 1080949679992668188) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1144026463994478664) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3416479) (lf 8560172038198548529174) (lf 95117487743109)) (node (lf 131954281660588) (lf 9371756716550672252944) (lf 131954281660588) (lf 131954281660588)) (node (lf 130856783495310) (lf 131954281152576) (lf 130856783495310) (lf 130856783495310)) (node (lf 1657386792662171752) (lf 882790748511567884) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516071190675) (lf 810733699330375708) (lf 8707908139066776682552) (lf 99516071190675)) (node (lf 135801968320663) (lf 6715389545532692463640) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 9371864818334892130348) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 140754334187576) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850667656) (lf 105557948653632) (lf 140751984590928) (lf 972878684850667656)) (node (lf 12685058205) (lf 9371909843336049639448) (lf 12685058205) (lf 12685058205)) (node (lf 2089183) (lf 1080962874132201524) (lf 2089183) (lf 2089183)) (node (lf 3260687) (lf 7305541231908302716936) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 8707691943194918322190) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 7084252365015470014480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135164195684672269221896) (lf 9371909845535072895004) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16108036324) (lf 8265105227498765598796) (lf 16108036324) (lf 16108036324))) (node (node (lf 3154255887) (lf 702640711203520528) (lf 8707908120375079010326) (lf 3154255887)) (node (lf 29140480991253) (lf 79170474934288) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 14362001492) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395719213236274) (lf 140754333843470) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838659591) (lf 89620667662364) (lf 9076689904751377694788) (lf 5838659591)) (node (lf 11511056563710617616408) (lf 7895990173451506008088) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15034163352) (lf 9371756733043346669614) (lf 15034163352) (lf 15034163352)) (node (lf 114852565098911132447113276) (lf 138001997496390) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 105564056027200) (lf 9076861052532334362712) (lf 188431)) (node (lf 12819292335) (lf 123155772080156) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9371954894725486215220) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1153012773199069192) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1153030365385375752) (lf 1597573)) (node (lf 10625756967207180632080) (lf 112163273277516) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1728707) (lf 7527055294175667142684) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 963875879145504832) (lf 7852564549) (lf 7852564549))) (node (node (lf 79174032212100) (lf 3162467) (lf 1153051256509267982) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 139647641436176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 123156980039726) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152652) (lf 9372026976508780085344) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10035389073414974177288) (lf 702645109250031640) (lf 9076861023945032040484) (lf 10035389073414974177288)) (node (lf 6936804533563976614036) (lf 85772107743256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 8855220876281263800364) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800691) (lf 828752501791981604) (lf 8523800691) (lf 8523800691))) (node (node (lf 48929945346069) (lf 16107462768) (lf 9076861041537218084932) (lf 48929945346069)) (node (lf 1548459) (lf 9371765728147973521432) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 8855355985369596788782) (lf 1663131) (lf 1663131)) (node (lf 141304291786944) (lf 1130533263338471512) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 9003074032256896827400) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1144037461594194016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 9371765730346996776988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 963875881695756352) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217674757) (lf 3506545) (lf 140747421122580) (lf 42334217674757)) (node (lf 8781505959233624260750) (lf 8264925050528321617936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 112162400469046) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 1062934733338279944) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 1080947480969371672) (lf 891813886658396216) (lf 1220629)) (node (lf 101717107957927) (lf 100065759117336) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 864785694777147436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 140754334040102) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715094462613) (lf 94566322036780) (lf 9003056051943247773766) (lf 101715094462613)) (node (lf 4362575901) (lf 7896125281440327368728) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 9371765743541136310324) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1108015261108060268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 972854491232206860) (lf 1006706695)) (node (lf 3154468875) (lf 7526956208386795044880) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 7896125283639350624284) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 139646433132616) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 3539325) (lf 7969885235038023893014) (lf 112711552868493)) (node (lf 131954281644176) (lf 819734302656217104) (lf 131954281644176) (lf 131954281644176)) (node (lf 44535388905489) (lf 688200) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107241) (lf 1062934733606715404) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 85766739353628) (lf 9003074058645175894072) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 774702704428941336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 8855446056262632734764) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 138001863278660) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269899) (lf 105564055699520) (lf 140753058463824) (lf 1269899)) (node (lf 4362592303) (lf 1080947481775046680) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 8855355988668131672116) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 6789068426640514777096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 7969876223440722624526) (lf 13355835527)) (node (lf 11611234445) (lf 8264843985735028801552) (lf 11611234445) (lf 11611234445)) (node (lf 7181279307) (lf 1080949680798302236) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 1008918475039309900) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 1153051257046138902) (lf 9731956871)) (node (lf 64325255864357) (lf 79173159288848) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 17046683732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 1130504671472320532) (lf 16577880275) (lf 16577880275))) (node (node (lf 118207768879251) (lf 1144000075715338268) (lf 1062957271447371844) (lf 118207768879251)) (node (lf 106115288703129) (lf 6715425574329711493144) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 9371765740242601426990) (lf 778323) (lf 778323)) (node (lf 14093884496544365527102) (lf 1062958374113345606) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 237593) (lf 1144019866924638272) (lf 9003074085033454960744) (lf 237593)) (node (lf 1581121) (lf 6420241642551826022428) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 7527136373262611120182) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 8560117987306438590472) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 1071931485487497224) (lf 1597575)) (node (lf 1351843) (lf 131952334995540) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 6715425576528734748700) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 918839882737614912) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3178857) (lf 1153003977911222292) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 7084324422609508073488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947084) (lf 100067638165556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1067481769849749676) (lf 698134917183275016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 878296495538143256) (lf 891803991053746214) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 7084252369413516525592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 810742496564248620) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 1130522264732368932) (lf 8523800663) (lf 8523800663))) (node (node (lf 31337759301641) (lf 17047249022) (lf 1153055658179723332) (lf 31337759301641)) (node (lf 1564843) (lf 7896071238244798824472) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 95665833803822) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 140754334449752) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 8559928838321111941132) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 131954482577520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 7896071240443822080028) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 9371954901322555981888) (lf 7986798663) (lf 7986798663))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 1153049057888632852) (lf 81000834017446539126980612)) (node (lf 12953444497) (lf 6715425569931664982032) (lf 12953444497) (lf 12953444497)) (node (lf 13624729743) (lf 131953610063926) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 140747891343368) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 107212585271320) (lf 972878680488017976) (lf 46731190542357)) (node (lf 105015777091735) (lf 10201235480) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1080958476085690412) (lf 1777753) (lf 1777753)) (node (lf 9372058511608756486326) (lf 138001057972280) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119309428007063) (lf 1008901984982138926) (lf 1153051260267364422) (lf 119309428007063)) (node (lf 8389107765) (lf 9371864807339775852568) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 8265006135112823734324) (lf 8523604055) (lf 8523604055)) (node (lf 3260681) (lf 140754334613612) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 8781695091172493295628) (lf 1543626759)) (node (lf 11745452171) (lf 8855121781696298680336) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 9371864809538799108124) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258185) (lf 1144037459110920264) (lf 7047258185) (lf 7047258185))) (node (node (lf 112711552966797) (lf 3441023) (lf 1062931982679932950) (lf 112711552966797)) (node (lf 12148170899) (lf 864770298124697616) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 1015880) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194345) (lf 85221681266702) (lf 16175194345) (lf 16175194345))) (node (node (lf 810731505810817156) (lf 107212853379100) (lf 9076897063737167347768) (lf 810731505810817156)) (node (lf 31339772813337) (lf 774702707113295896) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 9372026947921477763116) (lf 6510288921) (lf 6510288921)) (node (lf 1040507) (lf 1062957274601717828) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998020038557708) (lf 963875879145463872) (lf 1108019656671526992) (lf 10478164998020038557708)) (node (lf 516151) (lf 95667980976156) (lf 516151) (lf 516151)) (node (lf 1153045214564942040) (lf 1008905279020630068) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 7969660047360073564168) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3359067) (lf 891790796914212878) (lf 1122313)) (node (lf 15906218149) (lf 94567664025616) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 105564659515436) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1144026463994871884) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 878307490117713936) (lf 828752496758816804) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 918813497142902800) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1130531059751780372) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 11678277678) (lf 8560262135479863541828) (lf 118209782145171)) (node (lf 105565532897432) (lf 810731501447970840) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 8265006131814288850990) (lf 1827037) (lf 1827037)) (node (lf 141304358887647) (lf 138003205521488) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 204817) (lf 5637734467) (lf 1153055660595642472) (lf 204817)) (node (lf 17248559295) (lf 774704902646890524) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 864791192335286326) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 7969876220142187741192) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 1153029265873731592) (lf 155653)) (node (lf 794689) (lf 112155823800387) (lf 1153056760375722092) (lf 794689)) (node (lf 565315) (lf 8855211860285916020764) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8855355989767643299894) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143286557491204) (lf 3318163) (lf 1062927584633421838) (lf 9740205143286557491204)) (node (lf 130303739076749) (lf 9664266256) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162635) (lf 131952938975276) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722466349) (lf 1144037459110920276) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140973577) (lf 1008895936393117712) (lf 1044925280483409956) (lf 1140973577)) (node (lf 103916265447589) (lf 1143993478645710864) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974708232082422267924) (lf 139654083887216) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329169461) (lf 1130522263792844822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 1335368) (lf 8707908145663846449220) (lf 7896026202252887867526)) (node (lf 1007677) (lf 7084369463003828371480) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 963865983540854830) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 138005084799056) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 8707836055084459556872) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 1080981565829988419) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 8264952078723155656732) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 9371864829330008408128) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3285391) (lf 7305793440084505690132) (lf 11476787339)) (node (lf 11745419407) (lf 774698309066784784) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 117659824472116) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 1130511267736879112) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10109185075051545919507) (lf 878307490654584856) (lf 9076861025044543668262) (lf 10109185075051545919507)) (node (lf 65424767508519) (lf 8264843990133075312664) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 7084369473998944649260) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421719) (lf 1107975678689460260) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 878307491996762156) (lf 1098987168514834502) (lf 31337759285257)) (node (lf 2056371) (lf 918817891968155672) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 9372026949020989390894) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 1108013062084804712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 828739302619283468) (lf 10000375941)) (node (lf 819750800901554310) (lf 83572547584016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 85767544700956) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 963882476215304264) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 3219847) (lf 828744800177422358) (lf 95118293049483)) (node (lf 16174653585) (lf 8264952072126085890064) (lf 16174653585) (lf 16174653585)) (node (lf 122059348295822) (lf 12885590080) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946257) (lf 738675560435449868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980732527781374738436) (lf 774704902311346204) (lf 8560262128882793775160) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 139648178307096) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 8265060173910305767468) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 1130534360702631992) (lf 7986815033) (lf 7986815033))) (node (node (lf 828746454143238280) (lf 98964368547892) (lf 1062968266563715152) (lf 828746454143238280)) (node (lf 12953559213) (lf 8265105198911463276568) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 98961684234292) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 140754334679156) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1153055654421626892) (lf 4765048839)) (node (lf 59926403915789) (lf 6420169578360718196752) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 8265105201110486532124) (lf 57729796874249) (lf 57729796874249)) (node (lf 131957033582820) (lf 1080976068271833164) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046286980775231620) (lf 734170311808974864) (lf 9002983967960930648086) (lf 7527046286980775231620)) (node (lf 1482805) (lf 864770301614358544) (lf 1482805) (lf 1482805)) (node (lf 12396716465226405969936) (lf 131955086458956) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952553) (lf 1130534357884059662) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 1080953531236483100) (lf 8560181070686570725444) (lf 5838675991)) (node (lf 4362543157) (lf 783709902878392344) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687640) (lf 8264952088618760306734) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050675347516) (lf 140750642962500) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282651873428) (lf 1080969474624847936) (lf 9076843038133824847960) (lf 990895282651873428)) (node (lf 12953575607) (lf 112160655638556) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 9371909858729212428340) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 8707538817509052563464) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8707754990291166740488) (lf 1138821)) (node (lf 6509797393) (lf 1080976068271767619) (lf 6509797393) (lf 6509797393)) (node (lf 1614019) (lf 6715398554930970476572) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1144014369366966326) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3473761) (lf 9003056021156922195982) (lf 84122371432581)) (node (lf 61026049810471) (lf 123154966773776) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 11677532206) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823949) (lf 1080981566635507798) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361882121) (lf 107212048400400) (lf 1107975676206120996) (lf 44531361882121)) (node (lf 134702591025317) (lf 1080943083728535568) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 7527055302971760164908) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416615604) (lf 1130534358420930582) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1677910037) (lf 15033720928) (lf 1153049061109858372) (lf 1677910037)) (node (lf 11585104751533025017898) (lf 8264961083723387158552) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728715) (lf 918829987132964910) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 17181925456) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 9003056017858387312648) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1080987066810892384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357547602052) (lf 7084369465202851627036) (lf 125357547602052) (lf 125357547602052)) (node (lf 9003074085041038983332) (lf 105561438453824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3441009) (lf 8560181044298291658772) (lf 24740957921293)) (node (lf 16040452239) (lf 783705504831881232) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097464516) (lf 139650057355316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 1130522262853320712) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 83568521404440) (lf 7969876246530466807864) (lf 14161207443)) (node (lf 65424633159703) (lf 94568200896536) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 7896071249239915102252) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 1044926383417786406) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5973155865) (lf 1008900880973979692) (lf 9002983994349209714758) (lf 5973155865)) (node (lf 1548349) (lf 83571205799960) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 8264961099116549947444) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 1071986464089030764) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8560172032700990390284) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 6715299469142098378768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 85770229055516) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 117653516222536) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3441021) (lf 8707745990788493377558) (lf 112709673787525)) (node (lf 131953073684624) (lf 7084369458605781860368) (lf 131953073684624) (lf 131953073684624)) (node (lf 1071978770662473870) (lf 12885917760) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171728) (lf 85221547048972) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 99516339626131) (lf 864780749122306076) (lf 9003056044246666379320) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7084324427007554584600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 1080958476085788716) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852466233) (lf 891820488761327684) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850651272) (lf 918839888039215168) (lf 1062977062656868432) (lf 972878684850651272)) (node (lf 12684992669) (lf 8855446045267516456984) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 98964368588852) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 630578719991365640) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 9002839848374808018958) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 702640711539064848) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 99135754527523827993837576) (lf 8855446047466539712540) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1925227) (lf 8855401037858544992332) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 878287698908119056) (lf 9003056025554968707094) (lf 3154239499)) (node (lf 64324987412517) (lf 963849490866438160) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 15033172052) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 698140415546802196) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 85770229014556) (lf 1153030369411907652) (lf 5838921751)) (node (lf 106115288719541) (lf 8855220865286147522584) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 7084369475098456277038) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1130522267014070342) (lf 2089087) (lf 2089087))) (node (node (lf 516119) (lf 105561438314560) (lf 9076897081329353392216) (lf 516119)) (node (lf 17114325175) (lf 131951865233436) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 1080962874937835572) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 7231952413996934955016) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 972852292208951304) (lf 1138823)) (node (lf 303139) (lf 1144026463994478659) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 783712102706954268) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1008911876090298432) (lf 7852564517) (lf 7852564517))) (node (node (lf 83572078723204) (lf 3195235) (lf 9076897040647423164430) (lf 83572078723204)) (node (lf 11142328850567594852390) (lf 6420241635954756255760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 131953073193006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 1144037459111149664) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 79724190736521) (lf 878287699444989976) (lf 1153055656032239652) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 6346382606463792283672) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 7084360466799689891884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896983) (lf 1130504672546062372) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910025) (lf 1335420) (lf 1153051260133146692) (lf 1677910025)) (node (lf 1548443) (lf 864774696171208728) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 918829989817319470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291655872) (lf 1130537661385048152) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 9076861008551869251592) (lf 4630618117)) (node (lf 1026919682161262724) (lf 1144037459110920259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 864776895194464284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 9371909865326282195008) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3359091) (lf 8707836061681529323540) (lf 42334217805837)) (node (lf 12953444525) (lf 8855220860888101011472) (lf 12953444525) (lf 12953444525)) (node (lf 8707854107422429315212) (lf 12214501430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 1130533257969762312) (lf 17114718443) (lf 17114718443))) (node (node (lf 46730922074131) (lf 1080971123154092056) (lf 7969885253729721565240) (lf 46730922074131)) (node (lf 101717107957911) (lf 105563317338136) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 9371810775139363586092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 1130511270958104632) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507029) (lf 107213927448620) (lf 9076843028238220197958) (lf 119307280507029)) (node (lf 8389140541) (lf 8265060162915189489688) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7527136372163099492404) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1108015258960576620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1044912086343876620) (lf 1543577607)) (node (lf 11745468587) (lf 684626313834856464) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 8265060165114212745244) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1080981565829988424) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 3359103) (lf 8560181045397803286550) (lf 95118293049477)) (node (lf 1466419) (lf 8264961079325340647440) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 14362001480) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363565) (lf 1107970729880502284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99516339626117) (lf 918820090991370268) (lf 9076861034940148318264) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 7895981166252251250712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1008900882853265452) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693418338057388088) (lf 1130522266879852612) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1286173) (lf 105558753960000) (lf 1099008059235991632) (lf 1286173)) (node (lf 532543) (lf 9372026936926361485336) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 918833288352202804) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293461) (lf 7231790284410349322248) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 8560172033800502018062) (lf 11208417415)) (node (lf 15906218155) (lf 8855139796094808195088) (lf 15906218155) (lf 15906218155)) (node (lf 5167996939) (lf 1144000075715805212) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 9371954907919625748556) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745239183) (lf 878300893047848976) (lf 9076897045045469675542) (lf 11745239183)) (node (lf 64325255864341) (lf 1143993478645612560) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972369477) (lf 123159664394326) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 85222083919892) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834823) (lf 1144021518205829148) (lf 1098986069003206724) (lf 100615582834823)) (node (lf 105565532897460) (lf 7084360455804573614104) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 7527136368864564609070) (lf 778315) (lf 778315)) (node (lf 115457101795695841518534718) (lf 1130534361642156102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 237585) (lf 1144021520621748288) (lf 9076861061328427384936) (lf 237585)) (node (lf 4362575929) (lf 6641602571436743295004) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 7896071254737473241142) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 8707691939896383438856) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1098953083654373384) (lf 1204363)) (node (lf 1368227) (lf 131948912214083) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 810733699665920028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241477) (lf 7896125303430559924288) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3211625) (lf 738671708118220820) (lf 2885804043)) (node (lf 11745452199) (lf 774698305577123856) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939107644646129676) (lf 105565196386356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994217999302828) (lf 698139315229851656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 79724123619464) (lf 783715955561054232) (lf 1044926379995037734) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 702645109585575960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 8264952087519248678956) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800631) (lf 1044925283906158628) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945346057) (lf 783720897659125804) (lf 1153056757691367492) (lf 48929945346057)) (node (lf 1564827) (lf 8265006119719660945432) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1144009971320127534) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 1062977065811017832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 1152999579327774732) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1144046257687216240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777927) (lf 8265006121918684200988) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 1080969472007602240) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000834017453136398098436) (lf 3424633) (lf 9076861015148939018260) (lf 81000834017453136398098436)) (node (lf 16174817455) (lf 7084360451406527102992) (lf 16174817455) (lf 16174817455)) (node (lf 14966907023) (lf 12214829110) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 140754333794312) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801155093) (lf 1143997876692082712) (lf 1044936275599687736) (lf 46732801155093)) (node (lf 135802505339063) (lf 117657945423896) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 94566322077740) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 1130522266074546232) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 864790095440904244) (lf 9076897071433748742214) (lf 101715094446217)) (node (lf 4094009373) (lf 963853888913047576) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 8855301945472603127860) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 1130538762373087342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 9003056020057410568204) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 684626316519211024) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 963856087936303132) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584161865) (lf 131949717749832) (lf 7584161865) (lf 7584161865))) (node (node (lf 6346382602072256233604) (lf 3473791) (lf 140747555340310) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 7527136352371890192400) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 17046683720) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952559) (lf 1044920335231418382) (lf 17248952559) (lf 17248952559))) (node (node (lf 810733704834072708) (lf 963856087936163868) (lf 1153055657374416952) (lf 810733704834072708)) (node (lf 3825655861) (lf 9371720692151699734552) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 1144008871808827436) (lf 5973286937) (lf 5973286937)) (node (lf 2089211) (lf 1130533261996294212) (lf 2089211) (lf 2089211))) (node (node (lf 103914386137229) (lf 963877535526600768) (lf 140753863868496) (lf 103914386137229)) (node (lf 8523341879) (lf 98966515908636) (lf 8523341879) (lf 8523341879)) (node (lf 140752589668572) (lf 1080962874132299828) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 8559955857719852957704) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40133315338245) (lf 3391835) (lf 7969885230639977381902) (lf 40133315338245)) (node (lf 12684992653) (lf 95667175669776) (lf 12684992653) (lf 12684992653)) (node (lf 1925323) (lf 11543314476) (lf 1925323) (lf 1925323)) (node (lf 62129722712141) (lf 1008923970718318676) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 79169669586960) (lf 882795692287361060) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 9371864802941729341456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135043605) (lf 131956428636256) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1062934734143586324) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145159) (lf 12080930868) (lf 8707836088069808390212) (lf 118209782145159)) (node (lf 105565532881048) (lf 8264952076524132401176) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 864786794288775214) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 127553751547984) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 532505) (lf 117653516124227) (lf 1153056760107286632) (lf 532505)) (node (lf 141300197728441) (lf 7527046286976412385308) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 9371810780636921724982) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 8560172030501967134728) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 891787498379329544) (lf 90119)) (node (lf 1946361873) (lf 112163272949836) (lf 9076897093423981297774) (lf 1946361873)) (node (lf 581699) (lf 774704906136551452) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1008906378532257846) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277830) (lf 3375457) (lf 8560262105793049591822) (lf 9740205143287027277830)) (node (lf 8707709974640019669132) (lf 112159850332176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921869) (lf 11543740460) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792233005) (lf 131949717749844) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898505) (lf 1080953530431176720) (lf 1062939679261327396) (lf 44531361898505)) (node (lf 103916265447573) (lf 8265105194513416765456) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 17046683772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443654372) (lf 1044920335768289302) (lf 16443654372) (lf 16443654372))) (node (node (lf 963870386017198214) (lf 13691543628) (lf 8781695121958818873412) (lf 963870386017198214)) (node (lf 516147) (lf 7527091320773662916632) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1008901980485648430) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 135250333057104) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3506491) (lf 9002983960264349253640) (lf 1089541)) (node (lf 10773348927599370608674) (lf 117656066375747) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125358017388738) (lf 8855247889082935050268) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547845) (lf 963875879145603136) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3342703) (lf 882786896194338836) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 9371720687753653223440) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 123157382692916) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 1130512367248523272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 83567716098072) (lf 9076897053841562697766) (lf 10134659219)) (node (lf 65424767508503) (lf 8855139800492854706200) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 8264961094718503436332) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421687) (lf 140754334023716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945329673) (lf 94562832375852) (lf 1107994367903793222) (lf 48929945329673)) (node (lf 1400987) (lf 963853888912949272) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1144009971320455214) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 1130538761970434152) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 8560117989505461846028) (lf 11074117765)) (node (lf 1035927981531652258) (lf 6346364587667236257808) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 963856087936204828) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1008918473160097864) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 3375485) (lf 1153022669743390742) (lf 112710479093899)) (node (lf 16174817425) (lf 8855247882485865283600) (lf 16174817425) (lf 16174817425)) (node (lf 130855441318030) (lf 117660629778496) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856913489) (lf 828747552983023628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840616371656237060) (lf 878296495806578716) (lf 9002983986652628320312) (lf 83418980840616371656237060)) (node (lf 135801968418983) (lf 6420241640352802766872) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 8855355984270085161004) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986683961) (lf 1130537659237564472) (lf 7986683961) (lf 7986683961))) (node (node (lf 972861642219094152) (lf 1080963977066709046) (lf 1098997064119550032) (lf 972861642219094152)) (node (lf 12953559197) (lf 8855401009271242670104) (lf 12953559197) (lf 12953559197)) (node (lf 1827031) (lf 963869282075738164) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 140754334695542) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 738668409583337486) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 6641530507245635469328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 8855401011470265925660) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638249700) (lf 112158508220492) (lf 15638249700) (lf 15638249700))) (node (node (lf 7527046286980976582788) (lf 878285499884830736) (lf 9076770944255903072278) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 9371810759746200797200) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396716473473078755344) (lf 13691224140) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1153054011731837160) (lf 1130537656418992142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175955) (lf 1080949679992627228) (lf 8707755023276515573828) (lf 3691175955)) (node (lf 3825639449) (lf 7527055291976643887128) (lf 3825639449) (lf 3825639449)) (node (lf 14564376728) (lf 8855247898978539700270) (lf 14564376728) (lf 14564376728)) (node (lf 14020088513050675216444) (lf 140754334285892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 990895282651873420) (lf 1080969471201927232) (lf 1153049062452035672) (lf 990895282651873420)) (node (lf 12953575599) (lf 10469670940) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 8855446060660679245876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244321) (lf 1153003977105915912) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 9002902895471056437256) (lf 1204357)) (node (lf 4362280977) (lf 1080976073842098252) (lf 4362280977) (lf 4362280977)) (node (lf 1630403) (lf 7084333436405832597532) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 918839882200711232) (lf 7047258149) (lf 7047258149))) (node (node (lf 684626317392527492) (lf 3490145) (lf 9003074035555431710734) (lf 684626317392527492)) (node (lf 34637770711055) (lf 131951059927056) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 112161863598126) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823917) (lf 9372026971011221946454) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435957261) (lf 1143993478645571600) (lf 140748494864420) (lf 5435957261)) (node (lf 134702591025301) (lf 9372026932528314974224) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 783720898799976492) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443539636) (lf 1107970730551590934) (lf 16443539636) (lf 16443539636))) (node (node (lf 13745439023113) (lf 15033172035) (lf 8781713136357328388164) (lf 13745439023113)) (node (lf 1564861) (lf 8855256894083166552088) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 7896125293534955274286) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 1130531064315183192) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 9076842994153359736840) (lf 4630585349)) (node (lf 125906229502117) (lf 1080987063388209219) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 7896026204447548293148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1144019866924777536) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 3457393) (lf 1044916484390387732) (lf 42333143965709)) (node (lf 96218744414351) (lf 7527055287578597376016) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 105565330604086) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 1044920334828765192) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161436819) (lf 107212584943640) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 95667712540696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 8265006130714777223212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 1130531060959739942) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 1080958476085649452) (lf 1153040265150922822) (lf 48932092846089)) (node (lf 4362575925) (lf 1143997876692123672) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 8855256909476329340980) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 1099008061853302892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 8560181039900245147660) (lf 13221798021)) (node (lf 1400875) (lf 7084234350616960499728) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 1144000075715379228) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 123151745450056) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 3473789) (lf 1153029266813255702) (lf 95118293082253)) (node (lf 1080969475363537040) (lf 819734301850910736) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 53331750395977) (lf 139650862661696) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662138960) (lf 1044920335097200652) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657349) (lf 864776894858919964) (lf 9076843020541638803512) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 774702703623634968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 94566322176044) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 1130512371275055172) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286299) (lf 918839882200670272) (lf 1099005860212703312) (lf 1286299)) (node (lf 1564735) (lf 1008889887736987672) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 1144013269854912564) (lf 6510288977) (lf 6510288977)) (node (lf 3424531) (lf 8559919828922833928200) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10134610055) (lf 3473749) (lf 7305793436785970806798) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 7526974222785304559632) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 99135754527527676485861384) (lf 1008892086760243228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 9371909871923351961676) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 10939924496) (lf 1153049058022850582) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 1008885487811231760) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 16107044948) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 738675560972320788) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 107212853706780) (lf 972885277557784644) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 783709906368053272) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 819750794525327406) (lf 761939) (lf 761939)) (node (lf 14093884496544902529086) (lf 1044943975603830854) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 516111) (lf 107215269625920) (lf 1153055659521900632) (lf 516111)) (node (lf 17114325167) (lf 10469998620) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9372026952319524274228) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 828737103596027912) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1044909887320621064) (lf 1204359)) (node (lf 319523) (lf 117653516222531) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 7895990175650529263644) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1080969471201968192) (lf 6778560549) (lf 6778560549))) (node (node (lf 83572548509830) (lf 3309923) (lf 675621313334919188) (lf 83572548509830)) (node (lf 11142328842320922066958) (lf 6641602564839673528336) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344237589254090412032012) (lf 11677958190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855504637150434525356) (lf 1144046255204171888) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956877) (lf 10939990040) (lf 8707691956389057855526) (lf 9731956877)) (node (lf 9002857885867424759956) (lf 6420169582758764707864) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 810742495758942252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 90170356006948) (lf 7986896951) (lf 7986896951))) (node (node (lf 3825410071) (lf 1597564) (lf 9003083072441500418116) (lf 3825410071)) (node (lf 2056381) (lf 7527136356769936703512) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1008901980485746734) (lf 1810525) (lf 1810525)) (node (lf 1157564758318907584) (lf 1130538760896692312) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 1153051256106614792) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 131952335093872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 7527136358968959959068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 8855446067257749012544) (lf 7449927751) (lf 7449927751))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 8707908119275567382548) (lf 80999653353768227677749252)) (node (lf 11745468561) (lf 783705508321542160) (lf 11745468561) (lf 11745468561)) (node (lf 1062970472097415308) (lf 117659958689846) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943791) (lf 1130537656016338952) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801122323) (lf 83571205496856) (lf 8560181064089500958776) (lf 46732801122323)) (node (lf 135802102669491) (lf 10201137176) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 918828887084433452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 1130512370469748792) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 95662343831587) (lf 1153049061244076102) (lf 101715094462601)) (node (lf 4094074925) (lf 8855355973274968883224) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 864790090139303988) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 1130538762238869612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3539273) (lf 1062926485121794060) (lf 2617319431)) (node (lf 11611234443) (lf 7895891089861657165840) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 8855355975473992138780) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 1144031961552699464) (lf 7047274569) (lf 7047274569))) (node (node (lf 112710479093893) (lf 3383707) (lf 9002902903167637831702) (lf 112710479093893)) (node (lf 3691421747) (lf 819734305340571664) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 15033172040) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194349) (lf 140754333827084) (lf 16175194349) (lf 16175194349))) (node (node (lf 702645114753925252) (lf 918841536836894748) (lf 1153051259327840312) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 8264916047727113371672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 9371954890327439704108) (lf 5973385241) (lf 5973385241)) (node (lf 1693417238545760312) (lf 1044942876092203076) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1946329101) (lf 107215269298240) (lf 1108015258624950352) (lf 1946329101)) (node (lf 8523358271) (lf 1143997876692549656) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942040) (lf 9371864822732938641460) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277079) (lf 7305577260705321746440) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 8707745986390446866446) (lf 13355901063)) (node (lf 12684992677) (lf 702640715028725776) (lf 12684992677) (lf 12684992677)) (node (lf 1679563) (lf 95669054717996) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 1080976069077368908) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 1153055655092715542) (lf 11745222795)) (node (lf 64324987297813) (lf 918813494458548240) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 131955757547606) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1130522263658627092) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879239) (lf 11544059948) (lf 1107993268392165444) (lf 118207768879239)) (node (lf 864792845495992472) (lf 810731500642664472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 864786791604420654) (lf 680011) (lf 680011)) (node (lf 141304358953199) (lf 140750777180230) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 532509) (lf 112161125400648) (lf 1153051262549065832) (lf 532509)) (node (lf 1441187619047702584) (lf 6715389547731715719196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 8265006136212335362102) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7305793433487435923464) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1107960283043332104) (lf 1335435)) (node (lf 1400995) (lf 8322187331) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7527082315773431414812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 8265060184905422045248) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3309929) (lf 828743700665794580) (lf 9597722763)) (node (lf 11745452175) (lf 7527046280379342618640) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 12080185396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 698140414741495816) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 810731499300347928) (lf 140748629082150) (lf 1204243)) (node (lf 1499191) (lf 7526974227183351070744) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 8855247897879028072492) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 1130531060825522212) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677893641) (lf 810742495423397932) (lf 972886377069412422) (lf 1677893641)) (node (lf 2056383) (lf 8855301930079440338968) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 8855446057362144362542) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 1130533264412213352) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 738667310071709708) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 1144046255204073539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 8855301932278463594524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 9372026958916594040896) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3449251) (lf 1153051256911921172) (lf 86321394720907)) (node (lf 16174669969) (lf 810727102596153360) (lf 16174669969) (lf 16174669969)) (node (lf 16040648847) (lf 139650191573046) (lf 16040648847) (lf 16040648847)) (node (lf 9372026984762366017710) (lf 698136016963354636) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801187861) (lf 10940022812) (lf 1062950674377605176) (lf 46732801187861)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 1144008871808401452) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913369) (lf 1044936279022436408) (lf 7986913369) (lf 7986913369))) (node (node (lf 119307280490633) (lf 878307492533633076) (lf 1153055658313941062) (lf 119307280490633)) (node (lf 8389107757) (lf 1080947480969510936) (lf 8389107757) (lf 8389107757)) (node (lf 1040479) (lf 864790092823658548) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 140754334629998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9003074034455920082956) (lf 4764852231)) (node (lf 1417261) (lf 9371630615761105649680) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1080949679992766492) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 139646433460296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 8560262110191096102934) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 864770298930003984) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 13690896460) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 1130531059349127182) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 810733705035423876) (lf 1008895937198424092) (lf 1153056756886061112) (lf 810733705035423876)) (node (lf 4362543159) (lf 6641611576436974796824) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 7084360467899201519662) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 1098986069473263684) (lf 2056435) (lf 2056435))) (node (node (lf 121506572181645) (lf 1008911880586788928) (lf 140753998102608) (lf 121506572181645)) (node (lf 516143) (lf 100066027552796) (lf 516143) (lf 516143)) (node (lf 140752589668568) (lf 98964368687156) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 8707529810309797806088) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3440987) (lf 8560181040999756775438) (lf 40133852274697)) (node (lf 15906349229) (lf 98965710602256) (lf 15906349229) (lf 15906349229)) (node (lf 1663115) (lf 112161729380396) (lf 1663115) (lf 1663115)) (node (lf 68726792478765) (lf 1080981565829988436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 918813493921603600) (lf 8560172045895129923620) (lf 9346855575561)) (node (lf 101716973740197) (lf 1008885487811330064) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 15033401440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1130537656821645332) (lf 8389566517) (lf 8389566517))) (node (node (lf 819738705199775878) (lf 12215148598) (lf 9002983993249698086980) (lf 819738705199775878)) (node (lf 516157) (lf 8855247886883911794712) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 9371810776238875213870) (lf 1810635) (lf 1810635)) (node (lf 140204310388927) (lf 138004279394384) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 794649) (lf 131948912115779) (lf 9076870070726705397868) (lf 794649)) (node (lf 17248559293) (lf 774704903452196892) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 100063880216630) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 8707745983091911983112) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 7969885227341442498568) (lf 77978150488493595035746308)) (node (lf 6509797401) (lf 963882476215304259) (lf 1153056760509939822) (lf 6509797401)) (node (lf 614467) (lf 9371720694350722990108) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 100063880314934) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143287027277828) (lf 3408225) (lf 9002983963562884136974) (lf 9740205143287027277828)) (node (lf 1433647) (lf 9664364560) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 139649520484396) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 1144046255204073556) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435957263) (lf 1080943082922860560) (lf 1071946878650286116) (lf 5435957263)) (node (lf 134702859493557) (lf 1008885489690476560) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400518164) (lf 7084333445201925619756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134706416615604) (lf 1130531059885998102) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963870385950048390) (lf 13691805772) (lf 9003056050843736145988) (lf 963870385950048390)) (node (lf 516139) (lf 819738700702728216) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 95665833705518) (lf 2056415) (lf 2056415)) (node (lf 141304358904033) (lf 138005219033168) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1153040260990173192) (lf 872488965)) (node (lf 10773348923200854310916) (lf 1144031961552699459) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112163408068740) (lf 810733703155580956) (lf 112163408068740) (lf 112163408068740)) (node (lf 16443547813) (lf 1008911876090396736) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 3375473) (lf 8560172037099036901396) (lf 1155085)) (node (lf 12819226767) (lf 6641611572038928285712) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 131953475846196) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 85221278613512) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013707411) (lf 918817891968114712) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 30239992635415) (lf 702645113075236888) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 7527136367765052981292) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 1130504672680280102) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410057) (lf 918841537910636588) (lf 140750776565830) (lf 3825410057)) (node (lf 2056363) (lf 1008889885857742872) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 7527091336166825705524) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 140753058881640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 8707691942095406694412) (lf 13221601413)) (node (lf 1035923583015338118) (lf 6420151563962208682000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 1008892084880998428) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 112158508154952) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 3391869) (lf 7305793441184017317910) (lf 86321394720901)) (node (lf 105564794618000) (lf 810727106085814288) (lf 105564794618000) (lf 105564794618000)) (node (lf 130856783528078) (lf 123158187999296) (lf 130856783528078) (lf 130856783528078)) (node (lf 13577312605488510992464) (lf 1130504670935449612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321931657363) (lf 783715955829489692) (lf 9076770962947600744504) (lf 86321931657363)) (node (lf 135802505322663) (lf 6641602569237720039448) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 918828890305691692) (lf 5973401673) (lf 5973401673)) (node (lf 7852597337) (lf 1130538758749208632) (lf 7852597337) (lf 7852597337))) (node (node (lf 972878684850667668) (lf 1144014369366499382) (lf 1108004263508508752) (lf 972878684850667668)) (node (lf 12685058221) (lf 963853891463200792) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1008905279020531764) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 6789032397843495747592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3375445) (lf 8707610878401625505806) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 6715317483540607893520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135754527527676485877828) (lf 963856090486456348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16108036326) (lf 1144026463994544204) (lf 16108036326) (lf 16108036326))) (node (node (lf 1171471) (lf 734172510832263184) (lf 1153040261929697302) (lf 1171471)) (node (lf 64325255864371) (lf 918813493921644560) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 139651667968076) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 140747891392526) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 1080971123422527516) (lf 9002902928456405270596) (lf 5838659603)) (node (lf 4362543129) (lf 783709903683698712) (lf 4362543129) (lf 4362543129)) (node (lf 123159866687640) (lf 810743598760230958) (lf 123159866687640) (lf 123159866687640)) (node (lf 14020088513050138345532) (lf 108862053679174) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8117414155484147122316) (lf 1080971125838446656) (lf 9003074076237361938520) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 117658213859356) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 1008905280899776564) (lf 1892581) (lf 1892581)) (node (lf 3277089) (lf 738665111048454152) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 9076689871766028861448) (lf 1335429)) (node (lf 6509764625) (lf 112158508154947) (lf 6509764625) (lf 6509764625)) (node (lf 1663171) (lf 783712101901647900) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 105558754000960) (lf 7315693605) (lf 7315693605))) (node (node (lf 684626317392527492) (lf 3514795) (lf 9076861011850404134926) (lf 684626317392527492)) (node (lf 61026049777679) (lf 9664692240) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 117659421818926) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1080987064193646688) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5435957257) (lf 1144021517400522768) (lf 9003074047650059616292) (lf 5435957257)) (node (lf 134702322458773) (lf 1143993478646038544) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 7895990184446622285868) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 140754333909014) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 15033983072) (lf 9003074065242245660740) (lf 31337759301653)) (node (lf 1548467) (lf 819738703387082776) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 8265060175009817395246) (lf 2056395) (lf 2056395)) (node (lf 141304291786976) (lf 1062968269717995608) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1153049057083326472) (lf 1409392645)) (node (lf 810742502000967812) (lf 1080987068958376032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 819740902410338332) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8855401031261475225664) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 3482023) (lf 1062930883168305172) (lf 42334217707533)) (node (lf 131403384938639) (lf 783705505637187600) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 12214403126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 1130531058946473992) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 1080953530968047640) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 98966247473176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 8855301941074556616748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 1062940781927301158) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84122774184073) (lf 1080971124496269356) (lf 8707908146763358076998) (lf 84122774184073)) (node (lf 4362575917) (lf 918817892505059352) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 819754096549871668) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1099008059705819244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1153030365653811212) (lf 1105927)) (node (lf 3154485291) (lf 684626313029550096) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 918820091528314908) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 8322187336) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 3506557) (lf 891795194960723990) (lf 112710479126669)) (node (lf 131954281660560) (lf 7527091316375616405520) (lf 131954281660560) (lf 131954281660560)) (node (lf 62127843418185) (lf 13690830920) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792527921232) (lf 1130531059214909452) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516339658901) (lf 878307490923020316) (lf 1153049060304551992) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 7527046284777389129752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1144008871808499756) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338862825560) (lf 107762542051396) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1269907) (lf 918841539252813888) (lf 1108013059601662032) (lf 1269907)) (node (lf 4362592311) (lf 9371954879332323426328) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 918833285667848244) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 8707502788712033533960) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 882783597659455502) (lf 11208351879)) (node (lf 11611234469) (lf 702640712344371216) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 9371954881531346681884) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 8855446073854818779212) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731956875) (lf 13087408144) (lf 9076861016248450646038) (lf 9731956875)) (node (lf 31339638464533) (lf 1080943082922901520) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 1015892) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 1130493676355878932) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615582834835) (lf 1144003926019784732) (lf 1044942872669454404) (lf 100615582834835)) (node (lf 106115288719513) (lf 9371729699350954491928) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 8264961095818015064110) (lf 761931) (lf 761931)) (node (lf 14093884496544902398014) (lf 1130531063107223622) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1288081174635397134) (lf 1144019869408149568) (lf 1153056759033544792) (lf 1288081174635397134)) (node (lf 1144019871287656622) (lf 139648446742556) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876131) (lf 1144013269855338548) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7969822176946659196936) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1062924286098538504) (lf 1335431)) (node (lf 352291) (lf 123151745450051) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 8855220867485170778140) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906709733) (lf 105561438355520) (lf 15906709733) (lf 15906709733))) (node (node (lf 83572548509828) (lf 3342691) (lf 8707538824106122330132) (lf 83572548509828)) (node (lf 11142328850567594852366) (lf 6715389541134645952528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827885064449117683724) (lf 139649654702126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218401956012) (lf 129752774959212) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9731956873) (lf 774702703288090648) (lf 9002893904764476096550) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 6641530511643681980440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 7527082324569524437036) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 137999715794980) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893719) (lf 17046986878) (lf 9076897070334237114436) (lf 5972893719)) (node (lf 1564851) (lf 864774696976515096) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1080959575597416494) (lf 6510321749) (lf 6510321749)) (node (lf 141303352131776) (lf 140751984877656) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 1153056753664835592) (lf 4630683653)) (node (lf 1368103) (lf 131949717749827) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 864776895999770652) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 1008911877969543232) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000833945388945089052676) (lf 3375481) (lf 9003056024455457079316) (lf 81000833945388945089052676)) (node (lf 16174669997) (lf 9371729694952907980816) (lf 16174669997) (lf 16174669997)) (node (lf 16040681671) (lf 123157516910646) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 1130538755527983112) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 83571205759000) (lf 9002902921859335503928) (lf 29139004497941)) (node (lf 105015777091751) (lf 112160387203096) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 1008900880974020652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 101165472284728) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307280507017) (lf 95662344003630) (lf 9076861042636729712710) (lf 119307280507017)) (node (lf 4094074909) (lf 918817895189413912) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 7896071253637961613364) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 140753327317100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 140746884251660) (lf 4764803079)) (node (lf 15772000427) (lf 8264825971336519286800) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 918820094212669468) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161893) (lf 123153624596552) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552835717) (lf 3408255) (lf 1044917583902015510) (lf 112711552835717)) (node (lf 12282405043) (lf 9371765723749927010320) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 16107044936) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363561) (lf 1130504671069667342) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 810733705035423890) (lf 85767544659996) (lf 1153052358839484472) (lf 810733705035423890)) (node (lf 1515577) (lf 8855211858086892765208) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1080958476891324460) (lf 6510288969) (lf 6510288969)) (node (lf 1024123) (lf 1130531062973005892) (lf 1024123) (lf 1024123))) (node (node (lf 4093878285) (lf 963875884313002048) (lf 140753326932048) (lf 4093878285)) (node (lf 4228309039) (lf 94568469331996) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 963869282075836468) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 666607517010395144) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 9002893891570336563214) (lf 13356032135)) (node (lf 11611185293) (lf 9371648630159615164432) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 98967589650476) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 9372026965513663807564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745222791) (lf 864770297789153296) (lf 747687703466000420) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 8855355968876922372112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 14362312790) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1044920335634071572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782161559) (lf 13087637548) (lf 140750642348100) (lf 118209782161559)) (node (lf 101717040857240) (lf 7527082313574408159256) (lf 101717040857240) (lf 101717040857240)) (node (lf 12765696389844770111562) (lf 7896071250339426730030) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358953183) (lf 140754334302278) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 794653) (lf 112155286896707) (lf 9076897090125446414440) (lf 794653)) (node (lf 141300197744825) (lf 7084324429206577840156) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 8855301946572114755638) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 882780299124572168) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 140746615816200) (lf 1597579)) (node (lf 1466531) (lf 139646433132611) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 810733700471226396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 8855355995265201438784) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3342697) (lf 7969822183543728963604) (lf 11476770955)) (node (lf 16040452267) (lf 774698306382430224) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 112162266251316) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574827) (lf 1130494775062216712) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 864780748853870616) (lf 8707836071577133973542) (lf 1543675923)) (node (lf 31339772796967) (lf 702645110390882328) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881991) (lf 810742499248603180) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 1062939682415673380) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 878300894926897196) (lf 1044943972181082182) (lf 3825410069)) (node (lf 1466539) (lf 864774699660869656) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1008901982364893230) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 1099005862830047336) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8560027917512914272268) (lf 11074084997)) (node (lf 100617059360903) (lf 139646433460291) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 864776898684125212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1144019866925105216) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3539321) (lf 1153055654958497812) (lf 95117487743115)) (node (lf 12953428113) (lf 7527082309176361648144) (lf 12953428113) (lf 12953428113)) (node (lf 16040845455) (lf 12885491776) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 698139315498287116) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122309) (lf 13087506460) (lf 1098979471933440056) (lf 46732801122309)) (node (lf 135802102669479) (lf 131951596797976) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 918828887621337132) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 1130531062167699512) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 98961684193332) (lf 1153056757825585222) (lf 119309428007061)) (node (lf 8389107741) (lf 83571205898264) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 9371810779537410097204) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 1108019659154571380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 9076861010750892507148) (lf 2617434119)) (node (lf 24741897609229) (lf 85771570872336) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 85770229153820) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957033582820) (lf 963882476215369804) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7527046280383705464964) (lf 3539327) (lf 8707836062781040951318) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 8265006115321614434320) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 117661435084876) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177961) (lf 1062934733740933134) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 1008892084880957468) (lf 891820483728162884) (lf 1237015)) (node (lf 3825655833) (lf 6715398552731947221016) (lf 3825655833) (lf 3825655833)) (node (lf 15034163414) (lf 7527082325669036064814) (lf 15034163414) (lf 15034163414)) (node (lf 2056427) (lf 1130537660042870852) (lf 2056427) (lf 2056427))) (node (node (lf 846763051944411276) (lf 1008911876090257472) (lf 8707908156658962727000) (lf 846763051944411276)) (node (lf 8523341871) (lf 105563585773596) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652184) (lf 1144013269855010868) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440927) (lf 1153002877594271752) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3473755) (lf 9002902898769591320590) (lf 9739988966106397196292)) (node (lf 15906218125) (lf 100065222246416) (lf 15906218125) (lf 15906218125)) (node (lf 1679437) (lf 11543412780) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1080987063388209236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973581) (lf 79170474893328) (lf 891802891542118436) (lf 1140973581)) (node (lf 101716973740181) (lf 1080943082922999824) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 139653010145376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 140754333892628) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 12886237248) (lf 9076770969544670511172) (lf 963853893275631750)) (node (lf 499763) (lf 810731504132325400) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 918829986596061230) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106334) (lf 129752774836304) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 532497) (lf 8322089027) (lf 9076897092324469669996) (lf 532497)) (node (lf 17248559289) (lf 7895981168451274506268) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1144014369366540342) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 9002893888271801679880) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p34042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3afe2e084c29d7b1ecc3cd884108613a9e7538ac70df62b02753c6fd0e022c023f5c0810fd6230c3da4e99a43e2262469c4050862020442088c10f6521ae46988d510cd1f060fb8a5e8f53118c2248ea48f433d141778efc8f3f13f432bc8cb09cb22f443544e18eae485a251c6bb01f2130a13ec40b044b0104215420b8dea0ea205dc6030eba1bc42c940358da6187c348869308fe097413e84a90176082c3ad87790eea4b1c0e884e50cb6195c25185cb0e1a0b8c01a8ecb0f520c2c7618213044a1fac3cf886309c203ec083810f1d7a1e8474c40358cb61f043a1827903a200d407d810d01fe042476c8ea70f430aac03280f8806b0b8c12e80350f3e218c27087a11e2922ee0fa8a808f83196c12e8f85021a09e401a879f10c61382251c61f0da61a44349827d04161d6c96383930742102c3cb870d07fe09e425147a99da61d0c76244e5894a187c386840b0c3e1b4c33c84e50e0a17cc32f92d51e3513961e383a108161a7411086c911561ea445d84e50f2e0ffc25144e588161be42eb85390eaa0d5c251d2f30621082e3c884a30f1d02ee30f86d30d2209f4254840b0d26097423f820b0b96128c3c8875b0eea4b1c0e781d10e1a1c142f9860104f21aec32f82cf01f61f047668f1b1ef600c427288630f3e1efc05d80b903aa026477b8edb009603c401147c185c600d43cf886309ca3b2c7c28f150e861e8601892f51e6e1fb418687a11de61f040ea80ba806b0b8c3f58eed1da63b0c3a182130c1a3b14115830d006a3afa776c7eb0f7e0b8c97a8f230e863c441868eed03aa00bc05d52f5842600c4306822aa5e7012c21552d5809a10aa251c78b0e0a17cc15986bc841748343698797057e2fac67d820b151909f630f86d30d221a4c251875b0ef64b5496f827d04e60ea4377c6ef0e094bc64608798a5df235440e52ed87a20fd2975c8cb0ea24ba63d488baa5cf166c3b052e588061072971c7e925c3230442052df8b02164425647a78f4e20fa96ec00501714b6e1918cae844f084c1134c33986607ec58d47638eae1d8a96cc1d514bd4b5e0fa8a4ca5ab187c36992d384fe1a4a968c06d09853bae78281e91db51d863ab87609d3b29540b58a4a9d373bac74e818b1d353bae0ce81931dd54b363ab83b90ec51bb631f865e89474b34369861f0d261a443c785d325a61b4c3c785d30ba24a3c30f84a30e0a1d7437652cd8da6187c34892d10f1e16ac96652d18c3e1b4c348869325a21604969c59104fe12b2968c6d30c3e1a4c13f877b0eb6187c36986910d264b24377928d0b561e5c1e182730751088e1098222a59f100c305845508394b2630f8704a58f187c369849f094a4b249668779258d4b363c792cb8b82175a964c6d3259217443bc878ea593187c24f84a5258f1c14376c6ed0b254b16177860d006a08a2072c12502a90386070800b01c94afe3ad85c70e5a1e022b7c3bd0d0a1d9a24ec5c3257d125e24b856f09394b0e2cb854b0b9d4b062d2867f242d4afe3ad878b257b0f9c3c152bba4d21f7a0aec1f91649055e23d875f0b921acc3c183990ced025e0ab800d02b9025604b800901294ae60338094a56f012c21352b5800e1e7c3ce52b3a4222212958c3ed0f094abe30d8424a55b183411352ab84360cf412447d38fe205043d2c7a50fa54aa6291843ca54f086c3228246a54b028c15680f8a547193437583410e694a8616f83a8a53f0b5c1a6529d809605628e3d1c7227244ec3a09140a38f471c8e08745239d471e3a68743238d4a6e09281828f0b1d6c3c2481b9146206a94cc40b0432013401152978c42129421652958c520134214483d910620f2949c8c30fd54a4637587348fe71e9c3f940a583a20292150c2a105360ea2947c5ab251b11d4256528b8036061a944c75b0496192c3278784a50f193c1245285824a05f23ebc5ad0fad4a0e2fc8706a4cf073493352818eb6172435d8782a4ff086c328824aa4fb1e2471b527b916a1f02932c1cd24c949e641d87d191461f4293bc5ad18ad49d63758704a4e7230c41c52718ca20922937c88510e3235443848039192200a936c8c7110d49ae43888d5118921de4478876a4d31ea443a52678b5e49961e281e4a41b16bc90652639072230c44d52618dfa0ee43b2525f8ce21a4a92ec8a70d9522b617c88d311aa203a334c5e70e61199e33385e70cd1229e46988d5114d1eae3d588aca4770eec91d525ba422231292cc8d7118e492a92bc1f315e5492e1db924aa4ab0e7c158525381aa0792928c21d043e0ea2927c3631b99493623c8592a44b1d5c91247b18f622054196524b8eae16a437e8764a49348cc1fa524787660ebc69d481191922042922c40f0822164a921c53f09d21402920c4e90a2948fe90a86cea47b1a04134523b8b521a043b3523985ae48de12983c7075148d63ab83630dfa0fd43b19233918e20b2918c4f10b2548be1e4922d829e078a915c1ff15dd48a60f281e107920562913c2d5065948962d48764a447189421552218fd2487e46087f4a43b237c419c3f50f5f1ebc41948918f3622442f2521b8ee2236c406c8af1019486614b88a71013235440452178d961d9c90ac8a9118f232446347db91aa1f6a909c8dd0fc7223c3f1521191aa234a907c8d311aa20aa906c1cd01b21f5e1e581e48f5b1eb43eb41e3839a078a905c47b0981) (ReplayFast.packedGroup 6 0x50163218664a8071b6433144c988ea164a262c4c50b0a13229a2c057031a047c9a253d783724f5a9a2c32b0a1e4d149cd5401837a229601e80928d4f1a9c3ff882911494ffe30d92f2a797102c9e553fd8f0e4fee2e185daa7f3091c9fbc0f30129207646a881d07154fd632193c0a7e709f487d53f18be219829f7c6eb0e5d4fb688393990e654fae0d3938aa7d317848f553698a1e0c949b453e786424e6a93cd27902854dfe031937f27354f9610d9270a7c706bc049537fa6fe1ffa9f0c06327354ebe0c5909aa2074ebc88153df8dae1bb20a1c033023e13e40ea8142a7bb102c21547c780c6046408b903d20ca026414791eb01da1f1c42253dba64641929ecc321047910b6205842c860b0c141bd53d78a4e0d040c053d5853a0ea29c5d38b01054f4e23a84c6810b085404253d1a4720b429e7c335067609ea9d7d3af0ccd4f36321840d26954f2e023842aa7930a8c95353c78bea17dc01153c5880a0cac31c939b27034e0442443478c2e0d1a216c04708594f0e25384a10b254f0630d865ea77f020c014909aa77b18f4202831d06824e6c86087ff0a1a20a44258432a553103432092a8a77718d48f553b9853a09cc051825a868f1b7c3304345868a0d1c1d453b79186224c2f253b58c864e8a9d9d09b27630c3438553af8dc644329d4c83911864ea29d6c30d2757067484d53a99086485a97ac643010f185c33040858c764bd2000c0850002021a9d3c33f04914a6e0d8929aa5e7102c97953a5a6de1a429d1c61b0cc94e86321939f881a10f20edc1db02b54e760168610a737085431e823ca557191495553998eea44329cbc40b0c3610aa9cac849270208ea9c5c7bd26ff20a44259216a6b70a94953511981f64d6c88c937f1fce01ac87f844d27294dfe081845120ca01c487f5119a6b6013c9bf8fe700d6019c034806521fe430487b911920ca03ec9c59395a2024d9c884874921f24e4e0e08094a6ff4414027810320ca01bc038806d21ee446487f90c125aa230444c865d0d7e1b04883910d0a6a4dfa9c5c215080a1434219884911061ff444e823b0cba0a3c35f938aa723002400c9222a717441c9bf910ca6b7441402790fb27163f9c016845d02064194037807100da43dc88c90ff21821b9c0c9935aa71f18cc0cd8083221a1ef43dd88291106227c3fe865d0d7e1b049bf910684f709ec13883a8a71b4a44884538b80ce01949c4d0c1270f07a483245358a6a1ffa9c2c30d02b14e0e39987350c8e12729c0c8830ff91e6e20e879b106d1b9e10a84430806197435f86c1220e44349bf87f70ffe230c41488931072212c20e84330c7219ec284910b0bca191c3ba86e70e5d4dfe10a823d26c208ec18e910b050e4df6323877526164dee2fc86bca6f309fc06f847f095243ec016841ca6ef00240098607220a182c13f90fb0952037a290c5210a3a164a9bad2e111314dce07d80292136049401690fb08164d740128f171e2a040c832809d0046087c10e937307520a9c991537384f6076c99753718d264dbe2fc87048c23100c30884f7083d14d6414884b23d5089620682248a6714cc2c18534a6db1bac3128602a6d713e420f53698c720c6c0b653678c4a09f29b2c40b2445000e029816d0006020a9b1c19301054d861959346a6bf1d343a390f9061a44229aec02b004e40f218dc31b108d18e631c850f08654d6e44e808326b3220c3dd5357836e4d56033809286a71934035843c86a30d441cb8352a6a700ec089931ea6a31864332534f80b2026400352c584264b129a3c215268d1fe63fc87c7916a1f1a9a6c5ff0be64d2e292843ca6930034004817ca68f18cc02f823ca68b05b43fd831b91461f5218bc31b071e0c5a938c07724e14d0e2e085daa6831724356877ea5030fb4940533fa67a36f41de8d12a67b0ecc1d683af1a3d061601d808d0026037a0c0c185002a0602386c219008a08ba384c47509851a6e38685eb0e111a5e34d85e90d2d4cee3ab85a5015e15bc342933984d24cde4668805915e201299ac6fd0e0238aa999c24f052d4cc63148234a65f027406d532d83f207fc5ce532b83f207fc48f532987d20d2a993c5e70bd21af290dc2970eb2486a992c829113d44fe89f91cd23821d2c89d51198c6218cc88c513fa27e47143a49138a27f1d343a3913ea647027407c53218b8a164a98fc09d01bd4c763ad87928e6f1bac38547338e6617cc39b52ef87164bbc462442d895210b298dc1f904022f2a125c64f04954c662d592ca82bb057410281f316494c1e2bc9306a62f17042eb93078afa13022efc201260d17762ef85790bb94c562d692caa627237c413c38b106a209a988c32d11b2205e45e8816a61f1c7c986c71917214c2e32387750e614c26205862508594c1e0fc81f316454c1610081f903fe2e6a981c7310e5e0d242975301839a079297fc3e50d794bf60ff81f903e62c6297dc09d01b94be60e881cd01b94bde10e82550045234e02b88d2a5eb0c8c11e479b8f364b5642091eaa58f005c30152178c7a47ae2028430a28f102c212514385521dec35e4f379e6e1d243a391469e6f45643a691ea9e47101403184329e37102c020842c9e230b5c1d44efd86320dea779c10f0212414a776c1b725713b6e39f873d22853b6602581549da708540c9832b00fe08f4762d21f0f653b0e095851d09e1)) (q (ReplayFast.packedGroup 6 0x1f5445187fb0f724d1c03f90f7043601dc3289271048e0cc415182a5025e419426380fd08fa40f40238022884b3f9c001910308ba43ec20584652202114487f86590caa10b4885873b221218949c8855f085610f42e0800d0be613c4212442d8816440c326843d00e201dc83290f70f761fd446087b300fe446407e8621085a40f23ddc215047a08ec18e828f27d9066e0018fe72206117487d845121fe1194880819b21f119ee46488688337102c88187490e86442488593910a46193421e40039fce4a4487b8055252243dc3dd867b0336000c8808fe722061d043a3910b221214ac37590c12446426c9af93b121f6182c016938f220a187c38352918f7619ec001942b2201488e8818029034a1ed446188391126510c87d4ebd8d821972449c4030c164daa3ddc67b0336142400191011fce440c87f84050c62015c21988431082230c46088390f661d1c88481a52136440c3a0910b276243ec305802d0106155420f419b8cf6000c8808fe722061d043a3910b22124434375889321ee18cc02a819b21820d04948930b0c9a441c87f9395080a4194036929b21363af40d2419ba2061d0488587472212224c87b805503361eec0d28083213600b49d890fa8f77440c44990f70c661ef43dd88291106212c3fe9347063a4a4432690ff080a5092449c64f067e4a4233dc0030cd7508c88044318252164a186d37b0e5d092e18e832b27ca43da001d1031fce092c28484310a46442c29290c10e8643e478b8f150e76442418690f726c20cac3fa87fb1182228c3d987d50326000a186c21b00ee1944938824706620a84183869a849710c47f3824b28320c32254c215051e08ea186c66b04963f9c88184a922161cec884940f061a1a6a254c66b08624ddc860807504963f9c3268341275612a2335c43126ee430403a824b03723f9c88187b50f7a1eec9ae88c31052220c87b88931072227c3fe82150c6608f418e929b0306426c00680292752442c20691030e2a1cec884866b244643ea335d1030806182c20e85e50cba11fc33586bf0cf6441430f8690a7531934a03539989f64de6201841ea6ef4de48858fe704964ddc881873b2212064c04184a9005217cc2f393b2a6f33f9c9bb84310c9a064c25453778862103488187bb11061ff49ae90f7042a18cc9b0823b268e442c18e864d0e664e64883828f20ca01c421e535d886218e620680770ca210f2125d10321f250547f3863900aa014c02890f721824194151824a8c7310c432686391fce069c254c431081a3f9c8818001010603ec016802926ba43ec84d92b7087a12a49bb91188c733f9c881863900aa014c02890f721824194151824b282918e621891030f76220c3fe8639282a1934881938d287e0c741a4910721ee18bc9b9c215047918e621886392181211e10a863327b118e63dd88830ffa10348818743221619349c6831d268e43dc03b843c88633f9c87f80570862440c31884050c721424219884111821ecc9df884911061ff442188c31072211c293937322161cec884910d07fe4de487b8215047a0c749d68374908f3f9c87f80570862440c31884050c721424219884111821ecc9df884711461f5486093a922161cec884910d07fe0dec1bc830d063a426c0c68002a75343047f390ff00ae10c48818631080a18e428484331092220c3fe93a921ee085411d819327b519ce33993b8a7b70a1c8818631080a3f9c02b8433108223043d98843118620e4000808301f600949ae943701d24f6a9dfc189037e4efa31cd0ff086218e4a105379867a0de231cd379221643fc2188fe700ae101431c850f108223043d9819301062cec01481bf21354de687f937927ae10c2a17c3ff06f14eae94d93aaa72b08549dd828f27294de687f90c11fce064ca1984311fce015c8818631080a000404180fb004a00b4014935d21f6426c9d891090c1244341ff810320ca4b5404e88c1106e22649bc865d220a1afc36087910eea441a9d4c21b067e193c124824500de0a9426244319fce015ca1890f91fce069c87c942f21ee10c48608fe700ae4ea49b9cfe700ae10149b9800101060024a1b935c88633f9c02b91030c6210149f387ff105210c2a17d0f91fce015ca17943b218150be87c8fe722060664a0a90f91fce015ca1788290f7a020c01690fb22061d2488494438dd651063128704a87f440c3a49109221a1baca1ec7750e5d50ee039942f10521ef40d39372a87303f4040537380ae4dca218c84b0861092e039821b0692092aa1bc0fb1fce440c009937726f244629c6d1030e924e32a1ac61f24e950ce7f3805728631ef4414942f9096440ca16c63123d550a6a149102a847508c88154178436505aa15d103043649c419f9428834b00a40d28082a8531d04885542781ea008a9b9c00126e6020aa12c50d0865508e3a690f8a46316ac21e801508ea17049185421a182507e0dc8564a83b1d24884541980aa506410d90f6a837144443ac57710ea22f443e541980aa014c87b90c1282f0cf493854158e86442aa09c071273d504639d910aa7631bac31293b0a74f193c9d3540fa13600a4a06c19d01054c963de93250cb910968818f171e2a1cec88691090ba618942c984750849502e35d92b0a81306fc2b24191823e06440b648a5837622929e6c075279912ee25d8592a80f103403a852b0879) (q (ReplayFast.packedGroup 6 0xd32001c16d00c243fc01a806321ee000c02c8067060a43e419e9349012505b603090ff006a018c87b8059000606d418290f880c3000c02c8061220206dc2124133836a4ae2030c05922061d343a0874721f2442c884852b2545016602c90f900064304881816d00c204cc87f419180d2086c1518246830b15f4263416d806a000c02c90f9220604ce0998185220104cea118059800604cc03490c100b209240b640598006065c88081c1026601a410d90c100c2016487f90650ca24fe20b6c003032e44040e0813300d2086c8608035081a19449388247063a22940498095087a0a1c9fb909b007603ec2849065023e40f40b680990faa06440764197800604cc0cd94288323228c3e44133a182064411e9101032e430487b813303210ab608b80f8826708f48808003026606ec84d82ad00be00d403581e910d20242156c003008200ec15690fb24f240f2156c0032206009402090fb054f11644494133847a4404001805f006a01ac10a80032206024c04a8041022e43ec83284590265092600188a5275d08f600181e920ca079608b93928323440c87c86e7218243dc87c910300be00d40018185811a5052099c4030006440c012803d0076426c81e811f11264d3c9788836816b00dc449408d881a148c1a940358006440c87f81e5006a113422191010f7643ea01ac1e503220624881833b21f200d48808741221644341a0942e806b0cec87c81e50322062488190ff0c6210140018f171e2a0a9c286909b0f7643ec01b93d722161cec124910d221243dc1ff837906f60ce419983070752023407d8119022e1f1c81e9065220e075404c86db053e19d4164803504ba441405a81850f8a1e9c20e408d867643e48818191031207949eb910b0e764424001910d07fe0dec183837906660ce412490f7042a143484d87bb21f600dc153806721fe101478b8f15011a132411e803b0db6419481e91072776026442188c3026509260f2833b21f2000c881873b22124434033819103123c5c78a821b067a0de41bb824304920fdc1fd83010c960ab219dc1e50322440c87f863106be0c1487b853527350c16881874d085644020f2c191218207949d7423d8322062488190ff0c62101478b8f15075249443399105030a1e6a0f2c191031243fc00191031e2a00f419d9101047a110c87d840b26ce442421385690e9216ac87c910d272622941828119002a07940aa433ba2061d349af90f90fea443211ec003007a43040c88189220643fc3188f171e2a195487b823d21f24f14885910d07fe0c141bc837b05ae0cec1d4879d01f61f1c88386470db61dd433a829f0d791e760018f171e2a023426480650db6131232ac003007a43040c8818900d22104046451b8af2107e2be84c2826700dc41c879d083e04cc00344c9859e48dc168447987d248e2182c3fb0609064687f80032206064423c9101089a1d343a090f9221644340dd819b21ee4ef4a174479832243fc00191031e2e3c540de8479088643ec2059367256e44242b285690b561cec2df910b0a3613220cdc069033511e60c882a7000606f488190ff0c6211e487b823d21f2143486093c52216443432a88c111320ffc1bc837b0676440c78b8f150cba1afc42593d1059d212e86080031083045c9c347ff90521ffa3fac3ff06f5143600181bd007a440c0338125270a442439d910b0682149c94d423d854e440c31884050e921d0c884910b221a1baca1a9105047a430442387ff1052212c44f84330cba14243608e99220d08f61538003037a440c3188067024a149c11e8e991182441c44c8ebc88f3000c0c88069280110ae3a1910b0c9e149c1a4938c847b085420287f5108208f4219831d0a12060a18dc47909610a9e00191030c0a182c9f94191a20643fc0018f171e2a426c2158fe70e821d1c8859109221a0644a1781b5218207a41ff906506e6019408b830706020c6c15393d4863703e41639323059e028c37082848323440c2268631080a0c741a090c10a1a064418d84329fcf10ac87f8003220644047f3844321f64e4c08b87bb2711446623a84b09fcf000c215910103822cd20c2c0031e2e3c5423f8491030a40f274cc647287921a608b90648ff73a6432e47bb80824d5a335c67124150ab61d482ad098910ae215866a8dcf1d348804655a20618c496a442ba1f2440c87f80030856110c87d9367283910ae87c910321fe18c421590c10caa43dc10a8743221614d411e831d22061d2488486eb0a4e4e3432cc5e70e091956001842b2182440c03390f90ac250520c2c11904f606122b0c21b06924a1a215d0f9213643fc001811f0caa442c21590f700d2193c2b04655880a4da22b0c21b048e0a8c9c3442da6ea1972215d1030c62000c9e288470e92442c3ff910910524d9c44f90fb0c1600dc373943522090cc623a84c08497086c124824706620a820cdc21b274d000e7f3910300061174228846521f643fc880840b0336013c02a805321ee4304328934a83373f9c881800308ba43ec20584652202114487f8f171e2a066c12581bf00964adc21585eb0bce1894884842d0a465042216d2310ac1092e0cd8fe72206000c232910108a243fc12581b9084b14942b2424b9fce426c014819b2206000c22e90fb08161194880845121fe3c54860811f031a1094284851f0a461464885824b02da) (ReplayFast.packedGroup 6 0x112c8ea424b850209dc118870d0bce17a417e824b0542004c122825b066e0ea2140c30305014b061908b30885b10b48f55263a5ca498c32e52bf84520b8c34d4037806e0bbc11452bd80be0c849b952b989ca15da95bc62704654abe16b83e9069d4ab62bc8530a5571874a0252a581a212ba951c171025d4a6e30e8230912f505c8a947f3807218543e982ef107e1fcc11447d389f24de2210c06701210a06140822e826704cc87741918c5208ca017c421005e475408c905f0fa647a40c890bb03aa173444b414380820ce2017c14300ce1084017908f012200ec82f80ff1505050e0a190eea52b417c85d81df01fe4b62944c6db240549fe1ff9202918708a488847ef84ba09dc41491108fa710840c890bb0fde04648ea905f0fa6454c0e08b35031643bc3dd9191095e1234667483b807e08ba3e9c1912176067c210802f211e1f4c59a47ef805e423c04a87d3836e12d2210d1d5005e10848f4845f088e114c8f991b7232201ac9d0861b220621243e7c5c527a5108621091f30f4b3af49014421889211548db919100d601049b3809323fe07043a49152832300f40a190ef035e4d520a2c06b0121050e017813383d2423a05ac00b01f100be08b8065032200bc08b927d004a00fc01e803b222242ec82f8615012a4e4c0c481b722a643bc17781d5023e1f4c114402f822e01948f49295217600bc8f98197224602d48c8803709f249f401f803b2222417c30a8095031204cc8a982ef04521fbc3e881d5028904ce30a84f9006e100c10a813321de047c02f81430f9e1e943e880070fe220ec11380a9084100be8f4811700ca4a248a9802f0323464405ac041012100be94a90bb24fe417c0178191022e116427c860b016a49f4461883f007e1afc3f992032222089c94bc3ff04ba0b4294ac11700ca4a4601e8090832318b4319819122454a263a691e8a50f1d248ff527f807649f608b927980ca024293bc2a301f149c60a783c90b5e078a440c10d150912d60f490ee834b01540d244af895e15f425a441b806e106a157c2af1101232646488a0a4c30b8c04b4b2380661234430c4e310c6218493992e11645494e092929ca47b0b5c188523b8c9e091a91cc5890b22130a446c069111948de2f88690a46319d4914c09f04b548962408798a44716bc860521789164b3a20dc4f90835450e14382caa21b0fac1d4510b84fe1b54165484780be211a52ac5590a862952884d1eb0d8a10b2883c5ab0955228601988a0a20b0e341aa51038082440630d8300a1ff16142ed50fb8bce09f287cc069012543de3208664a1830f140f1509b85b204ba832c03b012140f603480909fcf19049f74f1785ba04ba78ac5850bad3b6e03488829da70c846574ec38c424462457c04100d622ba75ec6e30ccd3a6603593a0974b01049cb4b9b891a4b92591d3e925c9235666a8ccf09a6335a464d2631169230e45a860b006e226c93993788acf17042b348c18a8615645d248bd8c6608ea45ac60b0cb922ce324939e915f4e7c2f393dc91474e049f048a1891a4b3a44fc6210601160e2c1858b0985225e66a87f917c1225605e80228f8b17442c947c38132075401780b704221f143e147f98b5a0782076c0ed0ff208ea449c6d70ccd223e96585c1030922362628883854a2206325824690ff1704384487d973607d4591487b8ca24e7a075c0eb2569107e96585c1083d21e6327930290d3014c76948658eae4b0242fc1cd24510c36323830c90bb18d49ca41438342050a42cc3bd2675214e10d928890a30ef491e484b837e4e12424c63f28052106205936c9073018c9f348378e763b6a41ac6db228520a610992ac8adf1d5c2b748258f0e49f2411c5af24a51da63ab87688457084c1154229842608a220dc4030835108620184208473085411c4433880a10ca11dc21504751db63ac876c8ee71d643b9476f8eb21dba410c7572475207e3ab92608ecb1d5c3b24435880a10d23b3c7570ecd1dc63ac8770816b116405a4819906a20623ecc8350fb11e0e4478782902b223c4464813911e217a3dec8290f7919de44186768fcf220c42447e5915e21723ebc8af10a51f2e45787ca824722f409147d5917a21423e6c8bd10251e0646487808dcf232437347c991922162374c8d50dd119be46a866e8f3323543cc47c791aa20523e2c8a30fcd1efe45a88648f4f22d43f247a391861efa003c8c1000d1ba645986e88cdf228433745e5912e17923cec8950bc915de43e85768f3721fc2bb479990f215da3c1c8810aed1e0643d8576871720941c5477f90420e2a37bc82307151b9e40f838a82471f3409140078f32001a33bc7a3000d19ce30f93708cab01d49a64353881a0d4a2b0c219266114d62088ec28a1b1d6c9a044f180c6485a264c40b256d10f63ad92bc8857102c94b442988164aba213c06f254910960e687d6883b16ac93b412f839e04ba1fdc75d0ded096e10e825a87ef1d6c3bf43418eb61e0219dc75b0f05091e10d8246848b086c12241df839a077a0f0c1cd03c1079e0e681e6846b086411a4233843208ca118c2190461090e10d82428673102c21343338ebe19da170c21f05c10c1e20884f0845f08641174305877e4892180c40b085109260398560847b1724a05419b80e64aaa0cbc06f279105b61f592be80c301dc93f405988164a5201ac39f0732)))) (q (q (ReplayFast.packedGroup 6 0x42ec014810322a6423c02881a3020a01fc3da87a304ba09dc82f8099017211fc2468059232108d61778222834b475485d802f2066040c8a981a3004a448c014908f00a20004082807f26b222740d286bf0db247cc31984630cb906960d291f3005e40cc85d8029004a448c0819153211e01440d1810500fe1ecc90f82cf050e08ec11c832121de08d431e8461259e46da11ac10322a60094891802f206642ec014908f00a2068c082807f0f66487c3da81a523e60b3c1438239064243bc000863f25c249cc27891b7279a47a43e98234834b00bc81990bb00520094891810322a6423c02881a3020a01fc3d9921f117a0a1c1674103805e40cc85d8029004a448c84780510f4a47cc319810323d211940d287b50f664d64939921f113a0a9c45e9191050e4b5432e86bf24060ffc16790bb0f4a47cc0129123020647a4017903308ca06949ac889d0c6600a43da9273054e464496a865d24060ffc35f8025224600bc819908f00a242ec3d291f3020647a423281a50f66487c45e82870f6a4a4c014811b0fde0b2227ad325211d040e0179033211e040c29c87a523e600948918633005e40cc1ab8029042a423c02880010d3a3ecc3df80810f6a1ecc9399293243e22f49b98289063a4754422832709ea464437492d58c0a1834304911125f647fa374d20307fe4b540179033005208a4337c7f5222113d6201860b26f24b9427d84f509021d4445b866f0dd22242422c7a523e600bc819802522461efc3198845236e000487780750a4a22ca04ec09d01014c96017810320654c0e30e884900014bc63e99190a52f01249a641098c3604220edc04303b50cde19b803722210cde30286290c4e0cdc8c851fd90e61442253c4a723d7011c19c48458052234a33ac60d1089092e33a825a82131bb4000402580020a94325908f004a47cc9ad86d900ee09148db824b02121ed494986ed0fa3000436c802f206618142f4861d0c321af488891ff0b920fac015822704520bc41a0825d22a60ffc164424b805e40cc2228235a5e2198a012d08f005e40cc012809d021300bc81980510282417c084911100564a5a084c001054a192c01790331f6a3ec413b8045048e08c412580730c52454c8779191033200b40414025805e40cc8478051005e40cc3d992e100020a94325824700ee46dc228942c800347f43d291f3085a042488880010c1a18bc11a4001a3d643bc216802520be00bc819889d26b20504847806d000200bc819802520be10b444e9359260505060138051287104268fe87a523e605040849359113a10b48fe87a523e618bc45a87d10cb904268f590ef085a009482f802f20664c94027800180aa042402b9123000246dc99d93618a4a21ea992c42d005e40cc012905f2607009c0848080a3d710b40179033004a417c013805326c647ac888802f2066014c216802520be47f43d291f30f6a49cc8ea889711421f4630287d123214bee02692faa56f012418792b6a5f70c2c11951eb805e40cc029842d004a417c8fe87a523e618348ea8897804e18bc08586c5108b4c9404047f58c521f4602693dc8f7f00bc04e9032885b00bc81987a5013a47ca08ec51f0a32164a012c7a523e600bc8198025013b118c8ea4025805e40cc0128051211e027402a9123009e045493b4025804a1e948f9811d2222183442291fd0c5e00bc819808326b2227411ac65d02831b148ea40258f4a47cc08e91110c1a21140c4802502821ed4949822905c60d9490187f522a5009601291b7005e40cc029805521de448c0d38896828321140179033085a020208ec845005e40cc08e908f00a247aa08ec115008a00948db840d043201c404e8023023a08d485d8845005e40cc7da8fb1097209dc98f932f03a616bc25584bb0ac204ac17190ef00a6063404181410fa21ee211ac0450432211401291b7081a47f43d291f30c5e00bc8199303211e02740388023024a43bc029842d01024d6444e87bf23aa1b1445a865d2322182411a91fe8f7f00bc8198045004a46dc20682192606423c038809d004604948778053108a10b404087b70f7e04a401291b70f4a47cc8fe8fb51f6212ec8ea81dd0d8a138c23f92fa885b10b48ea5303805e40cc028884523d747ac94bc103010147ae017903300a201143d291f323fa1ecc90f936b22460a3c45e4845805e40cc015802d222246443148277260510b6017810f206508d6314830f0602034411a4025a3fa1e948f9862f005e40cc02b842d01f647ac4698845004a00ac01687bf2222464431491d50d8a4d82216c02f2066015c8fe87a523e618bc9b48025008e01140219191222242ec305842d005e40cc02b929726b2503294bc7a523e6480c35f860b0fe200dc414929722a54dae3d291f31f6a3ec413b82310496189c9439152a6d34754017903300ae47f43d291f30c5e1b14884810f23d61814305884523221efc9b0c4e308fe0c02884c62f22114d7e30a92e5044e11fc12e931ea6bb012c9b2534f8fca1e6a25dc4b909754d3630e83090465184e1788613045111de30a8b9a866711dc199534b85ae0d3a9a0d3cd03954cee0d491e8a663011c9cb5303805e40cc012802b04624442978c61b23214b6631b8055020a0a3c0408ec504754b561718372a59f4f348f44337a73247fa140c281236d0c0e8c8845723a90bf632882468503) (ReplayFast.packedGroup 6 0x940d884b4804b039405b802f2066423c028809d232200b427a80810f66487c012912301fa4dcc18e812323e6182c099927f06e904ce07280b7005e40cc8478051013a464401684f501021ed494980eb05c60c244614123804a448c0179033211e014405b809d232200b427a80810f66487c07e9373063a03943da929301d64a5c88883770c2a0b8c11440fd81ca02dc0179033211e014404e9191005a13d404087b5252603ac01291230bc218cc8f99297222208a41718377005e40cc04e9191005a02dc847805109ea02043da9293004a448c31991f30c5a1ecc90f8001063a08e414386d90fa21982072c0b7005e40cc8478051013a464401684f501021ecc90f87b5252649cc20180eb02620094891821500023ed47d88fb322a603940d280fd063a0d441a682dd26e64f8411c82a902be0b4c16b85e10c6646dc1438289051a4de48f9840d00ea4f3436c82cf02b247a40ed804909e6417c888809904520bb409140fd82660a9c075813322a606240d991e9055213d405b802f2066423c028809d232200b404087b70f4e1ed4939861123fe0cdc9bc80eb024a03f4181854d06ba0842154c0eb016e00bc819908f00a202748c8802d09ea02043da9273036647a430891ff01fa04940d280e522a61ecc90f8025224600047da8fb127c208e43a691b7050e47cc20680750db20b3c08d81db8086076c0ad92511129069684784b5034a0a9c0179033016e423c028809d232200b427a80810f66487c012912300020c741f483eb26e618b431991f30db21af42f4865e834b423c25a80e522a602dc0179033211e014404e9191005a13d404087b3243e1ed493980eb004a448c00081b323d218448ff80fd24060aa436d81a50ef60c749b9874d0c5a47cc35e861925050c0e07581d30836056a0d2c00124060aa40d242a781d6049405b802f2066423c028809d232200b427a80810f664b84012912302fa060403a8509236e18f421940fd866e02dc0179033211e014404e9191005a13d404087b525260a9c07540e5805e40cc8a981a707e202dc8478051013a464401684f501021edc3d387b5252649cc0758303026603f409285cb0422074c07281b323d218448ff83370836056c153c2e3054d106e0179033013a464401680b7211e014427a80810f6a49cc972929301d60124021911120be02cc1134303a2a60fc418180e5211e12d405b802f2066423c028809d232200b427a80810f6a4a4c93980eb024a06cc8f4861123fe0cdc95b911104520b8c0ad83698086046a181c02f2066454c0d383f1016e423c028809d232200b427a80810f6e1e9c07581d3042207a4877830303660da48f44303816e2cd207ec02f2066454c0d380b709ea293c07584f5026600bc8199153016e423c028809d232200b404087b524e606cc8f4861123fe0cdc9bc830301f90da62e691d4866f02748c880eb0c2a4adc88841238efe048c95a4303805e40cc04e9191005a02dc847805109ea02043da92730c2247fc94980eb0a9a0d6c56182a784520c3c88840fd8a9a14fc56981771609039605b802f2066423c028809d232200b427a80810f6a4a4c07580e50092444430a92610451039605b802f2066423c028809d232200b427a80810f72206c0758025224603f417182a701ca43ba153c19906420da207ec09701d502de0179033060602760758025224600bc819908f00a23ecc05b93ff23e603f4888802b023e4c9404e411f8c1a00ac31980510f6a1ecc949921f105208a445e937305aa0ed4144828d02132074400826881fb03ac025866e816f03ac025810923e64d948ff80b70e8e47a205bc10923e603ac025936523fe18240179033211e03f404c802700a24f7419c862908fe444405b87b5013902de0179033004e1e8c94980b70c2608a40e9915305c606fc04b4109a7fe03aa081c6d927e903ae847802f206601440129123217600a408191530346047c07d807f01d643bc3d992e10f6a49cc19b91f3021246448ea845709e246dc9e691e90fe61f4c20d91110c0a123415387a520bd042619b91f300021b6408443378206454c0179033211e014485d80290346047c07d807f0f6a4a4c9629111066e1fd48c8466f8c524f7219bd1d50206454c0179033217600a484780510346047c07d807f0f6a49cc94992c522222284153833720bd06963bd83ee823f42ec01790330206454c0d18025224600a48478051034a4754082807f0f66487c08f823b050e1ba4165411fa11e00bc8198051004a448c85d80290206454c0d191d5020a01fc07590ef0f6a49cc2f0863d0c6646dc8f993cd23d2118433792f081d71ecc90f87b5042a4af4190811f0bc603ac11c466f8cde47cc0179033217600a401291230206454c847805103464754082807f0f664b8427891b7149e4d048a9912321de0d441908acc8cdf00bc81990bb0052040c8a9908f00a2068c8ea810500fe1ed494992c50cdd1efe314804d04610cde3da929324e600bc81980290f4a181430e833708ba47ca3d2c045046108d61fc83a8834b475485d802f206600a4081915304ba423c02881a3020a01fc3da9293046a44440d283c304ee4a520d2d0bb005e40cc0819153034600948918029211e01440d285e123aa041403f87b50f664a4c90f823b050e1ba4166825d054e08d488846e9a5120002153c02f2066)) (q (ReplayFast.packedGroup 6 0x4e343418e48974733542d68ba327922bca5d3c6f1060d2e8e2d681db271a2d8c5a68e5c96c716b49e44b4d814e0ae49e48d891a7a392412783bd0b4a214499b8766813b1bcc04e4b1b8362049c9dc8ba307c216f45d38b4d16362eac41088c524221dc43518b62974f07c45fc8c4b03e20ef45d388d7118e2ea637b8c42974f16f41f093b90ee21a8c15c8c0e97472e9c9dc81b10d7e049c5d181f117f231341f3878b0b86312c1a083bd0d021c3c9a185950b561d9c34b8c431196155437d92e924021d4434d8357078210025d1cb4d16362eb43c58bab0d022084466880526860eec2d58ba301664e1c5b1c2b916c506c69e293b9058a06c45d453d7a5d60c129eac7510c121dba3b9c16b0ee6484c0f753c5a78a4f463f78cd6a7931e2c9fd53c599aa07f459a53ab814e4eaa9dfc81d1002099a9dec6810d062bc40678e469cb30a4c34e86a3268639649ddc5c908792e9e9dd8b1b03ee2e9a9ddc1f103fa311a9dcd3b903f207c453553b9963607cc52753b38b5a4d0a9d8c5ab27f94ebe24c85730b9d4eb61e293ab8262077a9d3c2d506b60bda9cdc8070f5a07629ccc8cd100a4e1a9cac597271f15342e7538d819e499a9c5c2f9103a203a9c4c54d0a014e1e1278268a70b1a142d28768a70316942b7537788ea12aa9bac6b101e6131a9b8c53f0df61d429b6c4e90a7e14529b5c69b22b54da62df85daa6c7139428052d588fa4b529adc23f26514d3e34d91ec917b16e4888481b917a1b2c2b9881b11514d363518864a68316d420d533b879603340ef8147029a0a242be808900464bdc992c11701494c0e274886b8a7e1c64280886b0edd4bee2dd83e10e320c0e18186e8a5cb16ac2eb40c981924b92978c6a30ee14b9605f8022a5ab03bc05252cf8b0a12c295bc5dd0bae170c3c852978f32139494ac48109f94a262589287895a49fe31093dca4cb1e0c4675261a4921d9292ec5bd0835495e2d08751055e1d92903c3f524661d9a901c2a7092547ce2d691f2a3ff1e1c2ee51f3884a078c02180c3028e008a8f4c1bf0bb1423e1dc908ea3ab0f642dd816b0e3e07bc19688170fbd46de0ad81c4a2a7192c12251238b5a078a093c127197e448c0ff8a82a1df0f2c8775123824e454c65f83cb2245454e09390bb22a632fa8c8c7d910dd454e877912383ea2f82888c7190edd43be2d68288a17733541018cbe824f0afc09342718a9a310a093cc3304e2049c17fcbe103e62a0a093c3c3039a076c2d6812703c509c613882ff1866417c1e19257189a16b40f18131029e0f0c0998dff1b9a0b547288e5d0e060ee42d0835b211f0be43e688cb0ec9417e3c58cdaa06749b49734e41a47e1d82619ce4115050bfe17f8e4118653ed6160878e9f671c043a84fb19c9a07dc6214e418402335217fc2ff186607cc5f04e138b7e15742ec4c498a724b2a619c2bf15052c163808e4e95df15ec9654ae78aba4b2a17fc2ff04e12b6635188bc9557157421c81750a65230e18380ea90ef17ac14042ff8b5a0f0c0f1814f03b6033490682c10566335c2de83e119b2322c17f86a310ed0bfe2de83e1191603a4351877111ae236c463880d052e0e043f982fe908b135c43247f38df61bf46e142ff8ec61d9433f85a11c81049e1e1875b07ce170c3c5827b06821004379812705fe4f3c170427184e22cd23f7c5ad0fe51f4646788150b9d09c60c481fb03fa09c415f87d08fa7168440f47d18fa21fbc2d68e1284e306243e981fd03e207ec0fc8a6b15da2b640e6920d0b5a10942e08ae703c609c416082b315de2aac4228af30eb60f9c3c583410752100419a82ff06ed21161ee85bd0d46211245ed25d0ee121de57388458ee22bc446b85a50cfe231c3b086fb15d1206e3e484988fe71e349a147ef8fa61f4414487ef172607e456c47ef83fe07ec52747d387860f2c3e8cc3303ea07c45c947b98d0220843dbd33704cd1e9e46b88c7103d1bde2d086fb0ec91ba637d83048cdf1c6c903462d8d0a31c2308d25b0ec9182e3a88609a5d223622f0d25b083513d627284fc89e713a428844b58b5a4302216c7210edd106e1ed871b0edd0dd69a78492866f0ed42cf80b3061304f40ec4303a4b61dba176c64504890abe97488ca855321dc46e42a79026233a146c8cb25d21d52144c0cd26010a062fc869084970124117421187c207bc3b7815f0e1e0d3a0eec68520c1076e2d69264836307c462441a58b5a4c02099c3e306de1002091c03f046103f6021815881d7010c0ad81cd03ba164a072c63d047502de3cc88670a09027609382e08053092c1d440258c1a00ac3da87b32526487c4148229117a0ed4127863300aa22f404e93728003009400084bd0051027616a83d7005f0a5c40686f6805346dc8ea802922220004012809d224618f4216802f206600ac016c10f11a500a60128001005e40cc01484bd050100a60008025005212f48db402980524c0c8f94029805e40cc0008025013a448c02a80e5016e00a485d8049256e0c248ff82330c1218a48c8802d01061ed43a3927323d24de40df8701165d00a60728001004a0274891802f2066015401440b781ca0004012809d224600bc819805522a602dc95b928681cb00bc81980e5034e454a072c02f20660394184819d217503960c4927f06f502de85d802980524e2a04ec06f055d0096075908f01ca) (q (ReplayFast.packedGroup 6 0x3ec60e7839b074205fc0c381b906993b2e23081269d9312c42144e5988c612f47b64e578bde0c02727ce4f091e122c7644e4f9d9612447a746878d0e1a2c3014e4d8816103c2554e4b8be6179c3854e458402372e0fb8a689b8b45bc80a8445233d370e22b8455205d36268bb900308c6462a0d8c0f108721312093c1b103f6049c59a4cbf823a130a2a0c4e90a8214020d8c1b1197d049e0d881272175360641683f48ddf1bbc1884d7f829e0c5a68ac5790afa4dd2668c3af270d310e30f92830d252a0e0388536915b171421c84ca91230f24448456f8b321f442b74127836235fc0d88127197d21ae2dd83e109d2167c380886a89031e1c3578d8087e71c3c1a64127824e2f8469d85ad07a607fc45683f3157a2a6c57983ad27fa2bc4541922a87e72f844568cdb024e22b41f985ad27fa310a1f9c5ad15ce34ec1f9924f0b864ff42eb85390d360d8c68a8dc91b8a372c6e186810b761d5c3f985a109d21bdc46288cb0f32139423784fd1b12391434b848123a5310e093924707a634ec6218cd11cb52c6e3968b1a9c8b0d8c6e04dcd82be039c0f74d898b5a033c72287f894d716b457348ada62a29ac09383d30b7a373429c8c7b0e3222b263dc76f0c123622535c12707a616f46e683630ed64c5429c855d18f6392c46c871925d229ac3a84e45829a4a226e6cd3b1b8634ec68a83af0b5a4b2c69d855d1b8a1c643b788d7118e1bdc6e54d8986c63eca6c3c3eb0e69361638c936c9b030fb419d4d7f83ea32fa6b6c8c70dd134ee2d6922e99a316b41e98cd727fa2b9c66d8cd30b7a1c643b788d7118e334263dce512222392a621ccd918f64cf434083f5105a231c3f9876295d7033c0f04a838d0248d20d8c1b115d607cc5414c3387ce1e2c46a4ba98f1a1772575caeb17c1203e3e3880e95d706c49e88aea960b0b541ad80e923a92bae66a82011507335c1628a82848b193c1224aab8b36207a535c6fd160921661278858863f13b409741b1863e06c461945e187ca0b2a17fc4390e1106c618f81b10bc22d3417f45e199b6049c0d88c7b07c216f466c85e1078a16b40f1814f077a1a043f98763118a48443b78719259622b62ae8cd28bc306c418f812718f6178466c83bd06de16f41f08a6b03e62ea446292110ede1c3c38c88ad188929ae2de83e114d6208446292110ede1c3c38c8aeb115b15740bb8aab03924a440e345e1995e16f40938c7b115a310c2f088209887049c63d86811a760ef42de81b10836235c46386f70ec61bf462183c503c6053c6e14d3b877a16f42ca85e10ecd311e0599060915b0c7c4568c4703e62bc2456c12703620c7c63d85bd07c22bc40f98c4b078a078c7278131029e372c1da82d50e360d6c38088ad0edd311e2d68c4a8ee716f41f087210ee52d362d683c503c60f9c3c585c323d2100218fc1b1024e0c7c63d48d587820dc4200431f863e33623e6c24f0d060c9e0598268863f235469d82b902661f3418f8d6d188d0c7e1de86810eae0ae409985cb1afe231446588cd11a220249748805169a2f846c08dff1b120f64127938704ce209c059822105a60b547248dcd0b560dc41888e590bba06cc193831f218936061f385c308020d041ab83710e1e177464e85390dfa1d425a6d38d0b5a2d340ed4d7f877a208437b8e5116c6310a69dcd7f1a7535b646b88c71ad935fe46b88c719b235b61de8cd18dee334269ed3a910f60d3269dc2b91a7626d43518c8a9a77417c3e64d09a1d207a48444c4da6c6232a623c5bd136a106c3518d6c981f1a8c4da4b1b82ee0d3a4dac3e10b7a1dc246ac8d505720ff44da4aed8b8617624dac3c1078a0eac5f08cd9193a322c3ab868110421bf41ee824f118a233440e880504ce0b949b548d587820f141ab836f17c2336464e8caf0b521bf416a908f027a33423e6c7cd078a26d23e6cc7b11aa1a0c3e648d591aa1f363e689b597c207dc66a47cda71a333a17bc7cd05ed235646a8fb1057226d41278aed188e0eec0598269100a23343748e5695db167c0fb8b1b110e231c2b78c4a91ab235457680a719b20ef42d2856f119a233c4028815270e303c58d82b91b01303e15c8d84963716dc269938e95db077c980814f0b2a372c6e18dc7077a1bdc2db84d30a9a1f4246acaed26021654668847f11a92bb623f80a715da04c40f1859519a2235646a926d18992bb61da82b915da4e1c4038805102a233458d8e4d0b3215bc7274bab8b8e10f258dc47f0b3e235635f8cd511aa16dc9c74aed9b0a36042db84d30b32153438085cf110e1f2433d84990aea4e224dbc47d014926d66c281f7181d22460a781de8d43188c118426d87760cdc38187d911a24e120d8c12703622c6c59a81fd03f233540ed826d0d424e349de8d350cfe34ea350d3bd153509b659a81f915060ae45d58539024e06c458d8b3503f207f466a83c515da16b40ed81e3271a04c405385bd07c234f4351869f0d4234244da89b71b0e35fc1de85a50ece231446588cd2422139497488050fca1dbc3888d810df6141c2808419082e15d444884990fd21b14136875506ca08a269ec12703622c6c59a81f903fa2bb49c685bd07c21dc446b88c7189934de2f9937a989b33646678c7b077a2fe62d2876697572c6c59a81fd262a33525d1c24f02112bb65d18bab16c634dc5768683271a39125d5caf31a7a) (ReplayFast.packedGroup 6 0x172c11c40e580c603927a7c45b27393d2e1de938485130f2c1444f3780ea4d82797c3b324693c7e92492cc9e133cdc39d87430e824512411c1cd10453bee31288a08ac301342b04edf87c21dba216c5b908593b462e183eb06813b263268529273d3b0e76184ac9d8b0f2c8f94eb1819a224274bc7972501395e2d585d49c8b131c2be85d497371e342ed4a658a7649024fac3b30ded129625284c693c3012c93f49618b5e4c02464c54d1c1d129699180710981127e24f84a50b2521ee03b852310f50e0e1c1879a9143012c18048698c3e4e923fdc07527521fea431c0632211217603a87fb8a4a3ec211dc7fb047521262298126907f11540934061869e01823f5cf4b1ece110c7a747bd82ca049a3d9c06310b91e8e01c8615044d1b7e00c92c68d4307dc58c40378c2a00da33ac675149204e45324675827a04ec520463b88a2049a2f1c72d0a6d0a0e0228282874b01bc1d24155809605521b4c0f306d113c6310914682cb05947bd447782ee071a219c6df0c8a021a1d2c1d124ed0a0e311828304610ab615681f504062582156c94f03ee278211cc2011c8908560e6890303e625720f6c44d024d05964318f6c813300fc04c4109a5fa04220a0c117098d047e36f92f482134b5c5204103839e07449b5409b8882049a04cc2790d41020631d886880a32a540598abe805b11740934007800e3dfa012c445024d001e2c88589005a130c01280071da20264023840b039e074403591e9004500960038ed10132011c205802d1dbe009478f8e971d6200ac08280510212026c797814101024b6408f8fab02063e6a0a0c099000e3b440238eb108c64e5c7cd4109805a48e204dc1cf03a2086c03b80228133009478f8f590c2a00e420185810b2212ac0168edf0426001c7688e97039a07440a080fb02323ac422b8051010202643da825d24e64a4c07193790452010c1da8efb05d204d495a809b03da04220a0c5810b2212ac7ac802d1dbe009478f80071da2009c97c825d00763ac4082845700a2026630a80390fd6089a016c0251e3e001c76885910b02074408a802704ba00b4038809901f23d64255828705560a8c01c861525f23eac797803b0c6e3ac402a9221044d00b60038ed1022a03b40378f2f1ee2001c768811501da0194758844b004a3c7c015863d005903b62c8858903a203e415584c08133001c76880470816045401381cf03a201c407c8023218a0aac15b8fab27823e6c36289908067115c09340278b2207342c081d101c2036c02384aa804b049c0128eb10896118c7b892ab1f35009601280071da201141c983a100d63dc4224843f088e3e6c7ac8f8f0c3a4a6c88193ff272208cc0689393062900960038ed1008a08640e781d12532008c2068f59087e3dc2003c0071dbe009401381411e5d009601280331d6216442c080a70962115c02c8f58804f009410c80331d62042c0038edf0b22160405384b1039e07340e8802725323d64246898717c6008c0248098804f009c02a80810f664b8490f807100da3dc4784863d27c205ac219402580663ac4013810b000e3a5c78f80ed1f36118c30681651e5e015444b8025010105960038edf02830a8c037888327a103b678f80ed1eb216442c080a71d9103b60198eb1004e042c0038edf08ae11dc41f81970f7a3cbc02a80808067001c76f85910b02029c25883a5072607342c48065055a0aac08b84c1081a03b47ac848d00660a149f687a2820311544644033839e074401940078b22160405384b1000e3ac42c480e7098603b47ac848d00d6103426381cf07260e840e88101004600f401f8efb1e3e05047cd88490c323eb418c82f509f6373a0a0c48d08aa333a080c5ef13ea212422a8f9a81db01ac0208e57164502660ea8efa800f001c07385910b12131c07385910b120a9417e84c2800f3cbc0288101013203b47d5816502823b1400341658896118c22b8f711f36040c7ac4007813204040288f2f01da3eac0b28f09004e05043da87b324e64b8400384f11ee208e49a382151f3508e614380270b22160405384b1063a0cac00082151f3622847ac80591e3e19d435f937d1f6d085632486d9278219847ac860517350596093844b08c611847b88f9b279a3e3a076c28f0c6e03b2003c215243e08ec11c85e302ca001a33ac4630c6619d29f6cc7d01562f8a156c1d100ca0ab272cc44b1cb14fa62258126a7cf07d45f153db88c6049a9ecc6070cb94f462c8858905fa13029e3ccc7277b07d45f44e45839a4ef40e68e44a78b16a41df87669e1b05ac3908f0c85fb01dc17e53bd83ea080c53853b98b1216042ed538f83ea297a244c4890f313b060b080ab1d8139167228adea6f71164093536b8bda17bc0114f4b889211547a54f1b881a1302002c48d00092cb60f88b2c9647073c0e8840b0082008a431c43f1ea91e8e52f8a85016629e2271c04124fd02e63108f1a8067086401f8022800b10fc01984e31646218c00287a301714d8e0ea8a6c96eb068c1778b74a67b34b40fb8bf68c2f185c9f88694a51319143305221a44208ea941c5f90d3149b62c885890981493e02b843282ab073c0e68154a48f13ec915c2f5194147a62f793dca3ab196c09341ad80ae06b4041511183ea2772862c1cf03a24f1a85dc43f024d423e2f88698a1134f843fe905f8fce10d27d9c3231931))))) (q (q (q (ReplayFast.packedGroup 6 0x331a04ecfb107ce027446a94c284971c3412581de908b029c259409d9f620f9c94088450eb6531c1e285c9068210f407d82cb241a027434d8cfb1767527c67e92010cfe338204ec1cd221609cc0ef809d075121167d885c9298e10f434e928101f60b2ca68836f241a531498d94c117660ee442254d3994a0d9459e54a18c4e1c1aa4fd49f2942379aa4fc6fd293d53467d894c729970f14a0554a5a94a532c301402980360b7401454cf81a605340ef54cd8036005407c5145a48a45142c954cb8dbe007c07c54c98de60b82a5bc15f03dd3ec67d88cfe86130edc2d183089f6307fc7d88cc6a7df16bc0a694b6a69b07fc0f98c3aa46748cc9764bb383f22eca304c6090ea53ec67d88cfb19fa0acca61934d298e48346528c9119d6338444885a10cfe029c40d534d85660ee4a63920d19224d346704fb199f6530ca64836f19fa32041de93ef24b63ec2a64c0fb05960f9420083c5298f07cc5f4438782d60e1aa62c1f916f5530e0fc8b3ca98307e45e64299853252a48aa54bf82ea01940e454bd829e224446a94bb872e1e922f0c48f0ed10a6e2f0840084bf0ed412f82f105ca0a6a3b1c6810ec552e63408f2ea96f03540f054b587661d9aa59c4eb0b2502ee32680baa96313a420a84fca95f093c1da86e68ec71bf43b154ad87721da2a55c8c70ec60bae40186e705d6099aa54d25f0ce2524aa53c24f077a1d5c40186e705ca4e4aa3acd431ce2354c3418e8e9a8751d433f8d42a8eb51d46a854a5803a005c07c54a38e3e14fc3a8545787120b4ca2b8290a9431c04740549f8df637627d6c5c90c063eb435b8784a91b527ca468db8a93f0d8c1ad8df4a93b0b7c1a641858af20612a4dc01b001a0372a4cc6a30ee5525e1dc8bf885270e241698292a92b00ec06e54938bce1af2a48c2dd069d0bde17b877ea7e30fac9f8548f8c86180aa46c35d1b55522e9088ec2a6230ba41324293869a08dc149515787120b94132438787b61c84988842c8537209c4688762806b0a6c01a42998d46455a14ac299070e0a52925d24b22a7496c45e4245848a454c3c254898b52521e3d3925c832301340c8534d89ae4d32022c04500860c42a42c60d0451012618a80490625520e009800901bd40f601d903ca9030f24a3e547f8d7200fc188547d829e1e94448547b8d0a134420a9479892e0a9c9c045298d7614a2a3bc6b127a551d63428e6ea8e7187430c8316a8e317e42f88734a8df1a04a24546d8c3e1a4a40cc819117d51ae3278734936f09644db54698f561b22a33c3bd0d022144a32d3370ec5518e2e387848d730c44a2982308d6b1ad435c8602a8c317c4349545f8d3a26d28f9c75d23e551462e49451094a15f423e92349cf7155473d545d8dd619a4382545b85521442a2cc4ed0b25515e11b834a8f4b514c3d28310a8ab231437b54538622189c18a54518b921ab4a27c475094951363e4867b092a512e2ba84fca8930ef413493370ed14dc6355937087171f8c1c554478626188c94d5445877a1bdaa21c24f0d5505f6036817ca85f0f9ca17543f808e4cbaa1ec3e70f12235214bc3df0d460a5aa1dc65b0d9d1aae1de8f4b266e1aaaa1cc64d0e61145638f84e90a7e05ac28a543787ce0ceaa19c64f0e6150c6a12923b069d50be3c4833a9037135c1ef86a310352e2e5c58cc6a6b705cc9ad542b8c961af2a14c6bb0561509e2219004a84b0b5c1a55423878e054c06981dea843195c3b044cb8af215f426546ed8dda19843208784a83b171426054198076023aa0bc705063150563208730816b019405a8090a7db1a749f65411860e164aa07c3df1179060e0338182a81b191c69b8730a8170f9c200540780d248eaa02c5a5091e1d9aa01c0d927f716bc88c53f9854a0d329fbc2d9024a0c429fac39f06314fce1d98764a7e31cb43c253efa4ba32da9f6c70f0f090cee356833aa7b3172435684a4a7a3134420a84968d5f1abc2945299843e4a629d2ccfb17f233829cec49122514b3e2bc92cea6fb093c9be42578ebe095c1d453938d02093c1335389a826131a9c2c04501bd0cee2e4833a884310840e3537d85a620729b8d2711c394dae07b9426865f0a441c4832ea4af1bec2aa9256a6c3088418852f5a646002498f468d8e0a0c4a116c3c70d1a08b414252f180e6091a96cc70506294b5e0a58153004514a60e685c908ea16bc29484c097170d9c1ae8b8aa58f0d7465b52b5814e3342955c39f07220c4a94dc313062a01241184a2f945628bc3014d438d02350a94cc2d9004549de38f9370a483231c3b44fad8e563eb2294c75b2562164c32686f10a521cd2013c5810b22009c258523583c64c0402180dea4434c040f18043263d47ce16d83a8a3d317ac2f387349f1f3e3c18c4f1b881e3c6a8a2c6f10c05442603482429f6f028c12d4fb199d632042d086810ecd3eb639286028d571a14355433384ae0cca7d5c80519a13e6e33f84d7247e2fe633f8bf89f1f0e7c14246ab815e09a2354c6a90d56180a7bfc3c903c53dee2e284c695b30f7c56c47b9877e1ee244bc463112d1f0e07f87c29c8b170472248638892218a7b8c63327b106b622781ac9edb165c9c44ec387be4bc2532c4751d851fae2d98a6482cb1fac0b24b1b87d62c6a460c55711813b7e2de8ede885b0f6c2164f678b824f4a72bc5c11cad3d662d591188473) (ReplayFast.packedGroup 6 0x4c0e2dc930290c310fc4304d3d80ea34f263dc3d518f535ae2f6866487b70f6c6b554f583ee07f4489509b8a4a54326b8c5cb21360b14a7a43cf87aa0f441e78d70aa4f3fe422a9020aa4b4e34a91c1f703fa2c42a90c31326ba0c42a8fc3bd0ec95476263847d01c5546e2e582aca9bf080ca6f55198026002407152a382924a8aa8bd4110cc954564ac86fb12d9544e9c08a98aa23161c2c784c6aa1f1714297550d80ea4e7aa85c0130012036aa84c6510c05541ea41930084930924296404d809a0ce2a82c767118e0f546c054f3a9e23fe4a799020aa07179c9cf5501829e072aa7fc01b001a037a84dc6db213553f62c3858f098153ee022932ea9f342b40ea9052861f11748b64277878e09dc18781dea9ef4b5c0f154f581461e4aa78d4f122f211148d454f38886401aa78c45108ba4582579cafb099a2bca951c4ed2545426e2e594e701461e4c84d87c184021f02a77c54d150d53b60bb9424a1370dc4917814f21364c1a103c201040d13be27792d8a6df01648a384c90c4a0c5a94dc61f26de1a622f9d29b0be61c12a08c6190c3a0c4a7c7c5b50add081e52f82071485153ea0883388a8b153c5cb85451c49153e2a7853b173101360268f8e985b1c6c61654eba5d21d4aa74c1fd14b928162cc85971409539e10081fd148550461e48153008e077a16cc2d928214a0e2f59282a8230e8c16d9410a9cb16bc25540cb8196008a644c3dd19114a8e16c92a2a11f179c84754e38b36166457c54e18016002407c54df83ee252a051c0a30f12534610194d0a9bb166c2ce859718bd4e769ce913c84e3155c13854dba33a47042289012a9b3393c00354d3840607dc61a4efb9df60c4a350c2030d4153460fb8bde8d4307f435046ef878e1bba1d8c3b1075e0ecc60254c795ba1bec57154c580d600fc04854b7807e49e2886c75b05ae4432a28d1e924e92cc6598835d16652cd62ac855716693e3e1e3804700963e3aa0bc39f07220c62a01d39f0be60c1a9e7c2d9029204ba9c2c06d00de50926e5c2010406372a916c4cd0add028e3c486ad0b92028c263857d245e487610181fd1665391e26d8e46a137072c0e185250abd247e1cb87848cb317cc32c468d8432087c34648c98d1e500a051c0a30f120b0c15b93050d5f0f24448922d079b15f49ec40a381460f243c486ad0b921abc1cb83cd1192247c4b0c0cf12c11a3630085ef0d19247e78d80ef01e20f2448f814f112248b4063857b28fa0d5c84d8023025e057c0b8921ca463150c662521d81ce080c2db81ef0fbe4ba49188caca137086430085ef282d247e78d80ef01e20f2448f92d7043218042f7870506f20c4a48fcf1b01de03c407383c91efe077c2bd80c7040616dc0fe891f243a008c462812f0fb652da464c6af07da2322357c3c9039a1ab42e4875b24a21e1435783c901e203bc78d92d71efe077c2bd857d018e130401193a921353ede2ab81268e6b4e7c26046af8d5a17243c283c90eb6073492880a311921abc07b80f50e6a17fc7db520b8406080454047358b921ab43c480a307921d6c0e692510f0a232435780f701ea0f2491a857d1e36130496b864d2752077c39a80df0076148c0e293049f6f0b6c37592d706324e140ef48c98f120f24356945111224c122f4c557119111ee2a68a9e853b166c2cc85971cc9028e35685c907d607341e4875b05ae0ea405193d3053a131c2be847b0bd209ec98045e984b60af491a429d88fa5342051c6ad0b920fac3c294d9298e1c941e4875b039a494416b83a901460a7478d85e90296008c036807100de482c260834b1f6e15f49e7885e8bd30b5c1e481cd298617a49e781de8bd3096c2f494d2a60b172c98281fd2989536616b83c9029e0db4a6154d783fa2392a69c231282d531e0a994c729a215f47bf54d18d5a172426354c782a60fac1e4875b039a0b5c1d4800900160a7407c80c703bd53161018a4ca9870c5437592d8a94f0d7452552d9a8a64b6293bc35f159548c66658cc324ee331290ecb4b173e4e045ca4bb3802a00240ad480f8b7605ac0f7477f899e50ea196c3d5243a22f214cd4d1270d00a665294c519f600a49c682bf0d2e1a6c5d94029a98a0afc0148cfb05324a042e4843d0d3a0f9c1968340866b203c17c432d8e1e2fa465b8c81192233f416a83d7049e1dfc196402985324a042e4843d0d6653141f383410eb6529c0e683c50266100415f833500520ea4918825b03be002c0ac54a7a98a0afc14c92810b9210f435986b707ce0d043928cfb131e262c5f48c8119220f7430183b7049e531c1b794c319f951a6059944885330a6465253a5a8d2236a14cccff013a0a6415f8a8a853333ec14c94c5271a0ae46408c910b7a0ed476188d7118e4e9467e4299994a33fc5f48299196e522467e4299994a531414c94d302660f0c15c8cfb19fe320467e8c9107c216f4a5388d71d85534ea69829999fe531415f82b929aa0dbc14c8cfaa9ab531c5f454d1a9162002a63c1f116790a666408c9119fa1a0414c54c5813a2a2a52bca7103e2295a3bfc3b70eae16a4340881d277e231417894ac865b093c1db83d705aa1d5c3bf802f102e07a419654c38eae1bf42d488210d02530c4669449100a097c9c954c38dfa1a048ad861f22a95306761925b17f1442e92d8766813b02743864fb182e608fc1a8470d83fe)) (q (ReplayFast.packedGroup 6 0x64207801f09461302ac6c40d081656346e284432b1f11447fb558d881a102c8af9427233d562e051833aaae7157cab945e38b8e103420885e292b325b44fa89588bc705dc2f1558986d61002aa3c40d081e1724aa355878b461c049215585881e102c2d780cf09591ee612787b895d716bc575558397f219fc46687e5092d560637d9260a4b31c6492c8ede8d730f041b888d5072e0afc35c526187664982abfc3b924921f4aabec2d706d655ee1f1834aaaf30c640df8312a98b3d9421f8f8aa5a717ec2f6840f081612ac96984aca5674acc2e750bf89f242fa489c913124607c44a7491383f607d448949af839a16b4a6249a7934e283434289ae934f19fc34089a6aaef55cc09355758b7e14ba6b5c40d1ad655d4220845908a6467aab9d5732aee35acaba5577aae6114c22c84410bea17b42068665233d55d6206840b2aea458c22f915eaaeb1134223916eaae717d42f6840d2ae655d433291a8aaeb1034ab9840b22c211548ce55738bea17b4332840b2ae645b422191c0aae7112421f91789ad717d46b554f1a9e2113c232845b22c555c6220844d1ff555be22c90088907120c3cc556d8b56393278dc5c11e3555ae2e08592aad317d42f6865ea84f1174a1354ed86da53b2aaec5a924064f12aa8c5d30ba24912aa3c6ad098153163ad85c32489524e0fe81f71649514e09d813717c950b66508bdb02722cba9e3c053278d1976306865ca78f00ac0cc8082a6f30ef4340859b0ecd4d5e26694d2a64b434c0f4907ca63b53449e352db8ce2524c3484f8399f6196c66a4f6b80724de27b4c64d10813d7e7a4874d1f513d463a487a91f253d367c8874d1e813b4e2c3857f26393ad615195109d4b3ad439d87471d6e55847554da79f061cec3a38f872ac23de252bc05d28591fce2458cce8f531d1c3a68f448f4b3c1c1a58ed28c4f080452d433f8eba1d6c327833f0e6118763f98cd88877143c1928cb4854b0d3496d42838ebe1d6c152942a844b3ea439d8fc2807f049c01f828300b2089421d844b088a3d4221dcea9087e3a8a112c03f050601641128ea51e9a115c7b442838fea163c2bf84ad050612aa185d5471d4a110c75142338eb61e3a117c5df040e295a064c7a91d5211447b4403f807e01942c382250b1e130a01fc03f044a024c064840b0bda17d41198395074610ecaa68da726a206467b78f57087e3df2064c03f01260e541d180c90c3a189c0c840c9807e0244185801b012608941ca83a3043210eca0081c11ebe03243d2822e9ebf00fc2c783a701224c94185c03f0746163410c80230616187601f8091044a10ec3df82c30cce18743118f69089a3df2311c45f088e3dba30ecf6b1f1a11247bc443b887618747b5843f1ef1187622984411ed110ee7a68f51088e3d4a185d357280204ba112c43b0616188c30e803f00d6024c112862903820234aa84225861608943114627a6ce369a30ec61d044a3d5a185c30b0c3a10ec3fa8f56861710ec23287f50eba1d6c7a9830b2aba3d82185c7430e763ccc1858f5e8c4710ec3fa8ea2887710343af875d0432189c301843b0c4e188c22a845908ba3aa410c840d074e0e8c2c6803f298a08c47bc9357280204bc01180c925a9369ea0081c10629189e311845508ba104c3138ea90c523e0c01f806b012607043a48f388c471874ab38eaf007e55a431186271f423e7403580930826163c1ca839d0afe0e8c7be84ab08a6122c7c69357280207040468f07069e3be4a298f3f1f4a0c941798da6aad31874ab38eaf00d600fca62840d074e163c1d1858d043208c47be84531f1a4d5ca00812f00460324992461d84321874a47556788ae3df2aaac75d0eb61934aaa5557aaae3d143a38f3aaa131d7c3ae840d2a1155963a28f8caac71d743ad864f0e5d55863ae875b2ab950e63ae875b2871557e754845f1d55557632685230e5d528622e8f5086171d7418594a0aab71d743ad872f0e62142418e88a2aab31c647e248a391463c8aa47c75f0eba1034a47531f822a4c7a05dc40d0175555e3a687491f2555562918738aa8f114422e8f4ca82b3d942228eba9f831d743ad94148c5318a47a984551ef13cd679d844d1e693d1eaa38f470e923f02aa3c7432a8d18a622c845f1ea108963148224aaa71d0c79c55519ec2553e3a18f3294e3372c9a68adf03ea29c243ec6a110fa07ec0f88c3aaa933d243a18fc49f2b55247ca554daa9a112422a8f4caa9b3da42218f509f2b3e5479d531d8bae4c72aa5c525036e0602aa4c74d0e823d1aaa3c73b1e893e563a18f94aa8b3dbc7ab84451d5d550eaa18b0b0d0a2bdaaa1c6830d022be2aa0c3c503bd08ee319823aaa7f16ac9a1470da4161c3454553e380ce00f49f1439b87420e6c1a552dda5ba01faa9ec2ef05e242faa9dc065011d3c8e31e8f22886b4b8421a5539807208aaa9bc38d071e4ea431c834aaa6b352c3428e62aa672ecc9485065aa164192a98cbb516ae02cc592552f8d06321278fc3ad0d023c7a0f3c5ad03cd54b697593f2aa57153437d85a50eae13a42d99395110a221c33d88c709fa1d84243879891171eac445432d86c60cb2a94c3e111794c4e3ac824f26263b0a626c7d30e06313281ec3e103dd14562dd8514835b00ac0d6480f87b2203a4dbc119207903d607a89b6842316f4108535f80724d7a65fc5c5197d) (q (ReplayFast.packedGroup 6 0xfc79281011d7600ac19180850fee4a4c3098fc3122601d47bb891926fd244e7a4803f1e4a040475d802b1e62013c04287f72526184c7e187fd26b23c3c9e3819900fe24644898f7692334e44a0a491380e23ba40828f8a90c71d7430c87048e5700fc79282e305e2187634d8fc28867111c7c543a7807a019c0d7808e823f179c39741019e92047c2198fa92a9200447c5875f0eba1874798821b136e3b6c32786031daa0e9c7de86210c5e1b140808f648c3b18743a68f988c3b00fc792860d011a3ddc4318fbd0c8e556a219c011023e3d243af875d072a0e8c2198f3113060a947e286410c061864a08861d1f850a961ce83a30e1e0a92219c9b708660e9a08fcf8b1e92163c1ce857f07461cac4898f6508a610fc7cc8f77279a023408f8f0f069e3f147dc84ab064a122c65849139f161cac2c7857f0082440c4898f99088e3ddc0a2811f023212c2489c61b1e9200fc7928395073a0e8c9ff93670f7643dc188953d1e1e0d3c7e2832519311cae7d4844908be3ddc7cc808d2a910e9e7dc8f8b007e3c941d3858f072a15fc2588ed5050a123c1318d348a5311d42e086bb256214a47b384c10e561cb407b939e921f16b40678aeb121711d425889e1251924061f3946291cb239499e81f51801032e3ad87908183004406080ca912b0044063889491f323cc5998363165d23ce1b28367193523c6a29942c91df2ccc0fa8b1091d71baca4e48e583ee080c5fb477986da4aba331c41522e5197e38c8c7a8bff139442d45fb8df6168498145f5a5663b0a1fbc5c307ed17b62bf85870bb516c637d930289470f8c251456986d64a7a259d2b32681128e1b5934a881f1beca8f440d8a764aca205c3df2625008640f85430fa10046010840f0022103426085c52ae6049a185c30b024d0ab622484631fe900860088f1a803f0344256401180421b6c0084019a4b64e02008c019131e4ecc00c898f002216ac010956d0da64d0a008c01f00220b0401040118032263c010801f0f1a0ab42f685fb0d32004200fc0210d5a007c4a78019131e55dc4f989130aba276c4ea92fb13d9007e00f869d0816231490881f5136a25ca205c1f512b1007e35680208023004400f80e3130e24fc6238976855b261c4ca868512ed059629d85ce803305945028019081616d434e89b511ba20542e78d6b024d006600c80f9899a049a00cc01902ca008416291b88033102c2da80210d3a103400c801f04021ac447883df0ee2235c46380f90a36535c475922f0559102e010954713310b862bc8536855b23cc48087d31215096e80182e120210596207840b02ca12aca7288eb254a07dc4b68945077a25b4010954712e6165434e89b511ae231ca8a876482cb07dc010868f0cf2551c34e81652b0a16bc48790bf28be235c463859b0ece0ee41de899f245e535a0b2c97312da25142cd83bd01b3442c4da4021804223bcabb80d9055a55b44d7875b0bda17fc0b2955104b6128c259895512da19fc3829515240112ce4d789132ada17b400885ff003e07cc0f8893912522394496867f057e1bec071891901661c1482e44a392ce07c4499425b82ca1d6caa882ad2ada170c4d785ff024e128c1f383412a8a0f0c12d86628947128c267895503ea273a251c96703ea279a0b2c5f50bda1034205865f02ca049a156c5fb0bda1a442d592d281b3263c2fd85ed09460ab434980d90d21128e4c780212b22104626c8126855b0084207840b29ca2834093402191de1d6cabb8539081e102c2518021082215a43bc898f055a23e40e68923248a16c44c080cf09652606ac991b90ade080c4d14923ab26248c47c85af137a46e23bcc5f50bda103420585c30cbe049c2ed85ab04b646848b884432395178e2f1877923f61cfc8a747798e761d248ae45e3a2b648243a191f88ad3104401084a311de55dc3bc85690ba61e5a2b4c75b248a001c726825a8823128c2fd85ed0d250b86221902e804300841709597131d0b8617084a3268617ec2f686930b56096c8eb42e191de1e2c4c7802129ea23bc3c587790eea55dc2fa85ed081a104432f855f0a6e06dcac6812684b7269c51c89b30d062842010c4a30bf617b4207840b2a3623bc4d783c507ce128cabb840d0022104400f85690abe171c01080df03be06cc0df85370eea1002010c8ef0bc6171c1e281cd07ce1d6c2fd840d0042004420785ff003e0ae412d84c307520b8498f8890894723bc4c082bf094542fe100890a930342fc47789af131e080c4c050bfa17e55a415f82acab2f07dc49f50bf91de55dc3ad85f50bda1034205865f024e059485f5569894623baaa2c55d02664e0aa8dc69329c923be2fa85fb0d7a1034207956911de08044c748efaa8a17d42fd86bd11de1034207840b01e6146c26184ad0b82033c4c782b92a3555162fa85fb0d7a103420795452ad3170415584c2a17f554485f5545824e263c50695690f1e42fe206840b22ee469c22191d0941b13642668a0c9b87370c6c4430b8616551227bc4f7217d0366207840b0b5e0364256490f8402243a47cc20311f123ae0fb820111d556561d98bf8924707f41018922a9af0804a6b48f9840223e24dec5990b6e080c2e7856f13aa221c4d188c71d621f4c4de51b98406273a331c5f50bda103420591932372110c33191f4ab27080c4f6559183ee259a251c5c9081a) (ReplayFast.packedGroup 6 0x161c1ce857f07460c940d781b706223be40f18f8d0bae0bbc2e68dc71846188c0ea93a91d9e3e944db8f2d069a0c8c6d5432580ee02047be803f1e3a3cfc2c783950afe0e8c19286e10db63e74a88927d007a010401d83111df2078c7ab84ab1d9e0bbc0ea848b18390c962c381271e0e02047be803f1e3a3cfc1ca857f07460d247ab83251f1a175c0e385cd26ba0c4c7d082f11bca07a426e8edd022e2b0a192c0810b0e049c1a48f5700823df401f8f1d1e7e163c1ca857f074606f41888ef903c60bbc192927d09850c9629c8f0700f23cfc1ce875b074610bc046846b1f4a0d3c426884f064a48444638db11b5a36bc60c89b50d864f121a4cf071efa00fc78e8f3f072a0e741d1841308a606447c6808d037a3e941a783111df20c941778dad03d2137476e8117157108ee0ae8a7303e229620f2c465024d032e147805b04750206093807702020904065803f072a0e8c1aa8f1d1efa3cb41ff834903ca089c757956108ae043c0158fa51eae020419f8f0703721494a048efc86930ffc7be858f0b0e15fc3ad8f8d08a611843118f571d5e01ac02085d706910d5603b835507fe3b4a1aac0cb03ca0d5419f84338866118c22a8ea288675284754435581923a942318da683cb163c2c381e5098d0d263ca80910dc2066e08c819a867f1d74a2040cb87fe1b6c065433daabe118c2328f78848301dc11f86db05050646aa68190847f0894a7e422781923df4757844b1edd089675a82fc833712c419c41019d7a01da072c63d00c6422203bc19b02023ddc03b822501ca3ea40808f770336531430d85870eb6163487b8fc5047e3c3c29b850f19f101de0cd80e51f5204047bb80770c82089a03bc19b02023ddc2c3858d00ee14b429b94c5047f1eec75d844b1f15084e21a87e880ef04047bb80e51f52066c1098fc500ee0e741d1871b196a0d543228227a746531203bc19b02023ddc03b822588663e6203bd41f00ed084e0728fa902023ddc03b850904263f14285850f1f32507c78742138eba1d6c320872e83371d6c0cd850904263cc4ab1955919b5084e00880e51f5208947de863f033614240808f77007e3c943af875d0eb6260c66c8cdb26a2180c7e186050c363d9410987f727c20c7439087391f890896080869d29f9066e08094fd0022334c0728fa902023ddc03b803f1e4a1d7c3ae85870b1a18fc4c18cd926a2180c7e186050c363d9410988431e463cc40cd833f0a6d084e01c927325263dac381822881cb03940808f77042611247c54213844a3aec03b8213067e3cc40808f772ab6191c7de87b303ca3ba2112c1010c763dda109c1011eee161c2c68fc5047e3aec22882131e1e14dc2878cd2842704047bb823f1d76114401f8f2500563f14318860d0ca61014109875b04823cc41128227063a0cf49f088a31f721fdc3ff87190e264a4c2f28e5d0cfa20a2113c1011eee114401f8f25005618c4306875b069213dc38f843b249e4b8c11344f791461c646ff443b84ba194c1128451007e3c9401586310c1a1014109871f0e2a493c42187e725264edc44e82290cfa19741718fb90d7e310a1a4c75b1cba1c6c6fe433d8eba4b22120c1011eee01dc3ad833d08a2336c38d8cae847f3f1409381011eee194c221823f1ec906b62248126820300443af875d035a04047d486430c36180c00793dc820306b40808fc50ca6049c7c584631d7608fe9b38224835b049c7b281ad1f5211547c541ad9eca06b475d84571f1506b63218f65035a3e6401f8f25072a0e8c035940126a23bfc18c92471f8506b60d68f65047e114c7c5423f802204047e287411f52190c3af875d047e260c301423f8c321cf47e141ad82023f149da87411f51040609381011f5255847cc864d035a1d7c3ae806b0dbe3aec30d845b1ec906b6ab08f99035a3aec2308f8a835b01dc0808fa92ac23e64326803f1e4a0e541d193b526a222947b28fc31dfe0c6427b922a82035584072cf99024e117c7c5407780ee3d240728fc11f8a1cfc4318fc281cb3d243ad8fa90e925524a2e8fc280ef03940d68f770c7201dc7d48f5f2a92148c7cc407781ca086c0d68f772a12194403b8f49007e3c940808ebb00560e741d186190c363f0c7b286130fe220f47a78f992552426c1a741ad8022039410d875f0eba06b47d486451226180a0d6cf49007e3c940808ebb0056114430681ad1e1e4f1c3da92930e5608a20d6c0e506925522072c31d1e9200fc79281011d7600ac1ce875b07463cc41a6834b27523ddc9f087f70ffa4a4c9ac8613035a3f0c7cc872b0a4e08a47f3860d1f5101de7a4803f1e4a040475d802b073a1d6c1d180e5063a10ec03b8f31069605ec03a8f7727c21fdc94986131f863f9c39594851f5101de072803f1e4a040475d802b0ebe1d740378077048208fc7748f770dbe244c7d484510c62322c07488d292273d2401f8f2502020e541d186190c3650447e1941505e2327221dc39d07460d34039834e81cb3d242c3858d01ca01dc0398f771e1e244c7e285370875244e3ae875b286503964898fc501ca50e47bb40e59e623d242c78587085e18f407287fd257a4b4478740e59e6218f44898fc51e9200fc79281011d7600ac3ae875b26b206b47cc89191f86184c3f4921f01ca4af4787806d0a4e3ba439c828f0c8e3ef248cc75b28b9244e798804f1e92)))) (q (q (ReplayFast.packedGroup 6 0x3c00b80928c9f0fe41c68115043a0864142863d0c6718cc49e463d8bfa17bc90686908c6707d44bf4631a74a26d2317c3710d1918a609386238cb647d2309c4cf024d18363c385f70c0214346c3833a8903170c24046078b421bec29f952c8c0b148c2624603849e4bba2f2c93d03ee262a0d5c78d2a7d06a6a6f81a7a22225720d0c1a7034206a40d58fd0834f069c7f7819f1fb1069e0d3819d213d163e0fc89048b1b483c97645878796037a285c0fb08d513de0f989690d022502258c1f312c512ae25584b12152115c85144b1888a112c85244ab9faa3f4c21f8fd688d711ac0fa81ff11cd11ae4a581f311e910ee0b08f00886b25ec37e899288670f4479744218dc20cea1d1c975015624f21cec0af015a301a1aac06d00ea146a0d1d543153a2a8433f8aa2833306647f090c3034642520ccc3551fae066484e4355831e06347f64349aae23fd206ec0130012037219fc16b06b61c7c1ec9226862b0b5c1b68314867b1d5c2d08780865b0eb419643258b3e105424d431da52a1e62185c7290e460182175c2eb29590bd62e1878b07ce0d02179c6fd06c654b2178c5ad15d90a9635b86b300c10a0e0769238848719c43248060848316ac2ed423f82de05cc0604011802253da114c0112531089e00892d6844b00447d6419b80221ad20cac0110d510646008936a83070044762410580221a1a064c0112675020600892f680c3004430140238022008a029c78f013900e60d99252806f020401b80390482049c01f8395073a1d6c1d180c9020a4ea484d8525069a179caa5843325e60c4419f80611932014c6558ca308c61c847c3410581920e741d1834b2aaa041419f81831f0e11547b0418383061154aa94183867e553a082c0c9073a0e8c1a595551e8d040665b820114fd03261d180c90ca606449b3875d073a1d6c3dd834b1e8e43ec3984085a2a627d2041c4e900ab16846264039806e02043af8055043600e47ca95571ed2040203bd23b069e090a01cc08500aa086c01b8081007e01dc78c8f3b1ea60404a8480390f6a3e549d48f03278e0d247554039807e3c6401c860d24e64a4c11480830c3e089203bc055006e020403b81018eba161c3ad858d10f23e5203bc037010200fc03b874d1e2501de02a8085006e020403b821b2a121d343028f330072040408286e10db63d0479c8f43091618bc9314105807204043028e5b05063d0c3178747116a498c7a2889b0c3e4a4c7a086850f45040635f82831e861b043a38f410c3e3d12042c081006e015404286f92aad021610d80851e763cd47a284592a12189479940858e9a3e4c314801104361d7c3ae86250c06193c7ca4055806e021419e80548197496c76f4055806e020401f808500ee040408286bf0dc21b6c7a6860703063cec7898ea11e4e3ce47a187a9019601547b8889726ba3b5c44d8ec71e6649cc949811500864d7a0c1cf4d0b1e15fc7a8874d26ba3de47a984ab0fe5041603b875b0f1e161c2bf85d68203020401f8104819718cc32e889925c2487c306805b01964dcc7a183230642295c7dd8f0b27523dca042c10100ee1b840408037024e163c2bf86290082060c9ae808503360242042c06b0109060e020858f0afe0ce4258811908420252082c39507460c4464e869b00c1040601b8081007e0e541d18101020a4f8c0ca4105820a1d7c0c18f3b1e523c0c42387f724e64a4c9628ef526ba3d4c01c87a304ba51b4112cf91242e3de20c1c74d030600fc1d18395032b0c4434d4183a6ba4dec7994105807e3c4c3a68f1882030204aab8036810b3d4479a40839e760bc47c9407f80fe020c68b867f1a39020e34286811ba101fe6e98d1f0d0637aa029ceb71d420e741d180531d3d00de080803680c300fc0308f131e420bcc77740618f420bc417a8ef080a70d347d94037807e3c740408f3f006e3abc01580531e5a0154030822700fe3e9404287f72526184c7d08f7d08ae0cfc7ab407f8eba0e743ad83a3275219341a5873080c3020401b80531e5a3cfc1ce83a3054a3e9403093a90f4901860408f3f006e014c796803f1e3a3abc02a802b27d63dba029c1271d5e020c11380532ace3d5a029c21b2a123cfc783819900a600fc78e802b073a0e8c3128fa10c261fc49ac807f1efa11840828f8d1dba21ec151806081073cfc04193a90c721494ab28fa4810700fc78e8eaf00563cfc7b78057044e060c0c480830f6a4a4c3098fa1032a3d5c30a92be832b00fc3ae839507464d7431283110e0d060e1138eaf061600fc1ca83a3032a060c9ae83132539060e01f8f1d1e7e0e541d183110305065601f8f1d1e7e0e549fb812503072dd477c403781020c940ca80371db643e411280410322049a01bc03f1e3a3cfc7969355001a00f40208ef91eae00dc3f4921f25c208fc0c1831d1f4a021403187451ede552c7c6431d8a124ea42938f6f1f1a1104791423f9e5a0e741d1831d069a4f849d48f6e832b0c9401f8f1d01023cfc1ca839d07463c1c0ca82e306260c449ae803d1eae43e430a803906963cb402f82290fd2487c04288391f4a50e47b741959e0e0c9401f8f1d01023cfc0ca82ef1df200f411f808f022e07a476e423f807a00540ac4195864a02040ca8edb047d06567838f3f073a0e8c1a58f2d064206545b843499db60892192c0811efa00fc78e8f3f072a) (ReplayFast.packedGroup 6 0x1fb450a47b7824e184c3db87f3143a196c20184050b3e154441484670faa216a41cc4030812101c2cf853d092617fc27e47b78806101c3db47f388fe1fca41ac4cf09ae23ea414c9ff099e100c2038493092a1a0c053842513611ffe32d84668c67100c20386328fe319fc3f847f38fe61fde0fa896a8fe719bc1d98403080e07d44a8895317f219fc26792028fe3100c20384cf2ab91ede1d985a50f6d1fb61ea87e7881210143f347e98e32516c45e47e78e3222f42dc945a8f6f19fc9018bf88f6b0b5c1b68b1a8f6716a42d18a1c8a2717f443985128ed31e7c3b447a98b52100c20486fb09f91e9e10289368d7b16a420184090dd21bec3cf46b58b5a176a354c4f512ad02de3ab84030812101c2d086fb016d1a4e3cc94548d1b1d5c20484070f321e0446288d727e61cf476f467183ea255a337c5a90b4a254a32ec67f2789193e4a6878b12e118f64ec8a150f1613d42de8a268c6719fcaae462f8806102437d85a10f3e27d2308c78b0bb918362d685d68bef18342fb44f58b4213d2306d26911b254a22bbc5bb03f619ec20184090bfa1d5c50e89eb09fe07c409884b512d515b637d85a109f913d62018409080e1d5c37d84f50aed140e1e08f1088a3140c2b68506888b11448c584452369114622e845122d518067238e708bfb101c20487808bef15b42b587190a2117be36688a71369179656582011be9163e03893a08b0f4d5c093450b875e0fd227bc59b0f4e4d0225fc5ad27f912c612c80a488d70e5c92a430b8b820cc2007c00f061508fe007823e8487003c12142a5801e0a9221ac00f1129030600780c087f3003ca474011801e0042113c00f044d02ee00780ba844b003c112419b801e066a0cac00f03290646007819087e7003c5914105801e0412064c00f0191060e00781828747003c4204061801e0182011c00f00450a5e00786710c8e12fc8a2421f95b607d4536421ba5d215da10cc3df243508561e48960834f029c3fc40db849e0a5a00bcd891b86474422e901e801f003c06d821e801f036c00b800f05720afc4c88975132625e41de824f034e26145fc88c5119a48444028c0f10a2265c05982151279069ea9f938d0bc9036e00b800f01b6069a0d4c0cf27f5036e0d48017001e17f42f782b9057e0ff41fc938d132225d44c989790d26036c49e8681077a093c88c93c5014e4ce20d4c017001e0e8c10c82b9057e0ff44c8898512ea264c0d48979077a2fe400388c50d1a484460789968433005c00781a78c661e443ad821b034e086210dc00f002e1e4410d80170591086e079821a874717f42f78690835326444c2868312e9005e00781a907461b6c2628185058a25fc2fb8017040607ec4c5891515ce4e7a1d1c00f058a087e1d1897e8353003c162821f03520e8e31982032766262a0d4c21f001e045416282c3057a1b844ba86b5132618cc0d4820303f626144c589150d0a34ec797897a843f003c162897e843b0ef49c086850f6d06a67ac91190b5e06a210dc21b043a0fb4a144219839a0f2c92840db8afe1604928400f91da036c007820103e6262c3f7893c841f166c3e887d2801f0864476800f03fe27a2007c6a9001e34ec235400f801e07fc476400f81b626ec1dc86fd001e15744e889d70b42007430689ee803b1844a94400f91da26ec37e801d0772142c98c800f139604c42d289d10eca232c272924315ce275a00ec5ad0a15003e2d6800f003a078c2c387f881b723b406d820f03fe278a107c0db11da12c406d88ed146a0804515820f0b1e12d40988215147616b410d821f1a7628644e085a10dfa1bdc46288cb242213949218a210b7e15742ec925d1dbe0ffc1fc83f31389083e06d8a3511da17f42fb85ef0c020eac1df83b912c627041d18a2f041e18bc49743a39a76163a10ac1cd078a1a3206dc8ed03fe25fc2f785fd042a0f0c349800f003a0f1406d83fd11da13dc1d19060842b085432e85ef0bfa0acc34988ed086a00dc9284435839a13dc00342158cba23b42fe85f70bde1804a52843501d2080410a863d0f163b9c346463d8bfa17dc35e80e903e600dc92881cd0c7a3b8210ac0e90c0217bc2fe85f7294a085434692510d7a28c43518ee2886b10d410089b8886b10d42fe85f70f161af40f98947039a54449284435880207cc10081f9128e027448d81cd06e2193c92884351f85197630085f707ca0f9c1f1866f07f219723d2c36324c109269f28248863f0b7418f422384461fb43f8927b26b24b723d1c68528f11e861b286fd051a1c2a3b1c8ef0e7f07c40fd8bde8e5704f4ac34729889e55c238ac455284d15a61f185688c2b1854a9c46898b7a40f2199c6890665097e131825e870b0e14a2b4293870a0a4a197c3d7065d0136278804c80230f2400842d987420b62385c3b50ec508961f582248e0f0dfc8ab46df877a4e4a1fdc20126990c2e2e3830b06810b7e16f83fa8d6b0f4c64446a9a65623d40fd88e28d1b087410f875b0d0f0f9c1d4467d87da0ea2337c5fd0bee0f9c97f438785aa0e1a32ec99712f225f435187310cdd163e2c7892e8c9f17bc3008d3b0e150a1629a859284330864101820111e908664ee81ff1205069e1fc838d043a08640d38285019a18ca31ec94712c61a8c4b741a784fe193c2fe85f7106a0fe400b84c5030a18f408d94df0cba4e7c57381a68cbb)) (q (ReplayFast.packedGroup 6 0x219c2729211119601f44a9895704821e34327896b12ca168437d87610d8626d203ec5e100fa17fc298853916c64e345098a030b7a13d4507407d8bfe01f42f085310a7223f447f85ab279224343ec89088bff079c03e85e10b7e17fc47488350b5a1e9a2ffc1e70bc214c429c85bf0bfe16b40ed90c121de176c05381310f1a1a344fc84cf14351a362018409080e167c27f886d09ca1f94465849b0d1a19fc414468d946e4e044d645ff8bc2079c298853912ae254426787f083cf01f42f085310a721a340f3895712a223a43fb886d0fae1ea4162896483cf01f42f085310a72100c20484070b5a076c86080a70262079c47f83838b3e12542ff84fe83cf17840ed80a708fe0f1429881e70a72100c5b190ef27661e3434b91710706286c51e87d9146d0e0e1c1868313611ea620184050ffd1a362f085310a7216fc20184050c6621b43eb868d0b5a1ea44fb84670cb62e6c50547a98bc216b403e85310a7216fc2018405271a23ec233865b0f4f2e6c483468d8c6621b43eb85e10a6214e42df8403080a254c4a884670482196c3c689648c6714c429c86330fee255a319c07d0bc218cc501938d11fd18ce2f085ad218204c403e85310a72100c20484ff0b42283c9c6890880fb14c42ae85390c661e9c34687a91406249c03e884f0cf615b450747f3826211423d4c68d0f4e1784298855d0a72100c20387a9125601f442787c90fe6255c0ed80a7092a169450e47f38806101c05685a709291ea62f085310a72100c204859f106621b427f8131096a1fdc3d487f290671a343d385e10a62157429c8403080e1f5c3f2807d092a029c05681db12211a363d386330bc214c42ae85390806101c4fb892513f2167c4ff82050ada2544436868d03b51e9e31980fb0f4e20cc4fb883513f920ce26884dd14151e9e29885e10aba1e9c49282050fde25423d3c5310c6617842ae84d1124e08143f789528c6714c4319855d03f224aa319c5310a7218cc35e86330a6215743d347f38b4614c42ae85390806102427f8139126d18ce31985310aba14e448889510fe601f4427867b0fef25ac2b6c403081215b23f9c63312a214c42f0853909ba1fc64b2942f12e225ac3ecc5bd09e918ce31985310aba07e449b46338bc216ac8608131241a14c42ae85390806102420285a109fe21b427287d7119618cc3ec846700fa13d432d85bd126224ec3f694368fb351144d246338bc216fc2ed878d288a26b426e89a48bc314c42ae85390a16100c20489c913a6248431989eb0b421bec27e84e511961fc44f285e111ee134410289cd129a2324a8f89a08bc3142c29889d313d6168429c840908061bec27e84e5119621bc3ec86330aba24843f989cd1e962684877894d02720efc2f081d88fe7142c29889d313d6168429c840908061bec27e84e511961fcc35e894c8fe725841d586f68fe31bec2d0850b1392133c26e89cd11ee1ba43b2894d07562582319c5310a16274c29c863313d6142c4e48403081210142d084f50df616f427e89f110da1e1c3eb87ff13c918ce28585310aba24840f893b312990dd62018409080e16941ba45318b7e18342984383880e100c2d284950fca23343d18127081219fcac18761070618cc37d89a921de16f4486468d8fca029c24a463389a2100c20384930f9222a43bf4531a632142c298868d0fe225344e489cd099e18ca3f8d3190a621a343088a1312e228fc3f88a008d1b1a342ee87ed8f1a1e2c51e468d8a1627948ff89f08cdf154435e4531a63219bc29846338c6627aa298c7590b7a17f446b87dd07c216f42df92cb0af61dbc4da870f0d3a14c46e6888e86eb19fc1ba466f8cde25ac2d38a0e8a17142c346451388121014289468d824e1a343fb450b8a1620cc98c85390fe607d44b887ed12b520ce0fd93190aba1fcc0fa8910906354fc50747f78fee283a3f9c833024e20c43f9850b143e049c41887f3107a4c52419c12710621fcc43148318b5a142c0938a3f07aa1f9c5128ae7112d142e346850b141e142c34681270fef280c3f9c5510c5d142e28586718a724c62285c50b112e1fcc42a87af0ce2142c90689b1075e34ec4e1836307a60fd23f9c6710a16049c3f9865b0806101423384dd121e2422338c7f70a1718bc285862f0ce1142e285836706c626fc938892a8a1718bc1d983d3241a049c3f9865b0b86100c20288330dfa210c3a9870f0a1620c43eb87ab08ce13744d486810d921a743c2838d12c221ea285c3d3241a142c0fd899d24e2245a421d20d117e1ebc976850b0a52266a419c3b30cb61d5441988be8fe74ec42d585c31132175a3dbc04726c91a363db868d14362254421468d8d1a1fcc8ff41e7899247ac0f347e78a8e1f9a3cfc7030f3d1a3643c884d113a27e42a38a150ab624ac2de8ae7143a1654346489d8aa2049a44ac55113f921363f9884d03ea4c544ab484d909a18bc43c87ed144a2b9c2d687f690f3287c43c855114011fce3f988950a7221e450f4895912a14e40fa89570c5e25aa44dc5fd23f9226629c884280fb100c202807d08d1225e0fd8936912b14e43db84bf108521ee47f862f121121e63178a3e8fe714e43f9855d109a218e0fd892a909b07ec31789368fe714e43f687f30c5e28923f9c5390fe5211e19c91470012540a421ca1b0c5e28da420d2b909fd20f629c855d0fe7) (q (ReplayFast.packedGroup 6 0x12fc3ff47f78fee20a60ff8a888fef2a243fb87ff83e630e23fbc5fd0bc20b34544920d03fe34ec7178db71c361fc61dc8f9b0cb638423f6c6fd0df6375a3f3c3cb299d17862f08cf28fb320843ebd33710a11ece06a92668f531374a1d47a78cee01f23d2c3ed2b151e766168c6884eb09bc13a83a88f371c0ca214781829e071a392c67f0d023502361c14d01a6550235ec5a129691ace3ae92a0825f04bc011407d80fa1e7233bc07d0ced17f62fe8b3a8d533d6493f928e8d1b00dc25d466f8f1654fa327c6a3070319fc26b88650d960e041be92188c7b11d434e84a48c670adc69583bd0dee3892317c3eb06771e1c19d45ffa3d613243fc45fd83f22a222f0c201151115dea6184a28adb155437d828d0dd114f637e87a48a271a0414c45058dee496c9a044ff8b1e1b9227ac78b250111a61f5872d068102de312914680fb02dc0fb807c801f1acc007440987d61c943c240b7816e01f2203c79701390d062e4834081ab031406a8022880b10e4a8743838e06141205bc0b70a9a0e0a201c14f2546224421a8175011207121c1c0b70aae27e21bac24f043102de28980b700fa0dd40fe8383040214f21c1c38315d6166c2da87590812101c1018799118a100c1d583cb078a1d9c4d086851399100e2cd8407081216d43ac8799110a173c4628aeb03be033420184f51405100e9c084cd13490e0e2da87590262100c1c18468880704c42cd85b50eb21024203938d0f320e0c462892b029e10121bac403016e01f428984ff026216d43ac8375143913fe2da87590812101c4f590c10b2a16bc5078781110e173c26689fe8807080c03e43838812101c2d092b9080610242d084fe816f02dc03ec07d131902de28980b70706165c50e43838a2602dc1c184030812101c2db820112120b149c68a37141e28742699395110e1f2433d849509fe029c9d640b7816e166c3ab85b7040617f444382010a7a173c27a89d3058a4e3450184d3143514f62db84f511fd0d061a087850d5a1e5a05bc07d146602dc03e853d285e28b229ec07d0a7a168450b453d80fa285c03e856d0df61394465951f0ec226ac33f920d1411145e91993808a2725ac03e895f0b6e1aa205bc0b7142d142e0b78173086911a610189d2880b26fc50183b9058a0afc5fc95350ecd0e0e10189ea86eb100c20484070b2e2102178c7190bc1079e03588b2816f01f431789de80fb1f5c03e81e706ea02dc513895b08d20bc205bc63306ea079c05b864f0fae17fc20289710b5a076c86080a702621af42018409080e0e0a202c7d700fa142c2028469969a1592202c7d70c9e18cc17a870f06ea02dc2ff840308121014203895112d61684a9f942f12a6259433f84931072215c42d870310e21f5427289490a2e11a427f8c33031a2442285c0b70bb90bc61ba81e7016e01f451382f112b50dd61ba807d13110dd60f385bb06ea142c289853d02c624ea29ec7d703ce0dd428585bb0a2605ac4e383e302be17fc2d180b706de04cc1c78a3f0fb20d3a289c5ff0b46144c3ab8a3e8a1716ec2ff85a30fae100c204840505ea1c3c288868d10e61d5c33d8577126e13fc619813d13850dd629f85fe83cf049c1ba850b0bfe168c29e81e686eb02dca9f863d0a16193c2ff866f06ea27dc4a9853d0b5a1fda1bac63d0a1616e43ac864f0fae100c20387a706ea215c24984950d0a029c0ed89650582250a337c7d70806101c507896b03b6029c24a87a710ad18f605b85ff0b3e16844184633816e14e42ee450b8eb202dc2ff807d0a16256c2de863d0b3e18ca31ec07d0fae076c05380b70c9e100c20484070f361f9424a8633aa7e281a285c5ff00fa19bc4fd40b78bfe01f405b850b0fe227ea285c64f016e142c2ff863312a225ac29e85a103cd18ce32780b70a1617fc2d187e68a171f5c3c585ff00fa289c5008a3f12e21fb429e86e90d861ea205bc7d70bfe16b486081310c66142c2dd80b68a1718cc2ff807d0a1618f44fd46338fae1e2c03e8a250c6628fa327c5ff00fa193c2d087b30c6628923d9c7d70c9e16549e485ff0b4228fa327c7d70bfe01f428587b30f161ffc5138a010fda28fc29e84dd099e15b437d890d142613949c688cb060a193a3ffc5ff00fa142c3ff89fb144a18f62a8863c8fff17fc3f3c53f03cd1ece03e85dd0a721ecc4fd87e703ce28023f3c07d0f6627ec2ee85390fae0bd43f389fe8f671ecc9a147f78fae17fc2018409218204c427f87a710cd1ece2ff807d0b5a1ecc3f8c95b0cdf19bc51247b38bba14e40f387b28fb31d5c387868c8f6716ac3ec85dd0a721f5c3d98a13141e0bd43f3c7570e1e1f9a3d9c5ab0fb2177429c84cf0bfe1fc43d98a3e8fe31f5c17a942f0e1e28dc3ab87e78b761a323ecc7d700fa289c50384cf285e288a3ebc50b13d617fc03e850b13b2272429e87b38b7613d23d3c409080e1d642dc87988d87231c42745ff8a1617fc4e946bdaa7e284a346c409080a226a2ffc5ff143e0bd4387868d12ae1ecc50e875713f201f450a8409080a151c2dd889a8d1b17fc03e8a1f0f162d342b282f08bff01f450a85ff13f118ce4ff85ff87c21f9a2f0c3650ea114c632d874e83cf1d642048405080e16e438c941a80fb01f4298855d03ce01f4298855d0a72178435e89368bc307c403e41e783e224aa03ec5e10b7e142c0f385ff0c66) (ReplayFast.packedGroup 6 0x293a1a4d4f329e20d224a3c947015e02b45894947948202cc5224945918e1bdc5d746058d7608f496580f30c09250e56784df1c052506387829292730f04ac4422d878e08b2496c8c5252e232a48cc36b24791e0e94a878291db1a740c248e783fa1e9c59b47fd8d0638ea3d3c7fd0f4e24e42e58e97127208042db81fd125a15c448c889914b615642b747a7927207f42e588e70d421e541018b9f173a19fc3d388ed079612645cb48e7927208040fe89410ae222642ac88e692830ae43fe49399272539a49fc6fb16a124f6a898ae292770fa47884939857a1ff249bc4d30add1ff60fe87fd166d24c6146881e92532ad45598499155d244e24c8a9e8ffb48744898931040e0f142b8892503fa2464313942f125221643fe488b9116173a403c683100d24ce127944892634874496c1fd125a548a497c8a9124d24b61628b41167e0f1424c8b38900f134c4098807270d24ae1de85048fe708043f9491383fa244c59b49298b964c6c3fb49278efe049a409c599102a204c9d7492583fa248e1008a46924307dc58b491b8a96083a48cc2011489244e0fe891316862d042da8b2b166a245e9168126922b07dc5944913a43a0afc2b8462d8d0618b2488c6851d29243e1008a76921b133426a8a9a9213133426a8af0920f2c3c9c08aa48c97192c978490596ae4e045e849038cfe1a0c5ac490196222ce409e8b2e91ff2eb420a8bc0873b0e7453b80b31549226626984d514b11b5e36b8898888b111457942439a6e090a007c00f27751e061b8878091f30fc447c450387c6140a12fc75704bd23c60c488f091fb15c454e48fb8df630da2c1c5c50b051e9e5ca84d31739106633f94b4882f106420b87a691ef37e49c08d2291eb1a7434186ca91df0ebc97645178766145a432c3bd10c923b634b91d682a70f240a981de896716d425948e99ab219fc6ad48e794b629745228f8f14a1090e9938242876f0ec41db933e91c73c248f048d387c65622464cb0b181e2c3a461cb0d09a62bea45fd01f21b6063485845e38cb2178a452c8a50a65003e1f3800e916b0f8c35947438e861d248ec48a78b8e4fc224fc4eb093d19a62f58668914b13ac398472784aa029216fc4eb05bd0c7e0bc831e85bf1c9c16f48a380824c2244dc5e7246d226699393de912f166c2cc8bb684df49fc9464235807e0f0c1378234876f0ee41db8c3e88b3119422c8ff6912b11e4565487b8a9a38b243cc855032121be0ca84370661218e56684cd159d01368a38625009908b69fa822c90ab073ca2c44c18082012c0e242a588ea130453282a48ceb15ec88c41378cea29bc5298137158119f63ad82530cf9213ea538a4c909b0d9c93b45838b0614da421d01520321b0480b48418a9a35d241ec17b02f2008a41cd3351b7a1bec6da483586be32b2419c57b255915662a6855914a5140637d850089b7371438a958f22bd0f6e1ea83df07b5111626d84d51c91096e222825a8ef305dc3bc417182ea05c2069c0c301a520a62a68a6e8ae315c43e047ff8d3a1c3c48047fd94a612662a684988fdb03e41074573899a4b0a0b8c171004515c63f694e68933134c2cc86fb0cfe4b9c46588cd119e13943f288150b9e15cc2b8849927563db23fbc1fd14b11fce0fe8a508fdb482c1e586c30fda48bc0a78371254622442bd85790186008c0ba81c300d201acabe853729860e5c16d88d526164c1a3f6c201150e080454787ed040216dc90687f3157e2b14269867f1d4e40cc9ca47f384021fb490687f3150a134c54647f38fa6233c40a85b727291fb6160920a8e0f105409346f5802a00240ac46f3918239ec5e14677951207fc6624633a87e4dda2fec015273d178640187068a5319dc3fe438190060eb41e8824f262252ba069c0d300450d16719871b1be5096665a871b19f104b61a286f328d504ae67b812b03e62a22095c5e10bfa04ac544812d04b20e0429482bb18c914a66228c5b09ba196c2d086fb1c821a041598bfe8703073469d84b5026216ac2e08475263214e401b859309ce33a402a8ca284b32f9c2f0812b025a17f425a8147029a0f140ed85ad039a0f942e080370566037c12c80a10752164c37a8306825b17840958a89025a19bc1c08c1518d254fc3c68c450fe231921c0c5fd096a051c0ed8d3b0b821fbc23a84a5006e34dc461412d8bc204ac54483810a5230546348c5101d2193c09645298bc217f40958d3b0d362a2425a814d1a761fb43fb87ef067214a43198e6b1cfa394c26886628c6716f43198d8d1c861fc6351865b09ba17ba319c67f09ae2b64720865b1b0514a67368de31d1a39541dc865b1f350e0624e8b630d3a305462880e9070204b642c8c6505822ffa095c82915121ffc3f885fd0bc21fcc2948e330b7a4fbc0e685ab1c66170423a953f0f2218cc01b86b128ee23142c9830b01ee06449088ec90c72051c096812b0836078c8828df28fe32a243ff85fd0bc22a2469d8db70dfa34ec70d8e250d36384420a84d10bfe45ca294ca8903fe1ffc2408e2f0fe214a470d47f19a761fc46db47f390521fca3fbc5a10b4a397a3f9c5e10bfa2a243fb87ff1c6635dc54485bd01d21fcc70d93ef241a34ac12788318432170423a869d094a1aa23f9cd3b1b6e1bf42d685a510b2207c69588cb25960f2c27285391c4a078c70884150fe51fde3fb85e11512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3a1d1cbb7175e168434083bd01b21a8c15c8b6482af017c15f800f00be2cf434b82b91206055c1d185a508362fe446288cb119a484427287e5181e2d1458a8b6701661bec090812688370efc1de8b128747240c5ac8b2716da0a661dd80b30b7a0a620abc1db23d6049c2679171082a2d9c2de8ad8801f055c02f8b3d057e003c5da8bd317a21e2c5b192810bba54c429c841a801f1a5c1d18bb9169e2edc5d7878b001e1a0437d9201024e186431143a38d2e240c1d182b912062d0423c878b0c26475a23cc5a517822d6c5b78b290df6093ca3443a383b62d8c8f58bad11fe133c8b8415780be0afc0ab4383a426203a0abc15707062ec45a78bb7077a54a44a288d687072cf41928b4102ae017c1c18bc516a61c9459080b3077a16f414c82b916d10e0e1f095290032235c5a88d6d16250c962d685652595055e02f82bf167a017c19283f102ae2ed45d88bb9169e2c745db849d07ce0bd43c59281104216a434e870f0bba2d9446288cb175e14e41ee880909ca11e405887c32665055e192838316861e2c2ee8539093a1adc34b815725020bd41d1841b88362ef458f8b5116ce240c32e83bf2731106e17a870f0f160f9c37d841b08f31bec34b93d70dd20d5c46784010f5a0f04184869b00fe480220dcb150b4a2c94589890312650e8e34b95311206475c24691930746480437d8b3887072f445938bc717aa2d6448180b30776127417a878b250216ec34e870f16da2efc1ee938710022024438933303d24db2192cb6317722f245ad84b502622d8c2d692cb17aa14e42d29381119613945e080b189d2140202fcb3d0706017c058849b092e0c945d081090b5a2e7c01b8b95149a2e4c26883cb03c604c421280a707c216f40e685a50b7e4b2c29c8b970bfe1bec20a917308a21a6c433886d24221f9420d8771092a2e0c34e846f08f2129224dcb4b149a2e545c980af173e51ec5cb4497972a0c945d08497093619da28bd05723d645da279c4e90d25126e5cf85a5021216b41e583e103c604c42d88b96892f19dc1928ba1172a2d2c5cf838187c20062192c78727660422058c05f172a0e0c59e80b116322e7c19282c316950c9634280b3172e169c37d93811196233427287e51726048620a855128960c9200cc019117902c65ca90ef16962e7c1de8685016216942d685bf0bae2e5c5c985390df61bdc20a88cb119a13943f28120816312fc5d083e1172a2e7c5cc90ef16960ef445e88d7118e02c202fcb3d00be0e044a9446da80a12149324381821216b496589570a720e042d281090b5a1bec4fa88cb119a13943f28127082a13f4228857502621fe40f180a707960c9424a868509a22912042c3d501090e060ff8a5280bf0e0c59e805f03ea2c745d784bf177216f48778b4f075e16b41e98bb70b421bec4fa801d118a2ec490887710d3a06c429e894d16ed069e0c288b30a35017e59e89670706017c59e40a98d0a02a49c040b18b4a14c202fc05f01620af44b240b180be02c42d692cb0a720af42d28b450d0a4e0446588cd09ca1f945b381270df61054090c45109fa04c42ba849b0ff102c615e8b6c80bf1d8c02f85ad25964ecc2368b4301620e0427940b196b22e3c1d7871b06ba163476f405f80be1d8a054cfab1199017e2368b430b5a069c2c180e701e225342d283b30eb20f4424b8b47123a1a1412785172702036446288cd0d4a1f6c404881d100a1a241488cd1257a048402f80b1015214a22c1c1a70b4a0ecc2d692cb08da2d0c1e884f3129a15940d8817b08721a742c1870f0eda235c4638531a70224fc3b244f38b4a0f44279853d168d13ce47c8516892f16941e8853c834f16b49658539276611b45a18b59034e2dfc1c0c94d0aca1b6c0d841a78eb20d8c477882d0cf62efc0938701082a114409881a7070111b63c393fd23fe0cec356850d030a0fac98380f10a464aa4a3891e90d321b921c1cb3d070613ca233cd37060d0e0e1c18b9512ce29340848425014e25745cf867f024e2e5c153c5a50df64f4415387608707259c4a9896703fe255c4ae867f0212049c4a4838314a501f6a9487190a8e2364974853080af196c20a8551092e215c42d92110faa139476f89b508ce11b422887170e221a7c02b86ff20be01f23c1c5bb0a7e13a43c14967a1de1d8a4b2c1f51629258e0fa8b26924f1a6c8a8456b89ae15aa279cb4109e625744938b9512a707fc5284927924e2d2c52683bd23aa3e6a1c1c5a5083223343f288cb09ca0ecc2d684150926560c2ba80a726021fe41e4813107062922279c4f3166d181635180d889e72cfc59e8b4112a6258c5b0860516962c641de89030b4a2084462887101e613cc0c2869d0d7603645d044f381e64b2c27993428c0b254c5b08b4b2702231443885ad276603cc96584f38f2214e4302823d0d762e6438784c50b7610bc2794963924e2d024a9c5a512c62e745ab895307a61a1429e94b516fa23341e48805256a06924b1c903124e2d2c4afc9592701249e2d28419119a1eac481892692b32564466495da65a29624adc1ff14b925663d5892692af2e7c0ff8a5a92ab303c1d683630b19254e5ce81f51649126e053849a9037169433f864f01fe206a4a8c7ef1639253e2c784c6929b0f247bf814b086a4c022b5cad90ad6206a279c4f3172d252e8b791c108b640524a4c4cf09ae) (ReplayFast.packedGroup 6 0xb5c1e4814f1122142c325441190323254420885703ee10447588bd89117133425947d18b364de426c87d08823215c16281f7082234345f8888b1a21104642b81f70b6e166c1de83551826305c2a686f7119e205420885ce86ab0dc41e0922f029e550405e80c7023251f40e183550451215e1e0885724e208045568aaf12520b042a68201155a16dc48b8a9291c348bc2bf814f039a0dc41e083e305ae09d491e488b878249c424c8d0a9083325440c82030b6e07dc1008c0d15520f244b08eb1108235cc48b8d0690db19ec3c1485783ee08045314819903207f45ae48199032215c162892490af206449281fd16d607dc42b8b1490b74acca94485787824e345b38b6d09322d9240cc2031031206e10a887c903307f45b047eb9a3a37449c08dea8fcb02b40558d168fab1bec60f47cd91aa1f0e3c482ca8f631ba463f43458e320d123cac71f15ad1dc647b8df08edb1bec5f2472b826217ea365c3df14a6296c52880192a562914160889889ab04e4581435d86ba13522d8d20d1a31137e44586ca89ab1c7c30344cb89be13545da43d180764cba149c721085a0aa43f5425f876a0f7412f4267867e2064a51412f811606ec097403584ce00d4162878f005100d665284cb04ce0f9c16282b9006a4e3415f829301ce00a41ff8cfd19022fa4648875707720f74127868110420f44a6a88c50fba202c40e82d30d320e1458d815f19e616ec0f74293806a099c9c684cb07ce0b1415f85b1005211d42e483ff098e1a743ba8cfd19022fa43ab83b907ba093c340882107a22314405881d05261a622d8c26705723242265c267058a33ea133c267198d0f461dc875729550bae0b7949085cf0ee43ab88c705d5099e2d88267006a0b9c68d920d04ce0f4c6f383b307ea20b44638c23293e0c12173c26707a6379c1d983d11bca1a0490385a11bb1099e1338cfc84bf093c340875705ce0b9412f8ba284cf16c41e98266886716bc26542e78eae4efc173821c87a3329415e8c91198e0f4467e836304cf55fc675421da8ca099a01ac21d086600d415f82b9190233f46528ce1192233ec67f83b506c316f4a604035994a087421980350eda0ad4a3a8c8119fa331c6708cff06c20ed4395476d886600d410e87b1006a0d843ca87710eda4552395c5a52a0910ce15e82c50865182e22987c288b30e3c8824421801a00240c3421d88420afc15c82c508b251d434b8cfd190232946708c9119f61d5ca4b83bd049e0f7437e88c5043a2074172892688b31084162860a88a7114c22c894a88a7114c22f84611ff510863958035031210841b0879706f645543d8c7cd0f6219fc0fd8e1c8f9b07ec71a444da02a536c22690048f87549c809436186c2331a3d8c1fb1c6d1de603a817e8e570af4219c2c31902338467e868508651086395842105861dc601a818906f51086395869706e60fac210472b8e560ad43b6c67908651cae34b86e10d361db41f5872a8edb108434b443399fa331c652843319211caea468717a93e456a388c1251db101de03b834a8dff13a443a85148d6f157c0e346a58b8a05c429b469f83ea308a1b0c36119491a6665282d5196d19861b582d72822198494486410ad11a4e1dd87cc8c9751fc0e146238eb24844404881d12821db2305c3ff00510dfe1bf87b08bdf1c3c3bc45ed87e24c7223cc5c901e611e22d8c3631949132e067890a88f31aec9e944198a2a4aec40743438e32182ca0741e186da0e8a01acce1198e11e400785b119f60ad43b587950d2e51d49de83d519fa0ecc2d2841901b2481c462869d24223b7c38780351122125c917403586ae52347d8803507d203cc84882b103d243c4285817702de0d0c07a8d3d0046132c0a681e08b6311e467d85bd19fa0ecca608c908b1b03c401145838a16070a24bc115030911e623c8cc686130c248c8872a88f3003c23c849719f619fc67e451787661694903449787a633f41d985a5240e0d8c0fa8be91d62329223cccff1d2e0b2220dc08900450e8e16b9480854f029c448425587d64a7c9a5864b0f090526401892e80e70d8c976405f82920544011405784aa4b52008cd2d016630ea007cb3d00be003c008805714a207cc4a8405780221e3402b83a3285e2ea49a185ed02ae106c29c8127082a1bec03984d123b6145c8bb869b009a251a039c6fb0b02290437488c51196484427289b51dbe4974228869d0e1e292c09b81850a06109c2b440578fde004619b8b370b06125c28481270b1a049c25a81db014e16b402b8131014e16c40618011177a0acc23c40118b4a105415385510df619fc228886709ca48444658edf24ba207c3878b8d16fa15a42518073002116c62d88bbd16a2196c1de8f9a8b63134420a82a70f4619fc5ab405789a204c45e88bbf126a015c32d89030b620acc5b645b18d4617ba2c6c4b50262076c053850914b22384529894900ae19fc52d458396c629745e08bd303b6029c0938bd50cfe0a9a298c5b90e324db493586f68a030f842fd449b8dfa0ee400e4497864a0cda23cca5310362d9a20dca5b03e62c9a1d1ca5303e62c7a0aec15d14b10cde52181f31621055e52e81f31651003e02f82c5001d04863959191066d003e02f8b3d001e0afc5e88bbd0df62ed42cf8b57120a1a1446588cd09ca1f940938121014e076ca98400f801e017c0ab83a3057e)) (q (ReplayFast.packedGroup 6 0x1ccc1d180011c5234a43408e2a87471a5c1f085b7068a1ccc3b7800111ae231c3b882931c621c9471742a7840e031c14d8819245e15f42bc88ff040616dc1718e3f1a66388c716840f10f637ec49b88c51c7a21c49ba851504d50a6e10182010b962b8c56e8a9915ca0ef428281e10bc9081e063820303ee31042e588e5187e0ef4171820704d623ec00e42078b96239410181f7187e372c43e820711ae231c9bc82bd1879081e92e95291dbe30ac2f78c38818f031c103416591ce132c0b2812a818f07f410082e30b96031c051829b0e520e8c9c688e71182158c15381810e664c3c872816b171e2d245c8801917090e8e52d94e9148a294c4958a4a85370f944148938818f172c0a7954105360b1406386b885370b8c2e5829b04d614241d187f30abe1e021d1c3710745081e17188a501460ae410348a583ee080417185cb053609ac45282c514ee29d453083bd003a1bec53748a585c6172c14d826b08220f040fb878f02662294474c1f717c9229647483dd11ea22948a98c3091eb0a4c5f748e9980e0a4c5fa429b86e20f0415d82b910520a6a3bdc77b23e5234e28a926f27290a4e0b58292914b30bc9bc8cb890db03cc43648999a2a48ba207c40f1c7d21e64748d4890330db440c486d8d760612414c79305761e3a3d2c5cb0f4a3a5a3f9c89124e253fca4181868f4f1534694477789a62f4a207cd33081e38b2394c3e107b22e42376c71919791b2e2e2847510f10d26a79834929e21ca4ab746c1889646a2265c899099629422c3c8a50a5d028e13588412a4607f405186c10b0e0b142c3820107ba53a45298a5b0bf604c491186ca8d83142446085cb0ac607f405185870f1e0d540c0873321ce47bc0b5930c8b0f14242e593051036158c4608793112e3e5c1018ba1172a2e5c5cf95290df654ac236c8d710da2372051c1fd0402028c1e083e708da1e2420082c506d61e9a236c0a3040207dc0fe85870d822c441e082bf0a1207349c6910d1182093444b85b316821d5c3768b57176a2ef41de856f0d0a13a437d846d28911bb659b8499126e2d42360c3c1040e1fdc52d8a5309321fcc9069267120629122c3c1fd03ee028c100850903021e9c58883e707824e3428488c10b96158c2c3850902d61c7c87390e523d251c43ba87770d22438437690df21ba1b0459f47a78a1206042e58a551d3a292c52d871f0ac6294c87286fb23d249d487140a3840607f42e593050d42206c5ca87a70a12172c2b18b970a862e7c37d80a32b1614348f683eb28a11e9e5cb83c9173a12645cf47398bd6179c39c46f38b3616745934587971a2e1c5c7849917090d561e088d284d7161c135835504020b14544457783fa07dc59042a783fa0a9c5a98bc7171224ac5dd435584d6161c0fe81f704022a241aa85771d622f9a2bbc3c1178a2c849c68bbb176212645e3435583fa07dc1008a890aee0d545f345778b6e172c5a98bc516424e345d88bc70de624da259c49917750a9e0fe8bc884e31b249f6874e84d7161c42082a704e20b14135447b83ee2fb2135c3c108fe1e9c1b8943d03ee08042b88829122e11fc3d383710782053c44880a70aee0f0423f87a706e250f40fb82010ae220a43ac83dd0b3222c4135847b152e12cc2b8890c91630804547482987ba243c552814f1122093c05388f6902715cc093427183ee204c23f87a706e2241415f8bed17d62f5c2db8271126d204e10081f70ae216dc4098a7314c229d44148936902711fc3d383710ae20f741e0922f029e22442be80a725ea204c5858aa10eae09ae127826a902715c440987d71225204e269857108fe068c5518b010a9a204c7bd88b111e909ae135938091ef2c3c483875704d70ef4342826a854f161c42088f704020a9c48e88fd03ee2f8a47ed43d06e20f040a7890515ea2bec57c88fd077a1414567857785ae05dc2bb491d840207dc1629271287a15c453b891794c229d41de8a6f122e1414533491787820f8c0bb813329da128ca038d70854f08040fb8371122e0a9c4828be2854f2bdc57c8a6d11fa0a9c3eb4917840207dc2db9271122e0afc5eb927103ee16dc093827117da1f445f549178ae229cc5308a7514de242e2a581268d731e3c35c4905a546053c44880bd018e10d40b88089038523de2c388f729cd0cc623a85c50662129421b81052231106e045841a9207029c3eb48f7aa4a239a3ebc24f0fae4de2135c8c5119a207440282d326c209aa2c3c20301f303e4662440383fa2e62137c1fd176103e610185b7120623dc2e581f7040203e45388c370a9a30fc13782c311c909bea6985870add03e647383c9029e077c6658cc104de0f24473814f03be03e42018539024e13342b78c7881f3029c54c8add127a1a142a688cf01f2204a137c0cd0ae106a62d781a9019e09ba2abc5571c2d240e2e5931d11ff085447f47a389f21e8a47fd30524e2372a318c6a30c61181634083bd0c0923de47b82030b96240c71781f7187a1e5c47f4903920607f40fb8b99187249c41e48e251c36126471849038b961e5c98e88ff87922584473825ba546224406384350672022409386670872096a47cc0ef09850bfe2e282fe91ef19dc2b882cc90af23649348514908310441018d5d04022a9c1628411040635741008aa703ee30249c68d5f1aca35841e284991acd152e2a587d09033) (q (ReplayFast.packedGroup 6 0x83c2668d38888b04fc03f8493271a0f14642849918f9104609f8493271a0f1403f825b1a3a345c24c8d1e827f07dc5eb807f840201fc09f8a86874716dc2a1885a869f2bec7618aac827f0804093807f0a9a124c23d825b09120e8c753942f076a16dc2cb813f09be151426684450eae2aac00e850507c223145448863242205dc1b783e31dbe0aec3878aad26fa0d3a09fc5b70d7e0f140e680370b2e11fc2d793ef24ce03140f18131028e035426f84f7027e2a245478aab0a0e0154465845509ce4ba43a7870f082113de5878055010611d427393211511137e1078a8e882310e435243a38b6e165c5638ea7077a547c46288cf242220542b98abf285e4fbc93380c508ea2b241d185051dbe26d45448ab90e1e1a740b885c50f9e1044252448980fe153454685b70fa22a3a23dc07f0f810e8ea948ac8853b45ec85984fb23cd087621081c280ff3edc27b8493285e0a742cd8493043a13dc26f938d00fe1bf455588cb119a233c97487ab102a16dc2e783a319c6133466b43a38d0211ec49b8cce80ff0ef42cd825b00fe1d9c46788150b6e173c1d18dd1099a372223dc65b09b21d3c3ff86c6853b124c27b942f04b6124c10e84f70aae11ec9c6829d0b6e33bc2ba8cbb114e339434e84891a0115d63808ce510260d6c44492e90eaa34042b0c65b19b1155ea1785b70aae4e342b044f789260b1427b456f877a4e0437b8dce8197307c61480cb0ded13de24985cb09be4e341e282b9053a1e3c09985b70aea160c2b78cb909ee340a2c1cce5197634144458cd88aeb096c0938561077a1f446f68ddb0a0a36b22b0cdeb0ac2374a2b7d379126e2314673948b1919152e5d981c289bf16dc0fb8beb17da1f445f044898d06134c26f421d89260b1410e85990aea16dc2448d010ade33b42a584e919e9122612d869b0b6e15d410e89370b0612246774583926e33da244c5b70b32134c2e788870cf6221449b8683076a11fc34b849309d20ae43808c951f5e13f424488068aeb08742cc847f04b616dc2b08deb0fd637842b788cb119e13946ed87570df61e0a2b0c9371951152e9c088c50eae48943a9421d89260b14249821d271a337c249938d04b6152c66e8493271a099c658836f19ca020c09895410232160a2a5c5b7271a37446e987d11b81087624982c5043904fe27485b30e020f84a9487192606235c46c88dd027e19ec934881509fa3614288939502d2218210ec1f717ca2f9c249825b0a9615842ba8beb0e020ed45f68bd90eae2aac041868107ba093c468882705d208722bac47917c5158607d82b90ac22fba11fc23f0385152e0fb85b70a96309a2b0c3e10e02165c2db84e92a521c6498188d711b2236c46e813f0cf649a4406881509fa3614288939503d205a443080db17b1152e60f8c250a96306a2abc1f7184d124e101825b0926344c69487a70b6e180469387ed1a6112561008ada8927080c2498829024e17a426685b70add124e10185b7105216643d2860104b6172c0938557099a173c44388110f9219ec3fe8e2b1b7a0ed420a87010d3613f42ba84950926098c9d38df90ac21e4c36d88a68ac346642b091129053080c3008cc084cf1c041ad82668ffb1a5c3cb876f0d3620e490047a584b618041018cc10b3216dc0939231099a173c443867b1b7a38c471587a38e0252c23cfc20115b91dc61008ae28edf1a143fe446988d21e4a3a9c79f27011ca60ff8afe86831c3c1f583408e4b1a0473c46b990aa0352300d20b03525342283c7030fa6195c28341a9a7de06a22cec3e107ba35f22afd1cb22de1244829455982de008a218d4eb1155056e0ad81cf086115162e589090c022be224bc39d15f510461b782a306a10fb638c871f1861020e29d8082853714ec107425b818e165c2cc825b05360fb410a840f83fa080452943ed818e096c2cb859d03fa2c7a14dc1fd175d096e0638595245e5372103c4212a324a2c07140f98e361d4a063c2e30b6e07dc0fe8203018e0a6c07c80a316962c645cf83ed11fe239c5ca8545126e562c5ce40f984060a6c2078201018e2244917857d01f2156410386ad092d081e10085b70406031c14d840f112248bc2be80f90ab223fc2e5879704b648c41038d291c5224dc70c42078406103c14d85cb11fe08042db80c7112248bc2be80f90ab21e5c12d86971032029c0a783c905c6157c1de82070f4a10443eb8cb90dee17be93585148abf349c24c8d2e8ab323fc1e48add15b6126457087a527b103e6207829b018e080c1008ae3103237e41018e2b245e156407c841901ce1ab40c240f98f4a03e22acc20311fe38841008ae31c5616dc2e587971c76096c26988d31c61103e14d94d088074baca8f429b83fa16dc10082e30536028c15c82e301460aec52d8a450ab21fdc1d1c7d1024d0a6e17185cb06e20a6c15c826b0a120e8c0a795410232157ca8043a391d2031ca1e847b03ee2f5c0fb8beb0b6e242a14dc201150e1f049388201018e50f41e085b711620a6ca778a8d126e2a1214dca9d09322a82103ce1b1c5e1a1449b84d30f4642f2063c207018e23fc10181fd05362d2c5cf8ba1172e239c1de8403054f1bec00e429b840e031c47f82030b6e0b8c14d8819054e0f841d1826b0e321dbc46b88c70ee20a4c66143a3818e081c14d82a7113220642e5879311fe080c34b825b068a) (ReplayFast.packedGroup 6 0x8401441658042027456f40a38042028c0b2942f0401080e0108cfe84031fbc7494165804238dc25f8e3e81470b8c051816504062c041008e8884070084171869700fe08047498d5b1b4a39e474a81db0d0603a497a91eb024e105483a420180421a5c5b194751ce2367c6a9869b293e03a4057905d25ea42320b2c2cd014700840518e2b1d122d8c74040a3814605940fb8b631a0907de0108cfc82cb00841e582e31c6e38ec71081a509ae385c8f580c790721a6c33140bf8042331a051cae300ff00845878b63160d008610181f70042548c010807f08d6539a03fc021260a10cc0634021817e028c10084d914de13640108a7700fe0f0c2b8812b0b960a4c5338fb50265028e05f840f040201fc05f80a302ca0b0403f920d09b215c409585b30042230c1078af7069e2bd414988d71286231c47087d3157d083e03f920d0042136446185cd0ae204ac2d9859b09a62bfc274829304b6150a0b2c07f017e0b0403f920d09b2028c2b8812b0b66166c010816515ee0d3c2068af482cb01fc26c80a30ae204ac2d9802102ca21041078aff160619fc56c420f814601fc26c85712a5604aa0b2c4d900fe15c409585b300420ee414d8aff1606530455740bf89b2028c05f816500fe0adc100807f241a13642b8812b0b3600845728add15b62aa41ef8293159608e4107425b8eae1f4c381892c84731d5c45e86fb08d9083e26c807f0ae204ac56e84e90a76483456d83cb0b66166c3ab829b0b9e2aec4428887029e22443cc88c7062a029c37c944d03fb121c3b040bf89b2028c05f8165840229a205fc20100fe483426c82390ae204ac2d9859b00422b945708add15b614ec269820f0b9e2aec442922f242215fc761842d112a2aa2051c2010146059405f846b03fa296c160807e82cb29d426c83a28147028c0b2854514bd059605f846b02ca07f452d416588d62c2c2da807f056a103c2b894e315f22c0455a812b09a614ec2fa40bf95c6136428340a3840200840518021161d028e71f846b18e5020e23a9320807f07340a7836d247a00fc49d4021863a059412d82b702ca028c01085cb063a02fc04186af14e10c760b280210b960c7426c881b018d0c760b280210406172c538825b241a0f1c18e87710f3e126424a41658406153426c8165004207f45b9454d82ca00841018201157508f60c8812d847a1aec096429b8b660a6a283c1fd173d0c761008ae0856b483403f416583fa008490e8021056a059428382e30772080c90684d90ae219dc2d9859b0eae48c441c8765118a232c46784e5102a173c3cf849509d20c72283c02109b2372a0b2c1650406008426c8770856b008403f82b5018e172c249c87d086710cc57542b580fe00849824165856a0086010816508f2031a0b2c1650312539a207c2b300fd059601082b3040201fc521402183fa0594283846b0ae204ac20780a3285e189c90684930402166c2d980211491141ea91840f82ca103ca1785070402153426c920d07862a1424c8a868a9b1364546454399722384562450784021364547440f89b21f020b2c07f285e141c235892300fe11ac313859b0b6e080452287f726f21f5c46780a7102a499c0b2840e8a0f01fca91446ba71a031a096c12d08d50fb61f6879c8967542ca0c444586de532a208ce4b26a10e8e0fe83a287b71c6438f8dfa84df05bc78b408383fa031c26c808304de4e3437983db0ae624821edc0a3124109be06384d90b96206c1018b7281071364063850901060f6c3c4938d04de0e8a1edc4d9018e020c9c686f307b6126c48a43db8106031c9c684d9074707dc5934083818e141c575813109b20ad40418203172d0ad61018b9e84df0b8c2e5869b1182158c37e91ec818f136447381fd018e2f1c13783a3178a150c2598576818f150c0fe84d90aae0e8c15a83c50822031c1ed8b76818f13640fe8445018d0f6e5bf854d16f90ad61d1855703ee13640fe84450b6e524c58e84d307b62c5c063c2b5018d155e0fb854309b207f405183a308222ddc5bf8b7d162e0f142a6c49916f1104620884d903fa2cda208c3a309b207f422285b70a9a10440fe84d9167d153626c81fd16810e8e1d1942f0a850e8e2a184d911ce07f42a683a304de15dc5e38bc509670f1425943a38a9a13640fe84450a860ae405185570aea2e041d18b7c8aeb13640fe85430572028c2ab81fd088a16dc5a0849b0eee00822b9c2b3018d155e2228b771772126c5db454d858a150a2a2c4d92a45150e26c921c8a0f136435043db80422c9a1ebc3db1afa0f5c6fd44d980fe0b0c03f82bf09b1141602b858c89b301fc30094d11d62080c64d85b709b238a471d8e1f0fa6233c40a85731c2913662db807f1d62326c26c84d3024e332c48d8cc289b316dc7108e1909b2383227bc66722f1136626c891a89bf14fc32f43458ed60d12266d52329a9132e1e0866081631684058412daac604b2249c4cb001d09be473826e891316e46c244538a72114a13ac03f04e901ce1d6807288f70f4c2ce42ff9d622062078c0f105fd111644b800e84d721046b140a385c6028a05fc2e304d5015e05f8056854b1724152412d873e04b2208c4d300410e8e26983a28693497438d8608827f0d24093407f80fe31fc2088493058a04fc208c07f040229e209fc13f0b6e01fc249938d082211146ab8d450a9a)))) (q (q (ReplayFast.packedGroup 6 0x14fc3ab922f0b2a49c46c78891014e16ec0ff8d79059a35bc20c86ff0a2a041c439944d118e07f2107c02115be0a2c57e416b8042083c1ee816b046e3a0c57e8e05117a03a41c1423782d6083c11b802101d2106465b423780422b4c584885724b905ae010820f009e0ba40b583c502661e3c16081e11bd23764a4f8d1b0b420ef400e416b809e0ba411b83c9029e0db418a923d04ca1be40278237041e09dc1d9816a84ef013c13b82e685d3059c14882cd91c20782148c0211bcd059e01081670145083e010820f19d5099612881ff00422bf2128c0211c4d08de01082371b71083e0278265059a0cbc107829104a20f9c3e6420f80420b341748251041e2c1a197c021158608046d542e98042059a166c265009e0b3417482e70f861112174c1cd046e0f240a782d7221a0db496c85f924522242173c0211a5a2b7c6dc824f0df64dc2166c021009e0b341f88445104a0b2a166c0a303c208da132c021009e0994545820102010b1e0108ca4852307fc145c02106ba2b4a132c02107d632941e5814f05ae0db418a94c3069a1964978934a84a3008456f82011be908de01081ff158507bea9a86810cfe34fa03fc0211c022164692407387721d5c16a838b101d013e02781ff00fe013c03983d306c61bf42dd83b903de137c00e95290b4a237c57a87af241a2abc4778a9e83df0d8cabf8b0282d707fc11b407380e607fc027407382d612fc027807f07a61bf41b181ef15fe2ba42a3865b0eaa4ba4557882f00e507be1b1957e82d701fc02781ff00420fc457e836304ce181c1a08ad2809f07bc0b587ef009d086638c879483df0b1c0b5804f00fe48340f78e190b4a126c25f8e2c83df01fc1d1816b809e086401082e300fe527c1dc82c104a207bc0b580211b2a2c14702416b8b420994010816b083235ba0b5d42f040605ac18e4265804203a4a17849b1b4107be01083c507720f8c1b781330f1207bc46287d319d507be01085bb0eae1f6c908880904ca0f7407481ef02be0e1440e824f117a3552132c0212a523682128d42f046f008457e8b090b4200720b5c3dd07721d5c0b582d50e42203c3b987dd0fc21f7c373880d102e0a2c1974219804201fc1dc86fd043238e400e85a11c4d0866010807f0432389c0108adf0dfa35e4696824f0d5638742d783dd01d216ec2d0853f083237d41f582510fba202c0f7829102be08dc1a785af03c60e3c22c834b0e1e0d5c20142518a7e1684274824f0dfa0ee43ab88030cf60b9ca57833d248613f433c82e908de104c42282648433008403f804f1c4e0f2c1a781e3079a077a027c04f04a201fc16684b516c604c4216840f00fe12d40988b6304320d0c1f083891a1a22f492d870a871313a41c4440f881e01fa216cda30a02365a207d20d068712d40988b6307720864233846b1b15086615a8d9a809f0d0c12882cd16c6076c1ee80e90b7601fc216804f08ce3a1c6a5824f00320864731869d0b82513a1c4c67100a9013e03f842d096a051c09881db014e2d8c1c480d5009e0ad403d8d4f049e1bf4a33440b849e51ba1c4c4b5026203a42dd83b9056a103c35194c1043234fc1c4840a885b2d8c1dc920d085a119c7438e6308d71bf42d2801c88cf0d3c25a442d8306013c0ed920d096a04c405383b9056a01ec207cb631cce3e6c32d8e50881b1a0433f8d26859b0d0c128807f059a0ee490683a31c5238647cd865b1c1d0e8e2d683cb03c60d3e09882b48687094403f8343155212d45b18aaf0262140455b434384a201fc1a181db096a2d8c05381310b760d3c90683b9056a2bfc5818513153d0d3e1dc82b515fe2c0ca608af48687094403f8add0b422b842d6881f056a233409888050ff2078c05383cb1532093c4284251804232440508021013a03a412842b589d214fc02a425180fe1e5c16583dd0b76483412888c511961f6c272880f03de057c15a831d804232da15ac0210a120dbc35b813119d60a6e29f80b084a3008440f87d30b4a398203fca8f03fe01fa0b3c1ff160d031e0ff80a080ff031c03f87ef03ed03160108c9081430084545407f992a031c03f80a124ce029c906816701d201fc1ef80c701424fbc2d790c1028e499c0628023009e029c90687592a52235c46c88db11ba205c40687e3067e1a240af807b1972355c1f1836f070a52ba0b3c5b90ed60b8c5808b0b154623241da88d71d4e14fc0b342178886049a0b3c40b0bc20d0a050c0c700fe07dc25a8131014236644358d928143059c03f80c703ee12d409883c501d2028409982171d0a526470340a182ce03a403f80c703ee12d40a381db014e16b41e281cd04a248d491080a105363a146a68e650d0615aa14dc2e30d36142438c853f0e02424c7729087174e1f12128c4b50262076c0538183009e085c03d8e84842f0f7c38093030b3e33920b3c07f018e07dc25a8131160221ac57c4111804233aa063c07f0b72031c9f7920d014634c46bd824f15c603a441840c785c62b8c0108e371c4238ac70b85ff09a2031a03dc0e90d461dcc07483e10b72303c35188db11ba086409387cb101a1eac3f1821704a2137408882950d9a07bc03d934702ce14a2051c0211c6d01fe051829b1a0a48341e2807f041e1f0c099429b8042028c71b8e3f05274ec490682cc8473119c252420f80422d8c6cf8e811c12080607484188053) (ReplayFast.packedGroup 6 0x741b1957f18c100762dd83d30dfa0d8c38c801d27aa165462440cb8196094c0fa8757075e3094240878727fa4ec42dd8c090b2a307434d8c1f09e602a437d848523b5032e12981f5075e30a438c80ca847b08f4125826503ea0f4c1b1957f18b508f60fa823d17d9096e0108be8847b07d4125823d024e1bf41b185470cb61d5445c88c70fa62f9211ec23d03ea31941618bfe847b08f40fa8c710586301211ec24b047a07d4010825b18d60b0c600425b8d361bf41308c0718062ff43c393b10b761684274853f23b6096c5fd426186c60f4c161957f18b9092e125825383ea309a125c25300421a7c0fa8bf30766307c37d85a10dee07f4465846f09ca13a429f84fd0826007c60e84151835007e2d5801e847b08f4125832d04c209960fa8c6684c30cb40fa876b0d7e1e4413088c5242200846318955182a26d49a180f311d909863e98c5a847b08f4125c2530ed61c640fa8c270766032a11ec23d0586092a128c1f517cd092e12885b909be092a129c1f5184109460fa8c64849707d462e423d8b7a092c0fa823c849707d45fe423d89be2ffa11bc1ef024d083e10788e31e12452c3a291f6841f1be441b8f0923c61d2c8a641ef8c16114c0f7894b08ae45e20f7c463061d060e010869b0e2d015601f812b03de15740c18175025a16b490685bf0bb21e34361840509ce10e419c84b502620154105c20b19de1bf4650420b8df61c0465440558cce1a6c093820b0cb634046768055194d082e8d891870882478202ac55100a908060ba81bd00d6078c2bd82e083df008409686c3241a0b0434d949f00420ce47c18667239a461c093843f08ae46c40a2902a83c340ac8d893e92399059e32d8cc8825b1c34080c5ad009f00fc573812a807f040469d803f009e0f2493883710566078415d83e511aa1e3c0a79541290214240e687f303864d4c096403f804200fc0808d3b02ce07bc93881e103fe094470e8d2d0bca1bec2f78f4a83df040469d8167007e0784107403f820234ec1e4804f04a600fc0b3820f056e00842034101809e04040f78201078a0f9425a8147029a16b428481cd0b8200dc23a819127a6164c14f820b060d080608081ef16c601f41008c77195232ac1c08c9e8403013c15981ef83de07fc03e8a7c83df01f464d41658ade3462042d2150efd01f603e804f020212d40988b63010a05941dc86fd056a32cc16a835b066a0cfa0b2c1652a52236440b833f1975059670582671d11021625a814702622d8c15d82b306de02143ab83b90dfa0ad4678952907c2235c40888c7259a07bc3d9935b05a60bec373826118fd02166828cef2a52236497488d70cf60f8438c87010a7e4c0c228874f0bee110c66c407d810a01f42dd816509be08f20b2c04f020212040ff8a90810b332c042849b0b42330a042c07d0202013c2408ccc80fb01f4042816506c60804133838704c908062dd81ff15ae137c568408582ca080403e81ff046e1ca40428b0c846f059410086fd00fa07fc1e98363046e3c7c5438085154901f60b28201107201f47148e3d0b42126a03ec07d1999080610081650b76092c39484df03fe2c32135c7010a7e47b40df915a849708040b2824b065a09960ff8b02849708041e985bb06c60eb40b287010a7e137c1fa882f25d21d5432d8cda846f059402783e9020216b40e683cb04a6078c098823d0e0208dc16983a90f22187211ec1ff150d08de1e98363075a1c0417c88111b01080671d8cc302ca1c0471f807d80fa049a0b2c101009e059416841fd8b761d5c2d084f282cb14240e683cb03061f9c33e8015047904060108ca502ca0084675826702010596027870d03ee00841e282bb0566092c1b7949f0d3607f42d790c1026200840b241fd8042350c34b9151221e0bbc0b2c2b519d5041e0108c8081b71c641f093d481631e5c0b2407b83fe02fa027c04f020e34ec031807b096a2d8c6b081311ad20f842fd8d6680f7013c0838d3b00c635740ff8aa680c7041c69d804f03fa12d45b1813100c6080425a813116c634ec058807b07be22f42fd88dd1b521f8c074880e816312d409881db014e2d8c1e28d3b02661e3405883df117a17ec46d8ddb101a03a432780db0b62373a058cddf1bda14fc37d85a10162102c2728d21119648343b0867f1ba908065648ac107ba17ea031c04f020e07f411b80631a7636bc1008ddc80f7377c1008db080c7076c0538b63078a34ec0998def1bba1e342dc871901d213a429f8edf1bd6236446d86a324d2203414a851100c601ea0fec107009e07f4132826b03fe16b469d8dbf07ba22f446b88c704ee344ca228db484ef0f2c0f1872b1b6909ae0838d3b009e2aec564808515810996083804f046e07fc69d8dbc846f041c69d804f158d07f60fe81ff046e07f40838d3b009e09941498db284cb34ec13288591a2509962d28d3b0b5a0f2c0f188391b6a04c49fe92431b76139433f88cb0ec108de0fe81071a76013c0ff8dbc83fb041c2e18d3b009e2b1c55d83b303fa2a5411b8abf27624fbc5628abd0d02196c35480a719a2200c454863d0d9108de0838d3b009e2b1c1d981fd152a16940549381014e232c3fc84e502623a9c9218ac083fb041c69d804f158e16b41e5920d03c62afc7538ac1026216943b2816b8a7e195c05841078042013c0b5826b156200846cf8d950df6)) (q (ReplayFast.packedGroup 6 0x43bc2ae801d078e0b8c1618127002e1e442e985d10cce00140c4825d01f602143fa804d08fe034408d802b04460c2c0b38e591d59088e25e8071056a4e7a015c00320a640540158222810b0b0c1d78127002e00dc2e9866721de001411482a527ce133c8b78085082a33ba15ac6590c9a247cabc42a581a24b7c00f811b0b1612ea0b3c3c71eb20a9418582730ef5005e0938005075e54fc16182bf0cce15748778167003a013400b4167875e0afc1618005056a199c2ae90ef009a1a6c18a816723f10ad633380168453136c1148457087e4022114cffb0896458a042c67f010900161d781170232032404582c3057e001433387910bba15740e081bd036e0ad419c835d0e4e0be41e3822885f31a6c18a82f886bb15f487f4315803a20e217cd1db23f220fc8cc42b58b5609049678585250d0a4e2be8f14851720cc5734005875e046404586a9057e0b0c08b82b5024e059c1d7828b256e06dc0de81c115ce199c08c808b0112097407d83391982049c17c889b10d20a4c9cf8839239a46c48c3905b099e001217ccd090abe123c245904a856b0afc1d782c305164adc0db81bd03822b9c064801d078e015c1144293813221a418b42298116022420d822907590a2e08b83af0516022c04485d30a36223c02b8775116605c4419428b8b8602242ee85db0aba069a13bc55d04d509c60f98bea84d730f400c8c6484cf179c2f9416983f6003a00cc169003207d40fd8b24803306240fa8018830714fc27487e882d3074c0fd8019803216ec0b48bd118e234ec8778ca71d0a1a6c72d8183035239d20c1c7010a7e13a423f859f082a1a5c2ff87a31eba463c8b9848310cd05a65f58019026a329c1b183d32afe33b209acd3b042a003a00cc3d307e209dc18a879706ba04d493888911d620a2c05382f9003202a41339281052504d61ae83b307e21e5c1c08ca706c61bf413881830d3613a429f82b50c0e16844fa813503fa09ac8f687130e3a232c57581b909ca0a2c87a84fd08e611c40b4841682b313b40ac43db8f1605b21a2c34507b638ca20ec7910bb90dfe92b837f116d0aa60b19529055212221a7c1f3069d103e0fc82f2852b0314159810705760adc0fb840f0d020444a2288cd0f561ea414a42d183e60b42207c40f018910661dd939b04d10ba60f982e885ab07cc16a440f85720282205d23f2789090e23a85c110fe090c26344038b5618cc7ac43f3aa1622cc43f4377a4421ecc038830a85e3152417843598bf248a445a434d8bce518219bc5ab26ed0a8e1518d110d0a3642151c6810cfe342a141c39d0156316211dc87904761a0c392423b922239da117cbfb0d02315a0bfcc030c5a3152024c8f1120100a615c82bb06ee03dc01482b905460acc14183e5055608ec19b81cf07260e840e8802302fe0124994822f0dd64e0a19bc589253e1e140e7817d07e607341a6835903e20cda1f9c393039a0e84a7d4359839a2f747868be6869b07345a18c8715222fbc7608cbc84770a0c15d82a3057200a40e783e5069a4a7c0be81cd06b208ea1a6c2b900520d3429182ab24d90d362c485810bae08ba141c2bb05560a8c15c80290b22073c1d083e505060ddc1a5834d00da05fc295941c86ef0ffc9dc809d01410a0e014837700520aec15c82a3039e05f414183598cce0254093865b1d5a3cf47958f0503264b02141cb3f194e32e41ac843a845f0734117402985060dc41f982bb07fe00a21f9c2830b1216041ff85da85070ae407b80e705460acc15d828308060fcc20581cd20ca4b7c2c08ae725961a5c0958353036e53641a88418880703dc2c083a101ce103c15982bb0506102c57392cb080604ac9cf87fb04a2179c2f8932925be1a54a6c84199962106466e440f83a2073c01180430506100c205c1cd080f0284202c1f304b5100e2c092cb0ff6070a146c28d0ec10f3601e803b2a810f2e906822e863f0b5c01f814f07925204448922f02560c7ca61857b0af205dc069853700d6070a1d7c2bf006a3ac498e412f836a04ba1d6c4ef279d0e8e1d992068043008434c4035804200d2007c021001d0046010801080a70084029409d804202721c5c021293d0e260109474870f00845c5438580424b1a1c1c02116a90e060108a2886bb0084747434f804231b21a1c0211c110d060108e60867f0084734433d8042387219ac02116f50cbe0108db8865b00845e7431580422f2a187c02117990bee0108d2c85f300846a842f380422cf2177c02119e50ba60108c0085cf008461d42e1804231ba16ac02118a50b460108c22859b008467042b7804233ea14ac02119a90a4e0108d9c851700847374277804231aa138c0211cfd099e0108e9084cb0084739426180423a4a042c0852b29094e0fd8c3c84a3132402586a880c31d743af80608497092c5eb80af17c5092e05580ad18f908f6035939e819712e408e401d84a217b40fa823d003a032c12583d329722fb2125c1f50b86307c29f8c1b184e196c34086fb288a0d7446588cd18324ba43d583eb04e1032e06581f5065a2fba065c1f517b5007611e801d03ea032c1258c7123fe4ff429c8595083a317c62587a310ce1f1c19f862f185d092e0658beb06c612043c391ff27fa14e42ca881f05e62344387871f0f5e3b444778c0a803b08f400e80cb03ea0cb4639401d83ea08f406583af07a6) (q (ReplayFast.packedGroup 6 0x1f40da81c103760ce4951841b03a24b2c2ee80ef00ae0a2c20e857f0b2a061433482bd28ba1a74985840b04620fbc16d941707520eac14e81f527ce2f5c067868517d90a766658cc118f2330c342889d0539069e044807d036a07040b6d2cb15de4f3c20d80ef034d04be03e81c12631037e9e78f1706e5031e0f98bde817b01f409681bb0b5a078c1c787f9038202f4577812e80fb01f41b780c70e19032608f90f6818f01f41b7836d038206ec16380bf03ee031c177801d07a204440648aeb09d2041c166870706ed031e234816d0222227417c407d836a01f405f8373018e022406f922f112210d42bd93ce81bf4c7403ec403014210141b882c701860c740da81c1037607341e29541079a01f486081f7025615fc2ca85af1066521ca7f80df2992080c04f868688070dc401a412788b6049a1fdc4d1024d0f662ad812687ab137409343d18a8e049a1e3c44f024d0eb62238126873b117c0934283873a0a0a1c5c3ad07150a2e2ae828a83070f540c1407387b201ca057c5c5015d0a9617f82a4803b0fc400e411382260f4202dc05b078d0fde0d9871080fb0b8c03e4063850e018a1ebc0fb02590f3e1e783d6872f0f7c31143778b3e1d4a1a7c78707ed00f62d687f9007a217a1a0c61b11410bee17d83d324920adcaca83890d7a0d02167c3bf0eae180c41042c98592001416743438aa6049a174c697082a47c216aca6f03ea2b72125ca7703ea2b920a7c1f3187904a60f98c34819f2fbc06c8bec80db01b454140cd819a1afc0078475263248340ed80cf096a010c2d683c516c6073401b8417025215943d98cbf06ee03dca54932727ba4dda066c14f019a003c90687ef16ae2f4492e88d7118e51145de414f96c62d0a066c24b029e003c0ed80cf096a010c2d681cd263211d401b8403149615940668cbf0d962d7a125c00f16c6100c5c8414f8fde003c2018b8c819b1fc4093407f80a634ec15d807f03e62f6203fc0530f1a34ec07d80cd01d201fa066c78d07820dc420083970876049c15d80b51752157413395172826033203fc0fb01c2092c81d405381f60b54448814f1efe01ec1748295050e4bd402986db0309014e07d82d5054a01ec1748371069e0a5403f8891050e4bd40a78f7f0af2520c34b838900a603a442983fb20cd01fe03f834287f741a401f812b054a053c7bf857d06460004391930b1ef50d3e16a83c91122053c03d837129750ba61b883c929790b561fd82e905aa0a5442c834e85070a0c6a4445d8c86115e065939e88ab4bf40fd845383e229a2228ccc317be04f464d41a1839606840074093801a0054049444d8ca21914114444b891e4e7210cc6670451007e093801f274212aa082c21915110186345810500c252ca224c49f0209096612c8b30887f2134427443b8f7e5482144c289024d0ed60b390410916410a100c5550401036e2dd80da84bf0b9412f8107018610ea172c1f9080a0bcc130d271018607dc166810710b20a5212fc2c705ca0ed412f82b70f12080c0fb826107c20a54088824f25de1f4a12fc2c703ee097c14a4403806e4c642b281598b7e0f8c1e28823096a16bc0e68475082e215465f81590f660dac9c243f3880644641f98f66880f10fc8fc8407241110fe21f873b0e8e47ba21fd1fb0e7a4792203c74123d901463f28050803f007c20390a508c6429a203c45d08ae42b21d9c0ad189e02ac69f43af83f62a021bfc7f52a4108061af86fb06fe1d42061c0c3075e101a061c3af0d860ecc1e18055007e053c448922f11c20dc409580c30afa4a8c0b880230f02070c100806529860b6c98588ac87670ecc1d780a087670b0404e433d8782246218fc43f194d0046008833c85f70ecc1de82fa856b07e405042ada2860a52152c36d063d04be044812e85130a2415682a5056a401a222ccf119d232845f2925919dd110e3808c5e8883064c7ee411f8bd6047a21fc6fd0e023a1221dc2c706ca0bca216c78b1a09105e2d584752ad5105620a84172a5e339220bc6810cfe31f220acce319061a14680440b8da61a5a141c25d0506125a1e3c63709510eb60ce819321310e2e7ef818b1fc90e06983934285f31e4c1c5934e815f1a2c4378104815b02b40578bd684c31d643ab82608587452489d848f20890afe876902f031a42e215ac2ad08924082156c289054a117c2239008854b118c23086c085131134a6d8465089e467a12cc367106908a609380cd8452136c38a82ac805710e42b240058056001200fcfd31fae11547ed4005806a001415f887d28460f1c06681df0296141400f425384b2088e38f86ec83cf045c28d81e7030907be0f8825282cf44bc89e848d208d02160fd808481a307ec660401f803e046a042c1f1186900ae8778005057e1d8a00fc3c700ae0a240ef822700d6146a00bc1270cce07ba002c2c3057e00146648005075e43bc16181f517d500161d78017057e43bc093800519962f7c98c8cc10cb6007a002c0172596049c8778005058607d45f683d30b2a4c64015866703de14f40268c1c80570ecc267867f17f2481c46683570f56072c36784c90ca607ba00fc4cf0cfe102a00bc2bf002e332c09383af0aba43bc29c8cc317be33142d186e90df60efc27488cb09ca07f427e846f0826105400f8cc0802f0afc16183af21de005c0fa8276802f049c32d83af057e) (ReplayFast.packedGroup 6 0x39c083c185268503a616282b919260ae464a80e9020e00443c582b9192d041e15c800518ea041c15c82c5000a4e34151895f1919041e16282b9000a041c15181111822257c5eb411185720b1400282a3191a25649e24107800a041c5eb80110b560ae400281f1168a2b9c68692fb1a1d041e15c81070b521684609410787c21a0400885ab000a081c15c8767118a484445e8c8f17b22b9c59640e9802254fc08382b9192e0ae4162800501d20a8c34b81110266000438c8c8e82670ae41628107022203a4002869705461c3c399811f1dbe0d5446b8737118e480437d86fd02c9044607482c50572001400885bf0482199c34b82a30c52324a083c2b9058a001407480110cde0a8c34b8111001e041c33386291a2104460088b63057207c45ec410796c630cc33386291b2e338c653826d182d03a615c8c9480e752a488c406f96722cec5a18b4125f62c42017c2c5005e02843c6953f05820b1401780a10fde03843c68a7914be2a14059806f03ba2a3a037c02f058a2a1405087ef14be169c1608a7901660aec53d824f0cf21b540378419001e04e4543406f858a00bc050878d05824d0c2ee8381030a423c2ae941280c740542478fcc80a31684153402f804206ac028402183ee103c1608107052a0f74127802f02220ee43ab805105760b1437e8021080a07342d783c500c6499c095813306b21b6c198402185c60c74010835b05ed00be20781f702220ee41718757052a0b04083824f07ba03a403783ff06de0c740108073295e00bc17788d70d3a49745d5820280df07dc20782c1020e044414a80e907ba093c1dc82e30eae014416286fd080a16bc1e280632182051c095869b02621ecc0ba8161271641ac169802100de55ea0b0c25f06b604cc18e4111881e01442029271058d0146160811100a202b4202878d058a03841fd9056822304443f782948223014416087ef03f2003c029810702220b1c3cd81f680ff16b403f4051859a014415d829503e61fbc608407f807e384c095405185820b143f780e10f1a50bc5d48161040a003c2ae807f02561a6c0ef83df00a20804732924b1b9d014605580512496351a100c3091ba61bec83141df8506399c1848dd482c31fbc5f141538f220902054c2bd01520ae466540a983ea31c201ac3bb064d004601a80a902a60bfc2f6801082a700441e681688023001408381f7000a0f342058389056e00d405481110b420ef43b388cb119a1394402815305fe058436f93870442004419e86050262077c3da820105360cfa100c69304b5077e132869305c1054e0a98161852a02fa0a9c4cd006a0f2400283cd08160e2408885a1077a1d9c4668805056e1b7c1108287001e232c27280a905ae0b241b5833d062604c437c854104aa0bba062c6492a1902a61f780c502a60f340888035017e07dc0b08387059a02a40538891263905860fb85a107ba5602062c161057a03120b0c153017e054c00283cd03ee0e1417d4153879a04440028295058a0adc0a9810703ee05842d0860504c905860fb859f0c0a080a0a9c005020e0a541ee8111000a0f3415c82c5056e0e2434b81f70b421d5c1f3803507820ef41278767118a233440e880510a2029c18e82cd0d26172412d824503be22440a9814b001e0d7c0b086fb04021554194911f222a212c89043cd83ee0f3415b82c50806124a205c2c5017d05ae0b586f688070f3415b82c5080600d2176c2fd05da44241144403a4e24c721e6c005079a1a0408343cd879a0fbe0028106879b0fbc1ee83ef0222168400283cd040e1d9c12788c50eae00d440e82d3080613341e085a10ece23344029387014e1b7c110837106220c4c0a886bf0ce64d942574403850e1afc16443ef852a4c741e6c21500690eae0fa8bd684ab0b2401a836b06aa1e3c2e3872d04a9081e1df83bd17ad072e0e181cb0452081c29a87fb0976046a1c7c6fb19950df661e847f0c26475461b870706fa10a427891ca86fb45bc30b917086ef1a1461f42e7986e1c1c61f88fb0b4214e428484e90aca13f443384e52422232c1be8c4106ee30dc2d088fb09d213f4433921109ca232c1be8c4105ce1e1c1c7867f18790df645e837d0ec90dde17383770a72157461b8c390e0e167c2748c3f071e19e433f8c3d26861ab498384ff03090e3e61b88fb284213f21bbc5dd05cd01f61e1813280af070403e80570c220b541b881bb096a0dbc6538cb917d63404a448d028607070403e805707fe177217cd1d515190b5602b807d03822ea210fc5bd07c207d41818cca836b07cc16a416d843e082409440bd986e07fc5374057817a015c097c12f14be07fc5ef412f83e622ea06fc0df03e607d4a6340df81be07fc47d8cca81bf0b5437d8a74811720e40ff8ea680af04bc05e807d036a07040dd808902da015c57780df0836022c18a81430d360b7e16f82f922e6026c8e242f9875a42ec8be42dfa356459c42491a285b706b410b9172834f170447c408b91660b6a02bc16d00fa06d402b83730e5a0a2a02bc12f00fa06ec045833902da06d40e08ae70bba2bbc06f869b06e61e4420d82df057a03bc02b818510761b5c0ca840b0c5505b603e81b5038205b40d392a308361774145877505b703bc447429da3aa09ac0fa82da82db01f40da81c1053a05b216dd1d5199105b6044816c853b0db4045812f017a))))) (q (q (q (ReplayFast.packedGroup 6 0x79e0198ecb22f5072e7f98033225d050698a8010824700440f392ca8087003c0a080430396045c008812305361772091c1cb022e004409185c10a36131436d85da8247004408c81bd0ff206dc15e9109011200d40028353273e22cc1a785e70cb2048c18b801d062a0d14656915921e60c8489241cb8232045c0e581b7037a00443fc80050d2e199c01a829d043a05fc684421d800a1a5c68481f50339072e01a801103ce4ada0a6c01d006a001434b83150d3606748f840438086003c0a0814d0cce0874114414d806a010c164800f059a05341b4803500860b240088141000a072c2e080f32766056a0e5c00f02820b3402180350592004410e80050ba203cc0ad8135082a082c34b869b02c3463c818803323a5056e08d81612a39053600880350386426c9d485c101e619249588791020d010e007801102820b3410e80050d7e0af416982ed045206143c386db0dc2174c01b8733008605340e1909b0caa1fec2f386590a6a072c1188d7f0976056a0a6c00f0282004416686bf05a6087411481850f0e174c01b80430e661b8436d85d1057a0bb4002814d0236131c23e80e3026a1a6c0adc20b04a64814000912500b6424a0a6c07101de12e402f8023028e056a021c733006a0034004842128064e7c0e18659008605340a8811b003a0c5425d83451f7d087619c84c904390616008800527664d0c0b086e5030a423ca0942d38022050437186d905a6163c08342d380221b64371838083bb07748b393e91ffd077601981dc859b0504008800f03920684092818700ea0b342ee82cf8dc60a22166c00f039205040d08125030e01d43338288858b0b140ce42c7806a0b1a0a0c00f006a0504163c2c90022157420e886d15cd0b160fa817e828300442ae85dd0db61b8c0a0822f8342132411b41418022157414985bf0281059e0b3844b076905fe0bf8bd70d0608ba0cec035000a332c20682c51a5d062e163819d03163f8a163c441212d0b16340876f19c50b068e191a121364362031c06320510aee8f293db23910a6614c9181239200cc8134299853245dc765900285332124093901e851f0a3c2d58299001e07ec05f42a3871a4a7a05fc2a3051e16ac14c800f017e0ad41f183c106d64dbc04a84010ba60ab411b42b5a5fa114a156c02f0ccd0a9e0f881fb186d0a960f88c40854700d414c80bf0ec50a66147855d06da4a8c0bb87b50532072420d85dd01de0a6c01a879085371b6c4474299851e15740bb857b0af20db429781c908ee01ac948421f83e607d40da821f15c90a3e05f825b002207cc0504271aafa4ea42b440bf8b5a00442d785ad054a003c050820d05ca02fa136c36d05ae192c1c6807684d344ec89482172261099615a82f284bf03ec01782ac84ab407c01291a6849f01c422e406f80de0bca122c0ab048901be00785ab27920334037415d801e0adc0ae81570cde2e74007932d03ea2a342198b2482bb093c546932d049e0adc066815c849f00d43b5800f056e2e742d5879100324da45e2415782ae2e844ad8bd5178216840ab8ba107a60cb429e8b8103ea04d45944157806a055a122c24f0fb1055e19680cd02ad031e0fc81ff16660f5c0634241871e330a11dc6690cc908868288fcb03ca414a104c20920e241ec10b908484130824836937b20f9082604d81ed20e5040607d8100840741fc845821720ed080632c820e807f00fc095414fa3aa09c20a4c149029d07de80090bb201d077e8ba91a5004a40720eed00d2176406a0b6d27100a504a607d80a782da029c0944175811a033a0b2c34504120fb20a4c20917d5016e336805b0c6e0a3c35340e98326003a067c63906a1029e1f880a7025a05a2053c1ff14d900d61628005019e052401a8011082a029c24e8b630d3a081c0748c7d0b4a184c27040e9800a052400880a716c6127434e82c5019e105401a80e917c6208446687ab23aa1b22074c61310c9029e00282c5019e10540a4803501d200440b28175077a4e1c05381db03ba339c3498bee83bb0ef430283610b522f8a0bac801100a48444669381181e339a0b2c005058a033c20a803501d2321c8ea8630819f052401a80e900220014337938d019e2f5c6438c0f11ae231c3d840cf800a05249c68207002219bc2d5803501d20b1415c824f019e2fbc1ee87b90fb20b3c11080a705a601cca9f9319223229949478f6706160ff41ff8539069a045c979909b0622070c8ea8cab0f422d0a067c6810d46059406785a117c905962d48604829300d407482c5000a05940ee8175029232146728415053105d60b280110f16341400885ab02ca05d43c580e9058a0ae40028c850b7a0dd407384751ece090c8838073264e4f2a0eec1dd271a2fb20eec165006a03a4162800503ba339420a85bd0c262b620eec42d002105d6008878b006a03a43518d04829303a4008878b000a356c01a82c5047639e40a4869282cb00d42b080112a7e0b143338035000a339434b84150c26472a01ac035058a340201ac2c503ba059467180e9049e1a149c088cd100a00d400883bd04d2029c0ba41dd858a001464141ab917a140446b8131118e12d410386f682eb076c5f54165802216ac0ba8ae7271a19bc1628164827304e40b54175858a2cfc0f8938d058a2faa0b2ccf51a062fac68092fb19d9058632484bd273e04cea8c811a8223) (ReplayFast.packedGroup 6 0xc2c0be8e9b019501ce2d6894c80bf00041b3805f06ae01440c48035059209644798cc507d20b5c039872d27f2229a039c001006a23cc0c4825905ae017c16483e906ce001463c835700223334665879100e623143ed9211136a04441084073877a1bdc661405f80a200040c4803504b223cc02f8cc500e61b6c0d88763017e2532039c01100a200d466285bf0002062435a876280bf0d9c0004051802214240008189064a006600080350e7d00560fd8001814a004400085ab00be01dc9d88051002a2b9c29c8035000a00647148d2f199613a41de81fd288a1bec2d0816b08de2314465813110e21394575851509fa09ac6fb8413027a12b40398ca6814b0044000805f00ee4ec402880150b562b9c01a8e2f1cfa3a2c1e985a103ea14f413b8135194d01de054807700a2004402f80010b562b9c01a80a503ea09aa054c05f000206a4028801100be00042d58ae7006a02941358e3d1c5e38a497d80a9059101ce08c836d047d014635f8001006a014401a800100221afc00a80730ba2054a039c0112a7e000202fc03500be2cca00ec5ab00e63d6400e86a8814b006c000405f80be258c03bc4330001017e000805f0036057202fc00500be0eac1e98005002204d45a383632afe2d4202fc1f50022017c09a8b1080bf0f4ca5c8b2e80a311e4164401d869a00249cf830a803711d400885c12a7e1b8436d8f59022a131a00ac01126320006007800100be005403b8141000a014408c8237008e038c00d801d02ee46da00ec1410039014603b8141014a045c11b80cf003b007401a800500a1033e0bb84c10671029600885dd006a029414d82c8814b0af4079811b058e048a03bc0111d7a1772028cbdf1936331463c8cc10242330a00ac011001e157402f8001002a029403b884700a101de007800100be005405280110aba092400e817300ee033c114818502c1033e008855d006a10449d0831500b50296008824900223af42ae801d006a332c06782bd0f0e11ec5ef8c9b199a492c6624015801e000402f80770022157429c8035002a029475e8229099217fc0e1801d06ae0c540678787199a036c66240cf8022157401a829d02990296007800100be00540284089811242ec9f4900281134044019916a80b707748d1901b004a45ca028c01106ba157401a800527663afc00e80f3076e332c164862f088a33340288cc4802b004404485ad002a3af49a140158022022434d85ad039a1574423863900ee00d405281bf0ff2078c08a838d07220e5422c864d273e17049d98015174e164c25b82b105921afc370820b00b5029600880890d3600142ae88470c7201dc0e18351028e1934a9b820b174e4e7c2e093b3034a01c401b80eb096e029435f86e100b7016c81591cd0066461a02dc0cf01de465488b805b20ed03be41f802d2035033e021918e814b082c34d82e9082a1a5c0e2408980221574423863900ee00d4002801d05a64e7c3268351037e114400f40778022157401a811702320c0c04481b7037a050c3fc80a501de01dc1f5813301ea0d4c0674133a54e03241a840f5862a1a6c07a820303d243aa07ac69b062a0b6c10181e921a903be08c839f05ba4b5420d40a58232029416e80f508350296008855d022e06dc181815b111a4ca202fc0010022003c01a8005026a0b5c1b680ef0112017c2ae81b7037a050c13682bd02b61a5c333829d043a472c8c190bb235d017e0448119022e00440028aef0526029420d805f04dd02961b682d7014a12c41cc839128fe06bca1840ef801e0004008813502660db400881c902e6068402f8293034e0db40e481a102a205dc0774133801e00041b682d7002204d4002855d26de0b5415e8133032e08a4169939f0c9a091a0cbc36d05ae065c32082478546099a0cbc36d05ae545c332838d28e606cc1a54133800a18e42268229048e065c09942d5a6de0b5c01a8667059208a40adc3e90c7234f499440ef8c72004400282d3273e17040ad864d01de15641a842d380e204ca166c1f518b50b0684181e9058109260d9850b0ff1081e8e580332051071634d8043231e46348b886c5063d010e41f802d202d005e01991ce8003005c0078043000200140e2820704920b3434283aa859b081c162c1f517d9092600780010086005c0e28207049207d462b4249800a003c0008043002e07141038c7d07620d5c1e983f5105a231ca2281f5189d081e01a800504910716008855d0a7200d40e2820718720b9c61a4207800a00d40e28ccb040e00d466585a9058a0b4c1668cc285a737c470c85150df6490443942cd89d21c1c37d8768858b00d466241c586ae07d45f683d3038a145c62741c587a616841d141118d3a044200bc043002200d409a83728003004498a80170086003c00081c48463110c61341c5802200d420e8ae710da0b22000c2c5002217741ab8035057a0b548ff86e30dc20f3c11b84c923d6451c0e2811b0cd2057c07380010462333438d8cac858b00442ee8357006a087415e82d523fe1b8c1e78237099247ac0e2811b02be039c01a8005046209266658cc10d0a31e2118c00507620fd441587db03ea1a245f741cb8b7e4f941249574802f010c007803500220c0c2ee81cb067208dc37180168397002c0048421038a017c1b9419d839644f20b0c69b000a1a5c01a819d1072058210ec0050589)) (q (ReplayFast.packedGroup 6 0x16b401041018b56008207dc849224d03d676591de81e74c64010401781e6005c80e883f2059005e016801681e7462480093db22e903ae0d6863b2039033e01085c10e120aac18540c7856a042200ec02108ea16ac2e0801d07e6542ca54834d0e69030e7ac80208163031c52140a3a2460082050d0c92312143c8b1409d819e03cc5424087884a008203dc89b010d018623a85c500c100860108001014100d69d080092201008601a802100f500d603d80eb03f2003c23a807b00de171404e8233006a0b8c2ef922324ce16bc37a86b8806b07fc07d80b1052a030c0fc8101070603d405182b7048a00d412d410183f2030c00780fb0795030e07a80c302da101207ac2d103fe0cbc0fc80f50669028e0f9825b052207fc0fc80a304c20c3a01ac0fb006903d608080f4809f103c07d85ad03f2013c06640f5800200bc14a82870596030c13240f38c26033c5464023839e008a078c3fb227d039e8ea81491519029e0538a84808b039c022828f15cd0116073855d263200040bb80f1039211dca9992910b5a04b402283c52a0d03c6000836f01df04b409740938126017a073c0010142039c075c0c304bd039e000870c81b3148c11440d39d960eb44248ff4816744d45d2912681273b2c4248ffe8123022404940818e0e45f2034c00f005e020403483bf15220f0c05082f500621c3c1ab9257150d02065468a850cba233c3d6867f00d20efc2d381d3014229e40708697016641840ec878b09a901a602e802f1519017654285a7077e19fc02e80d880330d9400c405d8d3a2a141df8bf9118a48443ed8edf00ba1c64544405d83e2003c76f870f0142157402e815f0d12039c447405d814207c4145800e80ab40442ae91a727b6022402a91b5272e0004023904f02164f6c8da861b1512017433293db236a190431f91bf069e1c64548405da78218fc1854055a0224f6c02a808880b32be453a80b31545015621491b48027004c04840459a760152018c78b28150016002805905ae0dac1e08efb0679001601782d7078200dc15680050d2e068c034800704e20a8417e400581420d541568037000a14240298045005e2a343c582d707c60dac1e082e304ba0acc8ea808101a61ef41d4825704ea09cc95580d10df200c4a128569074e149c09f4031849a2a34213942b01d643f48c29163209641cc3078031045618d402e40eb81d6416481f904d207218d430a805d80ba084a075c49114da2bec57c8aad060a075c35183971189034e17e82708103014c1aa804505ae0dac1e0923d04f208d40758006800b0b5c1b583c101a60d54002808106d60f0491e8053008a00bc54682d7013e01a413c823523aa0344075cef71eaa3b342489362800b0b5c1b583c101a60012034c69703460342002c09f055a001409f929127c601a4abe4005800a08a2069c0592a41027e31c8270810300bc265404585ae0dac1e080dd01c2526c022808125f200dc2814053814234ec0078a8700a61fbc54684b50296076c2d683c105522a242a791d5006e027c07580d30872025410c40eb814216b491086972906068c94286671a11027e0e683c107c60b5c281827b013e48d2029c0a116c62a4201ac0a1006a099402980c30e1900d60509271081d005600a803481c708141068c3481b716ac18d40d181a2036c8d790bb2395036e41f8217234103468c19165035a45c2067c3d507f6338a05fc1f302fd01460288a74817b2274039405f80be45ca049c25522ed0096012916d1fee0f1c8af40258126049c012919c8127401404d9012806b00d48b840778a3e159a039c1b50179017e80d8127238901460fa8cca806b46840129016803743640c9901680330f6437e8930802b005485d93e91ff900568b280332015004686d8193203d00160de8564800301440008035002a3312000c001002216fc306801880030014219801b00ee000401a81ee8037006c002c05f019e001400885bf0002062401a8093003216b42ed80bf0dc601cc1bd40bf800a006400885bf0b5a176c0e68001031200d43c880bf07920de4453910d053e0b2205fc0bf0009024e0008189006a024c3b140cf802217fc00c40cb9f92123c80540c19fb606b47ea40bf8002062401a837a800b0004002842902864dbc264914709e247ac31280c10586032c7f681990c7602fa065d3db1f8e123c7f940c18002337464f813b0e024282042c085019e00cc41f8ff0810b44a47f6802d2275001603b80110b7e000401a800522520304042870701260a9a042c001006a0212002c001006a032c002808581260212002c119022e001400881670d2e1b8436a81068197032c0688035000207ec66440d18002062401a80110ec616b42ed86e30dc2067424580cf9fd64f6c89640cb800200d406840c19fda44a40c98025218602fe2929130815301e411485250326435c01990c880e708a421c8072812700040c480110232024c01e4077802a475401a86bf198601dc054861308663302054c66700be00040c4803522760dec10a854f19820296383916e80ef01dc00081f10d7e00d40028bd7186a0ddc1be4077802216fc00080350b5611d40788077006e21540608a65251e09f408d80f303e2303203bc0350d7e03c423a80110b5616fc0008189000a175c01b91d510aa03045329119251e19e4128827d0c62046c152925f114e) (q (ReplayFast.packedGroup 6 0x10dc0a7909b099204a421490b5031a43a20a7c42901eb03d48e5414980363ff481481098c36451c30d93cb0185006e00d8ffd0212408c1ce90168213042429281490992062c094414982121464759800703b504267598007028a211a00dd3db0212059400d8847000e052200dc14f27b6149400d4165a7b607948e1414f83ca4f6c8e193db000e04a47c0814f02b714640ed414f800e04a40a4cf81028b030c0ed804727ba17ac2f385fd060d04a60078133108d04269ed917081ff432c0c98ffc81f703ec0d6883f214503ee85590bb214d03060608fd681d703ac80793db234903c60ef81f700664fa48b440e78c7606b47eb40d3a37603ac8fb40bfa36a4f6c808407980f202fc80883ad203d02fe76583c7234d01e68e4902727d246b201ec079117e4f6c15f400d8dc200f400681351136199c84d80011dda08a4310866b0d2102f60a080f0816700fc05f40a9817a465c8fb883f23b100f6370803c810f021c047c08f107e42ec8d8408fa2ce06b48c3405580aa42b201ec4f100021a5c01e808f098a224c04e80a9016641bc8ea8a8d01fe09fc82440b3842e433c0f490788153435c0f49080811f027401e800d0cce08a40328095252252dc0e08869062e082c043d1cd05b6468a038d1a5239e085c8ba403d91361a5c333803d00020274038812d09e2029c07380a500e501c6038827f010d01c6000803d01e1013e0388456807b0004217803d047a002c04a403d813a199c006803d026613c4007808f05f2013c0a7408f8152405201ec8770232199c0958639273e1cbc004889f002e088c1ff8350801b003408d80010cce13c411b803d012900360068667001a023c0838148811f1d8c00684f1007b08dc009807b00d6226c9cf400d800213c436e81230166004c217800d001604b4095835301a50036009806b011e5064006803d01e1038e0718a8481671b7405940d3817e029c10980730e0e45fa059c4f1046d015685482172149004e0098054804b0094069802501663fe485d900681e3115408440bf8e32026a05ec165020902e631f8196816700949f4803322c1026e12581ff03e6310204cc0bf0345024e09980f28117029c03987070d3602f4045917c8017002c0ee8001010704bc0178067829e0be2005c133038a024c03d81fd03ba0004005809922f245bc04e802f0179002e0998067038a024c03d81fd039207741818001008a002c94881cb292a071c041852b0132084404d809d091600bc053409ba276446c85694f9016502660998ebd022d020e08b81c9027614b404c809a80cf024c18181330276019ca5f806b2a1e01142bd811101e2020c05c820881e3194c10480f126f607a486340f183d24342059cbdd17ca0c8c27c91e28137458c8d490ab209a13e40ea8be4812704ec09980010126104c181809b226602cc0bf88a30e8e44da04dcba50002024c020809b001649e40b89324817307a4869409b8e9a04ec099800101262e948d4817f11461d248d5409380820512041c6670a66190409d81230b0d004e009839d0125004e00983ad1092458a009c09b22dd002e0058012804704ec04080230105026e04d919e812701540f6937b22bd017e04986430cca024c02f830300d651cc000929080bf04cc30c861b00be07740fa4093812604cc09d81c9022e14b404cc6410cce048c11d4093826605dc0e4950e810304040e8924c80bf017c0499025006645f203dc133022e056c080807b02b602641068133046e06ec0d781d7286a020409981c9027602640d7852f03ae19340ad8101005e06d4022866905021cc2040c13302b60774040810101e204a2040c1330002056c08081dd150a01cc06f80bd0101026605c861f04320854181815b02020264377929a8133026410a40b9842a0c0c09981c702b6040405c811700f6087416f80fb0e96015210cc133042a056c0808001022e01ec10c802f036a1a5c15992db016a051a10cc15b042a0c0c09981c7020202e40008218843b14ac10742198d36022c10793a905bd08560ad810109e204cc08b815b020208dc03dc6dd00f50836025842a83eb090416281f50ed903ee1068215075a03ea10ad129013644c2109c3d1113a0b3471242018c9a0802108d1df230621248e5420da26644e485d912a80ab01548b69161035a45e202ac055233a085c8e04055a17620fc8d4402180aa008206dc0db0041081619b8020806300c401041cb8396008203fc07f004106ae0d5802082b3056401040cd819a008201ec03d0041080e1f9802083fb441c01041ef8cde00820f1d31700410776535802083b7105c01041d9870200820ebc28b0041074e1ed8020839f0d7401041c995de00820e2c2930041070e1218020837f18bc01041b58c2200820d8c5ff004106a65b18020834f0cec01041a589ea00820cec6a9004106665d48020832f0c2c010418590fe00820bfd2e5004105f6240802082db0bd4010416baa7e00820b3c4b5004105867b3802082bf3914010415d9cae00820adcae70041054e619802082a30694010414d83b600820a5d3b10041052695b8020828f223c01041418ff2008209fc41f004104f69658020827716fc01041358ba20082099c55d004104c62e0802082471e1c01041218b86008208dc78d004104663c58020822f177401041158bb60082088c5d50041042e2e98020820f) (ReplayFast.packedGroup 6 0x1341b94021803602dc2148133008a451c33484070236050c278801523d6000401080a707f602b41104021950a29e43428050803704cc01082370036004a010c133033201ec10281dd0002017c045401b885e002a00bc11f037e47a2001c1330006005c0e78047004200bc00d404782621434356864d2711006e2178133000204ac01f80b3014e01cc04d85b90306087c1734017800606240108129085e04cc000812b006e04c400d803f0a72046c091810b0dc202cc00a8047002e1934397939f0de2037405380730136393c274859f0eb216e42c9851108de21d2023c123023604ac09885390ca6163c44980df098e029c039809b0e9e11bc274859f0eb216e410d40218266000401f816b023604ba001c133000204ac00d80030202052c0b580c3032e046c11486d3223202cc0238085023e4f72001c133000204ac00d803f000610a4010811b024602cc0788fe701be016a010c01b000610a4048400380360004114914709e202dc26491eb002a000c01081ad27b603fc0658a8480430054010806311023f32010c10f27d22a14247904c8007006c11487f50266000401f8003004240548e694f920a63bcc1318ea7045a2f5a010c01b0266008431d901b0e76015405f4021803604cc8d1873b0042015607a80848077073c263401b8266000401f803700ea042c02a801b047a01ac4578087251a00ec862401b80aa01d408580010036138c0c29119032e019435893228037000403a8055003601c40918133005e06dc061867701660282038c10b024600dc099808d023e09f40c2847526ee065c03280ed052d006e02a80750246070401781bd0266000401f8071011a047c13e92750186006a038c05500ea048c0998001038200bc33b80b3228201c49b38ba5015101c6099802f0cee048c059803f006e042c7c28087018601c2043c06b116622bc0a2928d02c21a3c089405580ea048c0998001038200bc33b808f00aa021c11e8e990cb202cc8a080a98e86473a043c143026619dc0598ebd00e10156047814300ea048c0998001038200bc0de803f011a047c93a80c50037015400d808700e61d2427d916e811f050c03a8123005e04cc000803f0152023408f9275011e03160998123019102a609980750002048c0e0802f0cee06dc01f80a90166050c75e80a1818a06b485d80a0818b45a441f91b28153050c11e81751d32196406f80a880eb07040998075011a08f474c85e280eb0314000802f00ea04cc0b581430cee00fc0598073014e1c1c8cd4075818a000403a408f81be023a03ac133007e047c93a827d005e037c03a40c5818a023428640c58d5a0762061c16b1126065a060d1bf23ba4fa481b40bda0064f6c8c54075a33246f485d91da8097000404a404983fe00e60fc8b32803f007c03a80bd027605ec0bc80390092041c01b81b101b60502024c01f0f7602f4292807502f605e401c80c1026600043fa812f067a012201cc4c907ee00e4025822701aa034a060c0c101ce42ac9f490ac817b1594040c081003e01d407580010f7600fc06287f5021a0cf434d80c28103007c05e81970101036e02384a127ba040c2f5828481a749fc06d4081800204ac2b281b9007e007c05e80810f7647ac2789147016e4dbc08f8085010602cc0f0802f01a60c7c04e8ef3108503ae0d9856481cf030407393db215102f679b8655108e1fec0b0853502021a32040c07502420fac0408525275203143c2408180ea04843ad8001003e03ac099851d03a602f441e8081067102f6023804b017903ae03a83eb0242000400f87bb0fea159401f81b9036605cc07586250e0a23ac441840881d70c5c061c08304160782042c0eb239e40b49f491b280eb01d400f80c30109034e000801f0f761fd40a680d307ee0c5a061c0c302664d22069c69b1d4e0be40f040c380ea007c2108085867249fc06140758002007c3dd87f5094e011c8f587b709424f742f585e70a6a426c01b808500ea4f0c0908739030206e40d983170416094c06940758fea0e840e68393030255e403a40858fea04cc29083a1039a0e4c0aa831900eb082c0418f9e803f000400f405581f6015200fceed04521494a0f82290caa14d429286392752217403a950d006e076c084802f013a007c3bc8187007e09c432c80830416473200fc2290a4a195429a86392752217401b81db021205b4042801700ea049400f819f001e05bc12941098452149433b8655275254342f885e7002e049c112810901661de2093c2290a4a0604086c03f025d0426292816f0ac903fe0d6810d1f9102fe08480bf01fe4fa48174109a3a2469c31d901e81ff06b405f401b84d2006c85d883f226903d6091811e803744b40d69126802b03d400d8109002903d600d80f52016405c0d6902881eb03d49ed93e9235d03d68e5863b2341010e1a081a0803703d400d8043040d03d600d80ff01ea049c80b88492046042c81a4127803603fc07a81270066470c08591d681ff3acc0198f8081eb04f49e68007049e03d47f181e91f9d03d6003813d049e006c01985390c8610bc160401b800e006c0a4814f01fe030c1028047028a4e5c07a4145840a11d4080811d0289053e7ce8f5b0c360fe207fc14f029245c40f3801b23064f3407f814922e2006c8c1858f20ea079c9e681e9219503fe09980ff001d053e42381490036)))) (q (q (ReplayFast.packedGroup 6 0xa40048aa9151a303c46c92e9159603cc29c8013087e475407c40098ed6001c01780370002000c098847501e6008ca70953b033a1294991940d097a002403640238262000c00084750202130c0e18cbf0a3200ac88c802701ae008a014c131000600043b58101151a11d4079803f005e00dc8ea8029098632fc33385251dd500a60988001008611d408088550026064401481db023a13ac0cb819b14ca108c06b84b30065010e0988475020221540e687b301ee32fa01fc003000203cc0098539151a293456591d506be0d22017c001020a00ba011c101004500f61df81388077001c06640398002001c0964035800e0562008c0a301fa0542004c4750262130c07b800909d6065c009803327ba05ac008811b02324c9a019c47503fa08a40578666805f00bc020816300a100be3998007030201041ec856521c900b633f8a8e803b000c3334011800201241d78a42800700bc001801b00020044540401b800207ec0ff8a428023000c01c400b8002002c04a80350026004432980bf0036407c41f9003003a003c264838a803b3ae4329801d017d006e0098653006e00b49ed91771f12006c009803c803b004c01b801b82b61592008c03f002240bc00d8011205e0d1c008902f0cce1b6401a8011205e00cc80f8667008640442149003002a122c0098077003a3ae4000802f007600dc027810701c5010e2178429011100ce008902f006a3ae480f80370066022430d8042806700d408080130095007600880350026003c080801d0096404200ec011205e00fc00d901f085e4e8c044401b8c8a190c3208fe920220304195850f01c9004601a8037007e00cc7c491d100224ffc8588429008a469c02391dd003619149a2911c803701149e0801b0276112400e8536808f186c87b40458202004c321804700ee013c9e94011806a0244333801300ee3e2402b8011001d00ce01a803f008a0154009809100ee199c0198f6301d2015e3218101040a11d43688061129d01569f48035006e186c21480551eea010e009819703b6199c021819480ab004c2148101009701dc08a40478cce04043689331223101160198013017a011401ec00f099200f2022c035002615947d380bf006e056a01ac079053200d4022804723a23b2c817404783ca0e7480f404580f20a6401a82bb204d00d601a813b02220404214403582ba00d2020c00700dd00fe86d816b007e3f949ed803321da10a4866403f8026012a012ca6700d22b5200dc003009610bc01f80c3085e010400d8024808310a401fc42f00360a22018c6fd103e0abc17840218e3214c4280818f24ad0076998867480371594009c001000e03ba005c001000e01fc0974007808e000401f8003000e048408c815300621a6c00983c3022a040404e86970132474a003c001001604ac023803f008a001c00180550036016433380670102128c1a8869b00260bf4875850f2361006e000803f008a002c001801b003a006c003800b023e000c3338055008e000401f80410132451c00a81b702ea034200dc0070016047c93a80030cce01141868055008e000401f807d00ce04d4040801b013a451c02b809f004255f200dc333003605841d2839a80b301541f18047000200fc022800b00060bac33380671f4a3e8c8e7809d00b653840314055807e0004041800b0e6600fc0008059008a000c02f94cd29c201547d28fa300c602748e740638262076c23a82390339017e001866700161ccc01f800100b23e947d191cf00b700040228007000602740c281c30289016608281f307d9011e1b8800300020ffc01f80670d36004c33391f8807f002c000803e808b002c02282b9007d0116022816b0002040402a80070016000c15983ff019e0204101834d0ce6011c11e854b273d015e00991cc808f04041f2800700160f041b888d50566511c09a847505b1011615c8003000e0274005812b034a0acc34b8099002a06dc0de80990d2e016486c90af0506011c0f581d503560ecc537400780060004079809d01e6045c1fe81b50016015c1818045028e04fc74c8007238d011600580570606016c15581e3115e3a64022405b80ae000405a40598d2e038404c9054800f000c02c86970c8e002c000803f00b60f9414f87330e5e1acc04c800680b7002c001830c80b3002c00182b30619015e02b800b01e60154423823680af0a2402ac0030ccd002e00186670015004e02b8ea68017015402c8055001610bc099801280b3024c0a1405783e6015a02ac05507fe04cc08b405784621bf43ea4055826603cc099822e80a30004095404780b2011c05680ab18ad011e02c80ad1a8d010e27585648083423c941872e8043501c114401b820211d405d8196802f16942cf8b008007005c00186bf022e006c02b82ce8037000c00b801b0d7e010402b80208083045c2c78893028d008600d8003046e03cc42340178006005c00d8021008208dc100823c80833a6437182988043008400bc04700a2000c00d80172206010a00bc28900820c043128017041d014602380510002010493c818480a3000c023828901724e8a023c00301e6006c4234045846e0d4c8e340218006045c009889303c5006e09d813302fe006c0d8801b016e04cc21480210246000419c817d29c2101c0d3877d02bd008600d9147016e10a402281330cd2101c107811b0042) (ReplayFast.packedGroup 4 0x6c003800923f6009c38d800500490056000800300360024003800f151a00541ec866723aa479200ac0030002007400d8009000e003c5428a8d002a2c0400b91d500ba0064010ca6f00a62b0200ac00100060024006801b000e003c5428a8d06861c1c00a81a323aa13dc00fc01b001206c4214804d004d00560008009150a1c1c00d8007001e0d0c00a814322f500760008a910002002400d8007001e06a400e81f114e90076000801b003a05b43968a8903520024003800f0002008452f401d8262000c000801b023210f434e816d0e1e06a40048007001e2a14546802506be475404e83d9005a000c000801f1519006e0008a81003a006a00fc4310d8d007600083f1025a4e3a00dc1690013004c00d800100122a040f78001003a01045448023003e483452f8a8f004300f4543401f800229e40008a8f150e0ef4010401d8006000454680f3006e475400f80350002001c00e8095004e0f0416b836b09460dfc06c40278002001c09b8026803f007400f40278002001c753869b012e42da011c001152100260048023000207bc003815715ae0d7c5818b0f00060004003815707b22a348ea86fb0b4215b41468a770d02483453c402380060004009843f149a2a348ea83d915ba0e3c66585a10ada0a345348681241a2a62004c0030002)) (q (ReplayFast.packedGroup 2 0x1c007801d150a2a3400b800b160201740188020801700040028a890012006c003800f05520072002c0030002002454691d5000a003433380030002002404e8a85151a472c33f81a31602007c05240058002005400d80070012002c293800502ce0f140298125002100160018001151a47543338001003a) (q (ReplayFast.packedGroup 1 0xe401d800a800300140018001000e2c42000c00900260004063400b800202c2001c1f3000500260ff8002800b07e4001c0030002001454480090036) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34042 : (runProg 6 (evenMask 217) (s34042,get4 s34042 0) p34042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h100 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34042 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z6846,(R u1 Z3 1)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z4587 u100 100),(R Z7847 u64 64),(R u16 (R u15 Z786 15) 16)⟩,⟨(R Z1655 u80 80),Z5097,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z5675,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R Z7146 u104 104),(R Z164 u20 20)⟩,⟨Z1138,(R (R Z4788 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1925,(R (R Z5322 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2749,(R (R Z5845 u106 106) u126 126),Z2749,Z2749⟩⟩,⟨⟨Z357,(R Z4024 u106 106),(R Z7539 u104 104),Z357⟩,⟨Z1337,(R (R Z4887 u106 106) u126 126),Z1337,Z1337⟩,⟨Z2159,(R (R (R Z5413 u20 20) u84 84) u126 126),Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z6250,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4272 u20 20) u84 84),(R Z7753 u64 64),(R Z561 u79 79)⟩,⟨(R u29 Z1470 29),Z4990,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z5544 u100 100) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,(R Z6612 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,Z6863,(R u65 Z32 65)⟩,⟨Z883,Z4678,Z883,Z883⟩,⟨Z1737,Z5121,Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R Z5723 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3801,Z7245,(R u65 Z227 65)⟩,⟨(R u88 Z1179 88),Z4809,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,(R (R (R Z5345 u20 20) u84 84) u106 106),Z1957,Z1957⟩,⟨Z2792,Z5988,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z420 1),Z4079,Z7624,(R u1 Z420 1)⟩,⟨Z1368,Z4915,Z1368,Z1368⟩,⟨Z2222,Z5442,Z2222,Z2222⟩,⟨Z3018,Z6392,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z578 16),Z4327,(R Z7771 u104 104),(R u16 Z578 16)⟩,⟨(R u93 Z1494 93),Z5011,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z5580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3322,Z6664,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z6982,(R u65 Z65 65)⟩,⟨Z982,Z4733,Z982,Z982⟩,⟨Z1820,Z5147,Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R (R Z5754 u100 100) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3866,(R Z7312 u104 104),Z277⟩,⟨(R u88 Z1242 88),(R Z4831 u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5364 u20 20) u84 84),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2841,Z6038,Z2841,Z2841⟩⟩,⟨⟨Z480,Z4130,(R Z7710 u104 104),Z480⟩,⟨Z1396,(R (R (R Z4950 u20 20) u84 84) u126 126),Z1396,Z1396⟩,⟨Z2246,Z5475,Z2246,Z2246⟩,⟨(R u60 Z3060 60),Z6516,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z611,Z4454,(R Z7797 u104 104),Z611⟩,⟨(R u93 Z1527 93),(R Z5041 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5608 u100 100),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,Z6704,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z7030 u64 64),(R u1 Z103 1)⟩,⟨Z1102,Z4753,Z1102,Z1102⟩,⟨Z1836,(R Z5177 u106 106),Z1836,Z1836⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5797 u106 106),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z297,Z3973,Z7379,Z297⟩,⟨Z1304,Z4855,Z1304,Z1304⟩,⟨(R Z2052 u39 39),(R (R Z5385 u20 20) u84 84),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u88 Z2881 88),Z6154,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u15 Z518 15),Z4172,Z7734,(R u15 Z518 15)⟩,⟨Z1425,Z4968,Z1425,Z1425⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z5514 u106 106),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨(R Z3179 u64 64),Z6564,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4536,Z7820,(R Z719 u80 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2490 49),Z5639,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z6771 u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z6850,(R u65 Z19 65)⟩,⟨(R u16 Z791 16),Z4603,(R Z7852 u64 64),(R u16 Z791 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5102,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5700 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3760,Z7158,Z172⟩,⟨Z1160,(R (R Z4793 u20 20) u84 84),Z1160,Z1160⟩,⟨Z1931,(R (R Z5329 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2770,(R (R Z5852 u106 106) u126 126),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z364 16),(R Z4043 u126 126),(R Z7543 u104 104),(R u16 Z364 16)⟩,⟨Z1347,Z4897,Z1347,Z1347⟩,⟨Z2189,(R Z5421 u100 100),Z2189,Z2189⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6274,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R (R Z4291 u20 20) u84 84),Z7757,Z565⟩,⟨(R u29 Z1477 29),Z4996,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z5550 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3299,(R (R Z6626 u64 64) u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z6869,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),Z4693,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1761 u100 100),Z5126,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2558 113),(R Z5734 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z257,Z3827,(R Z7257 u104 104),Z257⟩,⟨(R u88 Z1183 88),Z4815,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,(R (R (R Z5350 u20 20) u84 84) u126 126),Z1969,Z1969⟩,⟨(R u103 Z2816 103),(R Z6000 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R Z7689 u104 104),(R u65 Z441 65)⟩,⟨Z1375,Z4920,Z1375,Z1375⟩,⟨Z2229,(R Z5457 u106 106),Z2229,Z2229⟩,⟨Z3042,Z6424,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z583 16),(R Z4343 u106 106),Z7776,(R u16 Z583 16)⟩,⟨(R u93 Z1499 93),(R Z5017 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),(R Z5591 u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,(R Z6672 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z6993 u104 104),(R u65 Z69 65)⟩,⟨(R Z986 u84 84),Z4738,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1824,(R Z5153 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z5760 u100 100),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3875,Z7356,Z285⟩,⟨(R u88 (R Z1249 u84 84) 88),Z4837,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5369 u20 20) u84 84),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6062,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z488,Z4139,Z7718,Z488⟩,⟨Z1406,Z4954,Z1406,Z1406⟩,⟨(R u60 Z2252 60),Z5480,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3067 60),(R Z6532 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4515 u100 100),(R (R Z7802 u64 64) u104 104),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),Z5046,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5613 u100 100),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3386,Z6722,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7123,(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),Z4757,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1840,Z5182,Z1840,Z1840⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),Z5802,(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3979,Z7383,(R u15 Z308 15)⟩,⟨Z1315,(R (R Z4861 u100 100) u106 106),Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R (R (R Z5397 u20 20) u84 84) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2916,(R Z6168 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u15 Z530 15),(R Z4182 u126 126),Z7739,(R u15 Z530 15)⟩,⟨(R Z1434 u20 20),Z4973,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u124 124),Z5520,(R (R (R Z2294 u100 100) u106 106) u124 124),(R (R (R Z2294 u100 100) u106 106) u124 124)⟩,⟨Z3183,(R Z6572 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4546 u126 126),Z7825,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5646,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R Z6817 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z6855 u64 64),(R u65 Z23 65)⟩,⟨(R u16 Z803 16),(R Z4616 u126 126),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5106,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5711 u100 100),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3765,(R Z7166 u64 64),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1169 u24 24),(R (R Z4798 u20 20) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R Z5335 u20 20) u84 84),Z1943,Z1943⟩,⟨(R Z2781 u126 126),Z5865,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z376 u24 24),Z4051,Z7559,(R Z376 u24 24)⟩,⟨Z1354,(R (R Z4905 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2210,Z5427,Z2210,Z2210⟩,⟨(R u60 Z3000 60),Z6358,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z569,(R (R Z4298 u20 20) u84 84),Z7761,Z569⟩,⟨(R u93 Z1486 93),Z5001,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5555,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6636,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,Z6875,(R u1 Z41 1)⟩,⟨(R Z932 u84 84),Z4706,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),Z5137,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z5741 u126 126),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z266,Z3831,(R (R Z7271 u64 64) u104 104),Z266⟩,⟨Z1200,Z4821,Z1200,Z1200⟩,⟨(R Z1974 u104 104),(R (R Z5354 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2823 103),Z6010,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z459,Z4107,(R Z7697 u104 104),Z459⟩,⟨Z1388,(R (R Z4940 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2238,(R Z5462 u126 126),Z2238,Z2238⟩,⟨(R Z3047 u124 124),(R Z6448 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z594,(R Z4363 u126 126),Z7784,Z594⟩,⟨(R u29 Z1503 29),Z5023,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z5597,Z2382,Z2382⟩,⟨Z3341,Z6682,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R Z7009 u104 104),(R u1 Z89 1)⟩,⟨(R u29 Z1056 29),Z4742,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z5159,Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,Z3879,Z7363,Z289⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z4842 u106 106),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨Z2043,(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),Z2043,Z2043⟩,⟨Z2867,Z6082,Z2867,Z2867⟩⟩,⟨⟨Z499,(R Z4151 u100 100),Z7724,Z499⟩,⟨Z1410,(R Z4959 u106 106),Z1410,Z1410⟩,⟨(R u60 Z2256 60),Z5499,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6540 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4526 u106 106),(R (R Z7807 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5052 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,Z5621,Z2467,Z2467⟩,⟨Z3417,Z6753,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7130,(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),Z4763,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u45 Z1879 45),(R Z5188 u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2708 113),(R Z5809 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3996,(R Z7391 u64 64),(R u103 Z333 103)⟩,⟨Z1322,(R (R Z4866 u100 100) u126 126),Z1322,Z1322⟩,⟨(R Z2133 u106 106),(R (R (R Z5402 u20 20) u84 84) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),Z6192,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z542,Z4187,(R Z7743 u104 104),Z542⟩,⟨Z1451,Z4979,Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z5531,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3235 u64 64),Z6582,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4551,Z7834,(R u16 (R u15 Z778 15) 16)⟩,⟨Z1606,Z5088,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5654,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z6833,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R Z6859 u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4658 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5115,Z1730,Z1730⟩,⟨(R u113 Z2550 113),(R Z5718 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7187 u64 64),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z4802,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1948,(R (R Z5340 u20 20) u84 84),Z1948,Z1948⟩,⟨(R Z2785 u126 126),Z5954,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u88 Z391 88),Z4064,(R Z7597 u104 104),(R u88 Z391 88)⟩,⟨Z1358,Z4910,Z1358,Z1358⟩,⟨Z2217,(R Z5436 u106 106),Z2217,Z2217⟩,⟨(R u60 Z3005 60),Z6376,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z573,(R (R Z4312 u20 20) u84 84),(R Z7767 u64 64),Z573⟩,⟨(R u93 Z1490 93),Z5006,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5570 u106 106) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,(R Z6652 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z6895,(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R Z4716 u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),Z5142,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z5746,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z270,Z3859,(R Z7282 u64 64),Z270⟩,⟨(R u88 Z1235 88),Z4826,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u103 Z2016 103),(R (R Z5359 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),(R Z6026 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z472,(R Z4116 u126 126),(R Z7705 u104 104),Z472⟩,⟨Z1392,(R (R (R Z4945 u20 20) u84 84) u106 106),Z1392,Z1392⟩,⟨Z2242,(R Z5469 u100 100),Z2242,Z2242⟩,⟨Z3051,(R Z6504 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z601,Z4402,(R Z7790 u64 64),Z601⟩,⟨(R u29 Z1507 29),Z5028,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5603,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3355,(R Z6688 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7023,(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z4747,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5164,Z1832,Z1832⟩,⟨(R u60 Z2642 60),(R Z5782 u100 100),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z293,Z3883,(R Z7372 u104 104),Z293⟩,⟨(R u93 Z1286 93),(R Z4849 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R (R (R (R Z5380 u20 20) u84 84) u100 100) u126 126),Z2047,Z2047⟩,⟨(R u88 Z2873 88),(R Z6138 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4164 u106 106),Z7730,(R Z509 u106 106)⟩,⟨Z1416,(R Z4964 u126 126),Z1416,Z1416⟩,⟨(R u60 Z2261 60),Z5505,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6550,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z696 u13 13),Z4531,(R Z7815 u104 104),(R Z696 u13 13)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5074 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2484 u80 80),(R Z5633 u106 106),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3458,Z6757,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7137 u104 104),Z141⟩,⟨(R u88 Z1134 88),(R (R Z4784 u20 20) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),(R (R Z5316 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z5816 u126 126),Z2734,Z2734⟩⟩,⟨⟨(R Z347 u79 79),Z4008,(R Z7514 u104 104),(R Z347 u79 79)⟩,⟨Z1330,(R Z4874 u126 126),Z1330,Z1330⟩,⟨Z2151,(R (R Z5407 u20 20) u84 84),Z2151,Z2151⟩,⟨Z2946,Z6212,Z2946,Z2946⟩⟩,⟨⟨Z554,(R (R Z4258 u20 20) u84 84),Z7748,Z554⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z4984 u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z5537,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3245,(R Z6604 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z4563 u100 100) u106 106),(R Z7841 u64 64),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u88 Z1641 88),(R Z5092 u100 100),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2515 113),(R Z5661 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z6841,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z6847 u64 64),(R u1 Z5 1)⟩,⟨(R u16 (R u15 Z787 15) 16),(R Z4595 u106 106),(R Z7848 u64 64),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5098,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z5676,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3756,(R Z7147 u104 104),(R Z165 u20 20)⟩,⟨Z1140,(R (R (R Z4789 u20 20) u84 84) u100 100),Z1140,Z1140⟩,⟨Z1927,(R (R Z5323 u20 20) u84 84),Z1927,Z1927⟩,⟨Z2750,(R Z5846 u106 106),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z358 16),Z4030,(R Z7540 u104 104),(R u16 Z358 16)⟩,⟨Z1344,(R Z4888 u106 106),Z1344,Z1344⟩,⟨Z2160,(R (R Z5414 u20 20) u84 84),Z2160,Z2160⟩,⟨Z2965,Z6268,Z2965,Z2965⟩⟩,⟨⟨Z562,(R (R (R Z4274 u20 20) u84 84) u100 100),Z7754,Z562⟩,⟨(R u29 Z1472 29),Z4991,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z5545 u100 100),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R Z6620 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z6864,(R u65 Z34 65)⟩,⟨(R Z904 u20 20),Z4679,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1757,Z5122,Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z5724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7248,(R u65 Z232 65)⟩,⟨(R u88 Z1180 88),(R Z4811 u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,(R (R Z5346 u20 20) u84 84),Z1960,Z1960⟩,⟨Z2796,Z5992,Z2796,Z2796⟩⟩,⟨⟨(R Z429 u13 13),Z4080,Z7625,(R Z429 u13 13)⟩,⟨Z1369,Z4916,Z1369,Z1369⟩,⟨Z2223,Z5443,Z2223,Z2223⟩,⟨Z3037,Z6394,Z3037,Z3037⟩⟩,⟨⟨Z579,Z4328,(R Z7773 u104 104),Z579⟩,⟨(R u93 Z1495 93),(R Z5012 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5583,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,Z6666,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z6984 u104 104),(R u65 Z66 65)⟩,⟨(R Z983 u84 84),(R (R Z4735 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,(R (R Z5150 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z5755 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,Z3868,(R Z7345 u104 104),Z281⟩,⟨(R u88 Z1243 88),Z4833,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5366 u20 20) u84 84) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2843,Z6046,Z2843,Z2843⟩⟩,⟨⟨Z481,Z4131,Z7712,Z481⟩,⟨Z1400,(R (R Z4951 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u60 Z2248 60),Z5476,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),Z6520,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4463 u126 126),(R Z7798 u104 104),(R Z612 u80 80)⟩,⟨(R u93 Z1528 93),Z5042,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R (R Z5610 u100 100) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3376,(R Z6708 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7035 u64 64),(R u1 Z104 1)⟩,⟨Z1114,Z4754,Z1114,Z1114⟩,⟨Z1837,Z5178,Z1837,Z1837⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z5798 u106 106),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z298,Z3974,Z7380,Z298⟩,⟨Z1307,(R Z4857 u126 126),Z1307,Z1307⟩,⟨(R Z2053 u39 39),(R (R Z5386 u20 20) u84 84),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2884 88),Z6156,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u15 Z519 15),Z4174,Z7735,(R u15 Z519 15)⟩,⟨(R u60 Z1426 60),(R Z4969 u100 100),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5516,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3180 u64 64),(R Z6566 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4538,Z7821,(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z5642,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,Z6774,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z6851,(R u65 Z20 65)⟩,⟨(R u16 Z792 16),Z4607,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5103,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5707 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3761,Z7160,Z178⟩,⟨Z1161,(R (R Z4794 u20 20) u84 84),Z1161,Z1161⟩,⟨Z1936,(R (R (R Z5330 u20 20) u84 84) u100 100),Z1936,Z1936⟩,⟨Z2772,(R Z5858 u126 126),Z2772,Z2772⟩⟩,⟨⟨Z366,(R Z4044 u126 126),(R Z7544 u104 104),Z366⟩,⟨Z1348,(R Z4899 u126 126),Z1348,Z1348⟩,⟨Z2197,Z5422,Z2197,Z2197⟩,⟨(R (R Z2996 u106 106) u124 124),Z6280,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4294 u20 20) u84 84),(R Z7758 u64 64),(R u16 Z566 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4997,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2322 109),(R Z5552 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,(R (R Z6628 u64 64) u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z6871,(R u1 Z38 1)⟩,⟨Z908,Z4694,Z908,Z908⟩,⟨(R (R Z1762 u100 100) u106 106),Z5127,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2574,(R (R Z5736 u106 106) u126 126),Z2574,Z2574⟩⟩,⟨⟨Z261,Z3828,Z7259,Z261⟩,⟨(R u88 Z1184 88),(R Z4816 u100 100),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1971 u104 104),(R (R Z5351 u20 20) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2819 103),Z6004,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4095 u106 106),Z7690,(R u65 Z447 65)⟩,⟨Z1380,(R (R Z4937 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2235,Z5458,Z2235,Z2235⟩,⟨Z3043,Z6426,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z584 16),Z4351,Z7779,(R u16 Z584 16)⟩,⟨Z1500,(R (R Z5019 u100 100) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z5593,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,Z6674,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z6995,(R u65 Z70 65)⟩,⟨Z988,Z4739,Z988,Z988⟩,⟨Z1825,(R (R Z5155 u100 100) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R (R Z5768 u100 100) u106 106),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3876,Z7357,Z286⟩,⟨(R u88 (R Z1250 u84 84) 88),Z4838,(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u103 Z2029 103),(R (R (R Z5371 u20 20) u84 84) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6070 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z491,Z4146,Z7720,Z491⟩,⟨Z1407,Z4955,Z1407,Z1407⟩,⟨Z2253,(R Z5490 u106 106),Z2253,Z2253⟩,⟨(R u60 Z3068 60),Z6534,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4518,(R Z7803 u104 104),(R Z617 u80 80)⟩,⟨(R u93 Z1534 93),Z5047,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2435,(R (R Z5615 u100 100) u126 126),Z2435,Z2435⟩,⟨Z3395,(R Z6723 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7125,(R u65 Z118 65)⟩,⟨Z1120,(R Z4758 u100 100),Z1120,Z1120⟩,⟨Z1842,Z5183,Z1842,Z1842⟩,⟨Z2681,Z5803,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z314 15),Z3980,Z7385,(R u15 Z314 15)⟩,⟨Z1316,(R Z4862 u100 100),Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R (R (R Z5398 u20 20) u84 84) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z6170,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4183 u126 126),(R Z7740 u64 64),(R u15 Z531 15)⟩,⟨Z1440,Z4975,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z5521,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z6576,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R Z4547 u126 126),Z7830,(R u16 (R u15 Z730 15) 16)⟩,⟨(R u93 Z1592 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R Z5648 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,Z6829,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R Z6856 u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4619,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5108 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2531 49),(R Z5712 u100 100),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3767,Z7170,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1170 u24 24),Z4799,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,(R (R Z5336 u20 20) u84 84),Z1945,Z1945⟩,⟨(R Z2782 u126 126),(R Z5868 u126 126),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z380,Z4052,(R Z7565 u64 64),Z380⟩,⟨Z1355,Z4906,Z1355,Z1355⟩,⟨Z2211,Z5432,Z2211,Z2211⟩,⟨(R u60 Z3002 60),Z6360,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 Z570 16),(R (R (R Z4306 u20 20) u84 84) u126 126),(R Z7762 u64 64),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),(R Z5002 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z5557 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z6644,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z6876,(R u1 Z42 1)⟩,⟨(R Z933 u84 84),Z4707,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1789,(R Z5138 u100 100),Z1789,Z1789⟩,⟨(R u49 Z2579 49),Z5742,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3833,Z7273,Z267⟩,⟨(R u88 Z1229 88),Z4822,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1975,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z6012,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z463,Z4108,Z7698,Z463⟩,⟨Z1389,(R (R Z4941 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2239,Z5463,Z2239,Z2239⟩,⟨(R Z3048 u124 124),Z6496,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z595,(R Z4364 u126 126),Z7785,Z595⟩,⟨(R u29 Z1504 29),Z5024,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5599,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z6683,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R Z7010 u104 104),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z4744 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1829,Z5160,Z1829,Z1829⟩,⟨Z2628,(R Z5775 u100 100),Z2628,Z2628⟩⟩,⟨⟨Z290,Z3880,Z7364,Z290⟩,⟨Z1254,Z4844,Z1254,Z1254⟩,⟨Z2044,(R (R (R Z5376 u20 20) u84 84) u100 100),Z2044,Z2044⟩,⟨Z2868,Z6094,Z2868,Z2868⟩⟩,⟨⟨Z502,Z4155,Z7725,Z502⟩,⟨Z1411,Z4960,Z1411,Z1411⟩,⟨Z2257,(R Z5501 u126 126),Z2257,Z2257⟩,⟨(R (R u60 Z3077 60) u64 64),Z6544,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z671,(R Z4527 u106 106),(R Z7809 u104 104),Z671⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5053,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2473,(R Z5623 u126 126),Z2473,Z2473⟩,⟨Z3418,Z6754,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,Z7131,(R u65 Z128 65)⟩,⟨(R u88 Z1125 88),Z4764,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z1880 45),(R Z5192 u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2714 113),Z5810,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4000,Z7395,(R u103 Z336 103)⟩,⟨Z1323,(R Z4867 u100 100),Z1323,Z1323⟩,⟨Z2138,(R (R Z5403 u20 20) u84 84),Z2138,Z2138⟩,⟨(R u113 Z2934 113),(R Z6202 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z546,Z4188,(R Z7745 u104 104),Z546⟩,⟨(R (R Z1461 u84 84) u124 124),Z4980,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z5533,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3237,Z6588,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4552,Z7835,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u16 Z1618 16),Z5089,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2512 113),Z5657,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,Z6834,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R Z6860 u104 104),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4659 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5117 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2551 113),Z5719,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R Z7207 u104 104),(R u1 Z206 1)⟩,⟨(R u88 Z1175 88),(R Z4803 u100 100),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1949,(R (R Z5341 u20 20) u84 84),Z1949,Z1949⟩,⟨(R Z2786 u126 126),Z5962,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4066,(R Z7606 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1359,(R Z4911 u100 100),Z1359,Z1359⟩,⟨Z2218,Z5438,Z2218,Z2218⟩,⟨(R u60 Z3006 60),Z6378,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z574,Z4315,(R Z7768 u64 64),Z574⟩,⟨(R u93 Z1491 93),Z5007,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),(R Z5571 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z6654,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z6900 u64 64),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),Z4718,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1810 103),Z5143,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2590 49),(R Z5748 u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z273,Z3860,Z7285,Z273⟩,⟨(R u88 Z1236 88),Z4827,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 Z2021 103),(R (R (R Z5361 u20 20) u84 84) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),(R Z6028 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z475,Z4119,(R Z7706 u104 104),Z475⟩,⟨Z1393,(R (R Z4946 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2243,(R (R Z5471 u100 100) u126 126),Z2243,Z2243⟩,⟨(R u60 Z3054 60),Z6508,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4426,Z7794,Z605⟩,⟨(R u29 Z1508 29),(R Z5036 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5604,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3357,Z6696,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,Z7024,(R u1 Z100 1)⟩,⟨Z1091,(R Z4749 u126 126),Z1091,Z1091⟩,⟨Z1833,(R Z5172 u106 106),Z1833,Z1833⟩,⟨(R u60 Z2645 60),(R (R Z5784 u100 100) u126 126),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z294,Z3884,(R (R Z7376 u64 64) u104 104),Z294⟩,⟨(R u93 Z1287 93),Z4850,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R (R Z5381 u20 20) u84 84) u100 100),Z2048,Z2048⟩,⟨(R u88 Z2875 88),Z6146,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z510 u106 106),Z4167,(R Z7731 u64 64),(R Z510 u106 106)⟩,⟨(R u60 Z1417 60),Z4965,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2262 60),(R Z5508 u126 126),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6552,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z714,Z4532,(R (R Z7816 u64 64) u104 104),Z714⟩,⟨(R u29 Z1566 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5634 u106 106),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,Z6758,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z154,Z3735,Z7138,Z154⟩,⟨(R u88 Z1135 88),(R (R Z4785 u20 20) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2737,(R Z5838 u106 106),Z2737,Z2737⟩⟩,⟨⟨Z353,(R Z4011 u100 100),(R Z7523 u104 104),Z353⟩,⟨Z1332,Z4875,Z1332,Z1332⟩,⟨Z2156,(R (R Z5408 u20 20) u84 84),Z2156,Z2156⟩,⟨(R u60 Z2958 60),Z6214,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z558,(R (R Z4262 u20 20) u84 84),Z7749,Z558⟩,⟨(R (R Z1465 u84 84) u124 124),Z4986,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5540 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R Z6606 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z4567 u100 100),(R Z7842 u64 64),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1645,Z5093,Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z5662,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,Z6842,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z6848 u104 104),(R u1 Z8 1)⟩,⟨(R u16 Z788 16),(R Z4596 u106 106),Z7849,(R u16 Z788 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5100 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z5688 u106 106),Z2522,Z2522⟩⟩,⟨⟨(R Z166 u20 20),Z3758,Z7152,(R Z166 u20 20)⟩,⟨Z1146,(R (R Z4790 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1928,(R (R (R Z5325 u20 20) u84 84) u126 126),Z1928,Z1928⟩,⟨Z2754,(R (R Z5848 u106 106) u126 126),Z2754,Z2754⟩⟩,⟨⟨Z360,Z4034,(R Z7541 u104 104),Z360⟩,⟨Z1345,Z4889,Z1345,Z1345⟩,⟨Z2161,(R (R (R Z5417 u20 20) u84 84) u126 126),Z2161,Z2161⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6270,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4278 u20 20) u84 84),Z7755,(R Z563 u79 79)⟩,⟨(R u29 Z1473 29),Z4993,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5546 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z6622 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z6866,Z35⟩,⟨(R Z905 u20 20),(R Z4687 u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5123,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2556 113),(R Z5732 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,Z3825,(R Z7249 u104 104),Z244⟩,⟨(R u88 Z1181 88),Z4812,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,(R (R Z5347 u20 20) u84 84),Z1967,Z1967⟩,⟨Z2805,Z5996,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z434 65),(R Z4083 u100 100),Z7630,(R u65 Z434 65)⟩,⟨Z1370,Z4917,Z1370,Z1370⟩,⟨Z2224,Z5449,Z2224,Z2224⟩,⟨Z3038,(R Z6400 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z580,(R Z4331 u100 100),(R Z7774 u104 104),Z580⟩,⟨(R u93 Z1496 93),(R Z5015 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z5586 u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,Z6668,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z6986,(R u65 Z67 65)⟩,⟨(R Z984 u84 84),Z4736,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R Z5151 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R Z5756 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,Z3873,(R Z7352 u64 64),Z282⟩,⟨(R u88 Z1247 88),Z4834,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5367 u20 20) u84 84),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2846,Z6058,Z2846,Z2846⟩⟩,⟨⟨Z485,Z4132,Z7715,Z485⟩,⟨Z1401,Z4952,Z1401,Z1401⟩,⟨Z2249,Z5477,Z2249,Z2249⟩,⟨(R u60 Z3062 60),Z6524,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4498,(R Z7800 u104 104),(R Z613 u80 80)⟩,⟨(R u93 Z1529 93),Z5043,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5611 u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3380,(R Z6712 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7087 u104 104),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),Z4755,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,Z5179,Z1838,Z1838⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z5800 u106 106) u126 126),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z299,Z3976,Z7381,Z299⟩,⟨Z1309,Z4858,Z1309,Z1309⟩,⟨(R Z2054 u39 39),(R (R (R Z5388 u20 20) u84 84) u126 126),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2887 u104 104),Z6160,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u15 Z524 15),Z4175,Z7736,(R u15 Z524 15)⟩,⟨(R u60 Z1429 60),Z4970,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),Z5517,(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,⟨(R Z3181 u64 64),(R Z6568 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4539,(R Z7822 u64 64),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),(R (R (R Z5081 u20 20) u84 84) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z5643,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3471,(R Z6778 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z6853,(R u65 Z21 65)⟩,⟨(R u16 Z794 16),Z4608,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5104,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5708 u100 100),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3762,Z7164,(R Z188 u84 84)⟩,⟨Z1165,(R (R Z4795 u20 20) u84 84),Z1165,Z1165⟩,⟨Z1937,(R (R Z5331 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2773,Z5859,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z368 16),Z4047,(R (R Z7545 u64 64) u104 104),(R u16 Z368 16)⟩,⟨Z1349,Z4900,Z1349,Z1349⟩,⟨Z2198,(R Z5424 u106 106),Z2198,Z2198⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6286,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z567,(R (R Z4295 u20 20) u84 84),Z7759,Z567⟩,⟨(R u93 Z1484 93),Z4998,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5553,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,Z6632,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z6872,(R u1 Z39 1)⟩,⟨Z927,Z4695,Z927,Z927⟩,⟨(R Z1763 u106 106),Z5132,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2575,(R Z5737 u106 106),Z2575,Z2575⟩⟩,⟨⟨Z262,Z3829,(R Z7266 u104 104),Z262⟩,⟨Z1186,Z4817,Z1186,Z1186⟩,⟨(R Z1972 u104 104),(R (R Z5352 u20 20) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2821 103),Z6006,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u106 106),Z7691,(R u65 Z452 65)⟩,⟨Z1383,(R (R Z4938 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2236,Z5459,Z2236,Z2236⟩,⟨Z3044,Z6428,Z3044,Z3044⟩⟩,⟨⟨Z585,Z4355,(R Z7781 u64 64),Z585⟩,⟨(R u29 Z1501 29),(R Z5020 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5594,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,Z6678,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,Z7003,(R u65 Z71 65)⟩,⟨Z1042,Z4740,Z1042,Z1042⟩,⟨Z1826,(R Z5156 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R (R Z5769 u100 100) u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z3877,(R Z7361 u64 64),Z287⟩,⟨(R u88 Z1251 88),(R Z4839 u100 100),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2041,(R (R Z5372 u20 20) u84 84),Z2041,Z2041⟩,⟨(R (R Z2865 u24 24) u64 64),Z6078,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z496,Z4147,Z7721,Z496⟩,⟨Z1408,(R Z4956 u100 100),Z1408,Z1408⟩,⟨(R u60 Z2254 60),(R (R Z5492 u106 106) u126 126),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),Z6536,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4519,(R Z7805 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,(R Z5049 u126 126),Z1553,Z1553⟩,⟨(R u16 Z2453 16),(R Z5616 u100 100),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3405,Z6725,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,Z7128,(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),Z4759,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1844,(R Z5185 u126 126),Z1844,Z1844⟩,⟨(R u49 Z2682 49),Z5806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z3986 u20 20) u84 84),(R Z7387 u64 64),(R Z323 u39 39)⟩,⟨Z1318,(R Z4863 u100 100),Z1318,Z1318⟩,⟨(R u109 Z2122 109),(R (R (R Z5399 u20 20) u84 84) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z6178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R Z4184 u126 126),(R Z7741 u104 104),Z536⟩,⟨Z1442,(R Z4977 u126 126),Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R Z5522 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3233 u64 64),Z6578,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),(R Z4548 u126 126),(R Z7831 u64 64),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u93 Z1594 93),(R (R (R Z5086 u20 20) u84 84) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5649,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z6831 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z6857 u104 104),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4651 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5109,Z1723,Z1723⟩,⟨(R u49 Z2532 49),(R Z5713 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3773,(R Z7180 u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1171 u24 24),Z4800,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1946,(R (R (R Z5338 u20 20) u84 84) u126 126),Z1946,Z1946⟩,⟨Z2783,(R Z5871 u126 126),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4058 u20 20) u84 84),Z7583,(R u88 Z382 88)⟩,⟨Z1356,Z4907,Z1356,Z1356⟩,⟨Z2212,(R Z5433 u100 100),Z2212,Z2212⟩,⟨(R u60 Z3003 60),(R Z6370 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R Z4308 u20 20) u84 84) u126 126),Z7763,(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),Z5003,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5567 u106 106),Z2329,Z2329⟩,⟨(R Z3314 u126 126),Z6648,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R Z6877 u64 64),(R u1 Z43 1)⟩,⟨Z934,(R Z4714 u126 126),Z934,Z934⟩,⟨(R Z1791 u39 39),Z5139,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),Z5743,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z268,Z3854,Z7278,Z268⟩,⟨(R u88 Z1230 88),(R Z4824 u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1976 u104 104),(R (R Z5357 u20 20) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2829 103),Z6020,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z469,(R Z4113 u126 126),Z7699,Z469⟩,⟨Z1390,(R (R (R Z4942 u20 20) u84 84) u100 100),Z1390,Z1390⟩,⟨Z2240,(R Z5464 u100 100),Z2240,Z2240⟩,⟨(R Z3049 u124 124),Z6500,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z599,(R Z4381 u100 100),(R Z7786 u64 64),Z599⟩,⟨(R u29 Z1505 29),Z5025,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z5601 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6684,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3660,(R Z7011 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4745,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,Z5161,Z1830,Z1830⟩,⟨(R u60 Z2636 60),(R Z5778 u100 100),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z291,Z3881,Z7367,Z291⟩,⟨(R u29 Z1255 29),(R Z4847 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,(R (R (R Z5377 u20 20) u84 84) u100 100),Z2045,Z2045⟩,⟨(R u88 Z2870 88),(R Z6100 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z507 u106 106),Z4156,(R Z7726 u64 64),(R Z507 u106 106)⟩,⟨Z1412,Z4961,Z1412,Z1412⟩,⟨(R u60 Z2258 60),Z5502,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6546,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4528 u106 106),(R Z7810 u104 104),(R u16 Z682 16)⟩,⟨(R u29 Z1557 29),(R Z5056 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u104 104),Z5624,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3427,Z6755,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7132,(R u65 Z129 65)⟩,⟨(R u88 Z1132 88),(R Z4766 u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5313 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),(R Z5812 u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4006,(R Z7396 u64 64),(R u103 Z342 103)⟩,⟨Z1327,(R Z4869 u106 106),Z1327,Z1327⟩,⟨Z2145,(R (R Z5404 u20 20) u84 84),Z2145,Z2145⟩,⟨(R u113 Z2939 113),Z6208,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z547,(R (R Z4254 u20 20) u84 84),(R Z7746 u104 104),Z547⟩,⟨(R Z1462 u124 124),(R Z4981 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5535 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3242,(R Z6598 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z4554 u100 100),(R Z7836 u64 64),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5090,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z5658,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z6839,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z6861 u104 104),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4667 u106 106) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5118,Z1735,Z1735⟩,⟨(R u113 Z2552 113),Z5720,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R Z7240 u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1177 88),Z4804,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1950,(R (R (R Z5342 u20 20) u84 84) u100 100),Z1950,Z1950⟩,⟨Z2787,Z5966,Z2787,Z2787⟩⟩,⟨⟨Z406,Z4069,(R (R Z7611 u64 64) u104 104),Z406⟩,⟨Z1360,Z4912,Z1360,Z1360⟩,⟨Z2219,Z5439,Z2219,Z2219⟩,⟨(R u60 Z3007 60),Z6380,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4319,(R Z7769 u104 104),(R u16 Z576 16)⟩,⟨(R u93 Z1492 93),Z5008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5577,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,Z6656,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z6951 u104 104),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4719,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1815 u100 100),Z5144,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2591 49),Z5749,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z275,Z3861,(R Z7286 u64 64),Z275⟩,⟨(R u88 Z1237 88),(R Z4828 u100 100),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 Z2022 103),(R (R Z5362 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2835,Z6030,Z2835,Z2835⟩⟩,⟨⟨Z478,(R (R Z4126 u20 20) u84 84),(R Z7707 u104 104),Z478⟩,⟨Z1394,(R (R Z4947 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2244,(R Z5472 u100 100),Z2244,Z2244⟩,⟨(R u60 Z3055 60),Z6510,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z606,Z4428,(R Z7795 u64 64),Z606⟩,⟨(R u29 Z1509 29),(R Z5038 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5606 u126 126),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3359,(R Z6700 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7028,(R u1 Z101 1)⟩,⟨Z1095,Z4750,Z1095,Z1095⟩,⟨Z1834,(R Z5174 u106 106),Z1834,Z1834⟩,⟨(R Z2651 u20 20),(R (R Z5788 u100 100) u126 126),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z295,Z3885,Z7377,Z295⟩,⟨(R u93 Z1292 93),(R Z4852 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,(R (R (R Z5383 u20 20) u84 84) u106 106),Z2049,Z2049⟩,⟨Z2877,Z6148,Z2877,Z2877⟩⟩,⟨⟨(R Z511 u106 106),Z4170,(R Z7732 u64 64),(R Z511 u106 106)⟩,⟨(R u60 Z1420 60),Z4966,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,Z5510,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6559,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z715,Z4534,(R (R Z7817 u64 64) u104 104),Z715⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5076 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5636 u106 106) u126 126),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3462,Z6759,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3737,Z7139,Z159⟩,⟨(R u88 Z1136 88),(R (R Z4786 u20 20) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5318 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2743,(R Z5839 u106 106),Z2743,Z2743⟩⟩,⟨⟨Z354,Z4015,Z7525,Z354⟩,⟨Z1335,(R Z4884 u106 106),Z1335,Z1335⟩,⟨Z2157,(R (R (R Z5410 u20 20) u84 84) u126 126),Z2157,Z2157⟩,⟨(R u60 Z2959 60),Z6224,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4266 u20 20) u84 84),Z7751,(R Z559 u79 79)⟩,⟨(R u29 Z1468 29),Z4987,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5541,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3255,(R Z6608 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z4575 u100 100),Z7844,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u88 Z1647 88),(R Z5095 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2517 113),(R (R Z5670 u100 100) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z6843,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3533,Z6849,(R u1 Z18 1)⟩,⟨(R u16 Z790 16),Z4599,(R Z7851 u64 64),(R u16 Z790 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5101,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5691 u106 106) u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3759,Z7155,(R Z167 u20 20)⟩,⟨Z1148,(R (R (R Z4792 u20 20) u84 84) u106 106),Z1148,Z1148⟩,⟨Z1930,(R (R Z5326 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2763,(R Z5849 u106 106),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z362 16),Z4035,(R Z7542 u104 104),(R u16 Z362 16)⟩,⟨Z1346,(R Z4896 u126 126),Z1346,Z1346⟩,⟨Z2162,Z5420,Z2162,Z2162⟩,⟨(R (R Z2994 u124 124) u126 126),Z6272,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4280 u20 20) u84 84),Z7756,(R Z564 u79 79)⟩,⟨(R u29 Z1474 29),(R Z4995 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z5549 u100 100) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3298,(R Z6624 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z6868 u64 64),(R u1 Z36 1)⟩,⟨(R Z906 u20 20),Z4691,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5125 u126 126),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2557 113),(R Z5733 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z3826,Z7251,Z247⟩,⟨(R u88 Z1182 88),Z4813,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1968,(R (R Z5348 u20 20) u84 84),Z1968,Z1968⟩,⟨(R Z2810 u39 39),(R Z5998 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4087,Z7688,(R u65 Z440 65)⟩,⟨Z1374,(R Z4919 u126 126),Z1374,Z1374⟩,⟨Z2225,Z5455,Z2225,Z2225⟩,⟨Z3041,Z6408,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z582 16),Z4336,(R (R Z7775 u64 64) u104 104),(R u16 Z582 16)⟩,⟨(R u93 Z1497 93),(R Z5016 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z5589,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R Z6670 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z6987,(R u65 Z68 65)⟩,⟨(R Z985 u84 84),Z4737,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1823,(R Z5152 u100 100),Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R (R Z5759 u100 100) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z3874,Z7353,Z284⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z4836 u126 126),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5368 u20 20) u84 84),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z2861 u64 64),Z6060,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z486,Z4134,Z7716,Z486⟩,⟨Z1404,Z4953,Z1404,Z1404⟩,⟨(R u60 Z2250 60),(R Z5479 u126 126),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3066 60),Z6528,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4511,(R Z7801 u104 104),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5045 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R Z5612 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,Z6720,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,Z7102,(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z4756,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1839,(R Z5181 u126 126),Z1839,Z1839⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R Z5801 u106 106),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z300,Z3978,(R Z7382 u64 64),Z300⟩,⟨Z1311,(R Z4859 u100 100),Z1311,Z1311⟩,⟨Z2083,(R (R Z5389 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2893,(R Z6166 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u15 Z525 15),Z4176,Z7738,(R u15 Z525 15)⟩,⟨(R u60 Z1432 60),(R Z4972 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5519 u126 126),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3182 u64 64),(R Z6570 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z722,Z4540,Z7824,Z722⟩,⟨(R u93 Z1583 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z5645 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3472,(R Z6798 u104 104),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z6854,(R u65 Z22 65)⟩,⟨(R u16 Z795 16),(R Z4615 u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5105 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z5710 u100 100) u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3763,Z7165,(R Z189 u100 100)⟩,⟨Z1167,(R (R (R Z4797 u20 20) u84 84) u126 126),Z1167,Z1167⟩,⟨Z1940,(R (R Z5334 u20 20) u84 84),Z1940,Z1940⟩,⟨Z2776,(R Z5864 u126 126),Z2776,Z2776⟩⟩,⟨⟨(R u16 Z371 16),Z4048,Z7558,(R u16 Z371 16)⟩,⟨Z1353,(R Z4903 u126 126),Z1353,Z1353⟩,⟨Z2209,Z5425,Z2209,Z2209⟩,⟨Z2999,(R Z6292 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z568,(R (R Z4296 u20 20) u84 84),Z7760,Z568⟩,⟨(R u93 Z1485 93),(R Z5000 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5554,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6634,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z6873 u64 64),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4696,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R Z5136 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z5739,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,Z3830,(R Z7267 u104 104),Z263⟩,⟨Z1193,(R Z4819 u106 106),Z1193,Z1193⟩,⟨(R Z1973 u104 104),(R (R (R Z5353 u20 20) u84 84) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,Z6008,Z2822,Z2822⟩⟩,⟨⟨Z455,Z4106,Z7692,Z455⟩,⟨Z1386,(R (R Z4939 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2237,Z5460,Z2237,Z2237⟩,⟨(R Z3046 u124 124),Z6430,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z593,Z4356,Z7782,Z593⟩,⟨(R u29 Z1502 29),(R Z5022 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),(R Z5596 u126 126),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,Z6679,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R Z7008 u64 64),Z88⟩,⟨(R u29 Z1044 29),(R Z4741 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,(R Z5158 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R (R (R Z5772 u100 100) u106 106) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z3878,(R Z7362 u104 104),Z288⟩,⟨(R u88 (R Z1252 u84 84) 88),Z4840,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z2042,(R (R (R Z5373 u20 20) u84 84) u100 100),Z2042,Z2042⟩,⟨(R (R Z2866 u24 24) u64 64),Z6080,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z497,Z4148,(R Z7722 u64 64),Z497⟩,⟨Z1409,Z4957,Z1409,Z1409⟩,⟨Z2255,(R Z5493 u106 106),Z2255,Z2255⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6538 u104 104),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R Z7806 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z5050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),(R Z5618 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3412,Z6743,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R Z7129 u104 104),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),(R Z4761 u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨Z2705,Z5807,Z2705,Z2705⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z3988 u20 20) u84 84),Z7390,(R u103 Z330 103)⟩,⟨Z1321,(R Z4864 u100 100),Z1321,Z1321⟩,⟨(R u109 Z2128 109),(R (R (R (R Z5401 u20 20) u84 84) u106 106) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6180,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z541,Z4186,(R Z7742 u104 104),Z541⟩,⟨Z1445,Z4978,Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z5527,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3234 u64 64),Z6580,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4550,(R Z7832 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1604 u79 79),(R (R Z5087 u20 20) u84 84),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2510 113),(R Z5652 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,Z6832,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z6858 u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4655 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z5111,Z1729,Z1729⟩,⟨(R u113 Z2549 113),(R (R Z5715 u100 100) u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3774,Z7183,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1172 u24 24),Z4801,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1947,(R (R Z5339 u20 20) u84 84),Z1947,Z1947⟩,⟨(R Z2784 u126 126),Z5935,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4063,Z7594,(R u88 Z385 88)⟩,⟨Z1357,Z4908,Z1357,Z1357⟩,⟨Z2213,Z5434,Z2213,Z2213⟩,⟨(R u60 Z3004 60),(R Z6372 u104 104),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4310 u20 20) u84 84),Z7766,(R u16 Z572 16)⟩,⟨(R u93 Z1489 93),(R Z5005 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z5568 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6651 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R Z6883 u64 64),(R u1 Z44 1)⟩,⟨Z936,(R Z4715 u126 126),Z936,Z936⟩,⟨(R u103 Z1808 103),(R Z5141 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R Z5745 u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z269,Z3858,Z7280,Z269⟩,⟨(R u88 Z1231 88),Z4825,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u103 Z2015 103),(R (R Z5358 u20 20) u84 84),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),Z6024,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z471,(R Z4115 u126 126),Z7702,Z471⟩,⟨Z1391,(R (R Z4943 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2241,(R Z5468 u100 100),Z2241,Z2241⟩,⟨(R Z3050 u124 124),(R Z6502 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z600,(R Z4383 u100 100),Z7789,Z600⟩,⟨(R u29 Z1506 29),(R Z5027 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5602,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3353,(R Z6686 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,(R (R Z7015 u64 64) u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4746,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R Z5163 u126 126),Z1831,Z1831⟩,⟨(R u60 Z2639 60),(R (R Z5781 u100 100) u126 126),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z292,Z3882,(R Z7371 u104 104),Z292⟩,⟨(R u93 Z1281 93),Z4848,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(R (R (R Z5378 u20 20) u84 84) u100 100),Z2046,Z2046⟩,⟨Z2871,Z6128,Z2871,Z2871⟩⟩,⟨⟨(R Z508 u106 106),(R Z4163 u106 106),(R Z7729 u64 64),(R Z508 u106 106)⟩,⟨Z1413,Z4962,Z1413,Z1413⟩,⟨(R u60 Z2259 60),(R Z5504 u126 126),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6548,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z685 16),Z4530,(R (R Z7811 u64 64) u104 104),(R u16 Z685 16)⟩,⟨(R u29 Z1564 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z5632 u106 106),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3456,(R Z6756 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,Z7134,(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),Z4767,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1905 109),(R (R Z5314 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z5813,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z345 103),Z4007,(R Z7493 u104 104),(R u103 Z345 103)⟩,⟨Z1329,Z4872,Z1329,Z1329⟩,⟨Z2150,(R (R (R Z5406 u20 20) u84 84) u126 126),Z2150,Z2150⟩,⟨Z2942,Z6210,Z2942,Z2942⟩⟩,⟨⟨Z548,(R (R Z4256 u20 20) u84 84),(R (R Z7747 u64 64) u104 104),Z548⟩,⟨(R (R Z1463 u84 84) u124 124),Z4982,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5536,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3243,(R Z6600 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z4555 u100 100),Z7840,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1639,Z5091,Z1639,Z1639⟩,⟨(R u113 Z2514 113),Z5659,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,(R Z6840 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,(R (R Z6862 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4671 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z5120 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2553 113),Z5721,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,Z7241,(R u65 Z226 65)⟩,⟨(R u88 Z1178 88),(R Z4806 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,(R (R Z5343 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2789,Z5980,Z2789,Z2789⟩⟩,⟨⟨(R u1 Z408 1),Z4078,Z7613,(R u1 Z408 1)⟩,⟨Z1362,(R Z4914 u106 106),Z1362,Z1362⟩,⟨Z2220,(R Z5441 u126 126),Z2220,Z2220⟩,⟨(R u60 Z3009 60),Z6382,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4320,(R Z7770 u104 104),(R u16 Z577 16)⟩,⟨(R u93 Z1493 93),(R Z5010 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z5579 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z6662,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z6953,(R u65 Z64 65)⟩,⟨Z979,(R Z4731 u126 126),Z979,Z979⟩,⟨Z1819,(R Z5146 u126 126),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z5752 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3864,(R Z7291 u64 64),Z276⟩,⟨(R u88 Z1241 88),Z4829,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2023 103),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2840,Z6034,Z2840,Z2840⟩⟩,⟨⟨Z479,(R (R Z4128 u20 20) u84 84),(R Z7709 u104 104),Z479⟩,⟨Z1395,(R (R Z4948 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u60 Z2245 60),(R Z5474 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),Z6512,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,(R Z4443 u106 106),(R Z7796 u64 64),Z607⟩,⟨(R u29 Z1510 29),(R (R Z5040 u106 106) u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z5607,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,Z6702,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7029,(R u1 Z102 1)⟩,⟨Z1101,(R (R Z4752 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1835,(R (R Z5176 u106 106) u126 126),Z1835,Z1835⟩,⟨(R (R Z2675 u100 100) u124 124),(R Z5796 u106 106),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨Z296,Z3886,Z7378,Z296⟩,⟨(R u93 Z1293 93),Z4854,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,(R (R Z5384 u20 20) u84 84),Z2050,Z2050⟩,⟨(R u88 Z2879 88),Z6150,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z512,Z4171,(R Z7733 u104 104),Z512⟩,⟨(R u60 Z1423 60),Z4967,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z5512,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6560,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4535,Z7818,(R Z718 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5077 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5637 u106 106),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3463,(R Z6763 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3738,Z7142,(R Z162 u20 20)⟩,⟨(R u88 Z1137 88),(R (R Z4787 u20 20) u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1924,(R (R (R Z5320 u20 20) u84 84) u106 106),Z1924,Z1924⟩,⟨Z2748,(R Z5843 u106 106),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z355 16),(R Z4023 u106 106),(R Z7531 u104 104),(R u16 Z355 16)⟩,⟨Z1336,(R Z4885 u106 106),Z1336,Z1336⟩,⟨Z2158,(R (R Z5411 u20 20) u84 84),Z2158,Z2158⟩,⟨(R u60 Z2960 60),(R Z6232 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4270 u20 20) u84 84),Z7752,(R Z560 u79 79)⟩,⟨(R u29 Z1469 29),(R Z4989 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R Z5542 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3258,(R Z6610 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R (R Z4583 u100 100) u126 126),Z7846,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u88 Z1650 88),Z5096,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2518 113),(R Z5671 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z6845,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34042 ok34042)
