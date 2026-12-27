import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s30464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 1108019656671526939) (lf 57349)) (node (lf 101166412513444) (lf 123151745400899) (lf 101166412513444) (lf 101166412513444)) (node (lf 57730333745223) (lf 918821192918990878) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 117661166649416) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476770955) (lf 3441023) (lf 118756785979406) (lf 11476770955)) (node (lf 62126769446957) (lf 139649252196478) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 7895990184446622285868) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132323209264) (lf 1015920) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161436819) (lf 864777994370547742) (lf 1071965570347876400) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 864783497901375516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 105564793733166) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 1153059503249293332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121506572181645) (lf 878307492533633076) (lf 135255500439656) (lf 121506572181645)) (node (lf 8523358271) (lf 963856087936253980) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668568) (lf 7379562420672666271798) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178785) (lf 138005219033136) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 3342681) (lf 108856349163528) (lf 1597575)) (node (lf 8633859947400709554314) (lf 14362894422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996939) (lf 10604216350) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 9371954907919625748556) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 107215269789760) (lf 10066722838) (lf 86321394720901)) (node (lf 1482805) (lf 95667176308782) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 7896071249239915102252) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416484532) (lf 138001057775624) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99516339626117) (lf 13087522846) (lf 1153052355081388080) (lf 99516339626117)) (node (lf 12953526441) (lf 9371720694350722990108) (lf 12953526441) (lf 12953526441)) (node (lf 2056403) (lf 116559910174766) (lf 2056403) (lf 2056403)) (node (lf 14167680482237615964224) (lf 828752501791981604) (lf 14167680482237615964224) (lf 14167680482237615964224))) (node (node (lf 6510092317) (lf 1008906378532118582) (lf 9076897081329353392216) (lf 6510092317)) (node (lf 17114325151) (lf 1008892086760243228) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 117659958689846) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 2056260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 1062958370958917640) (lf 10000375941)) (node (lf 130303739125925) (lf 1597564) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153036) (lf 918839888374759488) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 130307833233580) (lf 1144037459110920270) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1171471) (lf 711654507528044572) (lf 9445624768634053771300) (lf 1171471)) (node (lf 134702591025317) (lf 105562780860480) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 954857686519414828) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 738675560435449868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14429708439) (lf 864785697394393132) (lf 14496235588) (lf 14429708439)) (node (lf 1564843) (lf 810733700068573212) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 7084369478396991160372) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 1130504672680280102) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 105564055928896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 6420241643651337650206) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 112163071557696) (lf 7852564517) (lf 7852564517)) (node (lf 3473719) (lf 13288824902) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 1108016358136594440) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 783713206245113886) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879339913230) (lf 116559507750996) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139654017663206) (lf 139652204838996) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 783705509597364358) (lf 1008913529384468508) (lf 129753513033766) (lf 783705509597364358)) (node (lf 65424633159703) (lf 14362476630) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 1144008871808827436) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852675792889672658419772) (lf 1044920335231418382) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118759605059732) (lf 107213927448620) (lf 134153707094086) (lf 118759605059732)) (node (lf 4094074909) (lf 864776895597117468) (lf 4094074909) (lf 4094074909)) (node (lf 8523603999) (lf 1008905279020580916) (lf 8523603999) (lf 8523603999)) (node (lf 3260687) (lf 1153012774474874918) (lf 3260687) (lf 3260687))) (node (node (lf 10846928735012479320070) (lf 1144024269602144328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 810734801861902366) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 9371909865326282195008) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 16846258284) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3375445) (lf 1153055655428358260) (lf 90119)) (node (lf 127555698237604) (lf 8322138179) (lf 127555698237604) (lf 127555698237604)) (node (lf 48933166948361) (lf 10603839518) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 1144024264971518024) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 3342721) (lf 9445471637450629873684) (lf 7453250302387237781643)) (node (lf 1369155863667154988) (lf 918828891647868972) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 102762974726246480931749908) (lf 810742496161595436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 2056219) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 918841536971112478) (lf 15838576688) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 11275567132) (lf 35737953558581) (lf 35737953558581)) (node (lf 614427) (lf 900815590502498350) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 1130504671606538262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873420) (lf 963869282075697204) (lf 135255768875116) (lf 990895282651873420)) (node (lf 4228243487) (lf 1144000075715428380) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 8265006136212335362102) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 1130512370469748792) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3473755) (lf 129749620228104) (lf 1597587)) (node (lf 24741897609229) (lf 15033172035) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 954857690277511212) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712109) (lf 116555749425230) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 112710479126669) (lf 9664315459) (lf 8707754997987748134934) (lf 112710479126669)) (node (lf 29140480991253) (lf 98965710815284) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 864785694777147436) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 138001997414408) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 94569274638371) (lf 9445624779629170049080) (lf 30238650327059)) (node (lf 499739) (lf 7527055294175667142684) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 117659421818926) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291655872) (lf 11007123492) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 303139) (lf 100063880175670) (lf 9445831974898843418734) (lf 303139)) (node (lf 4362543153) (lf 1144000075715706908) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1008906380411404342) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 138004279394372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3342697) (lf 15838576648) (lf 1105927)) (node (lf 130304812884109) (lf 139648916504700) (lf 130304812884109) (lf 130304812884109)) (node (lf 120960038027404) (lf 954873083440300104) (lf 120960038027404) (lf 120960038027404)) (node (lf 130307430383788) (lf 17046683726) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9961593105863866925062) (lf 878296495806578716) (lf 130852890460196) (lf 9961593105863866925062)) (node (lf 6936804533563976614036) (lf 13422952520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 8265105209906579554348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 137998105083916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 918828887084392492) (lf 16375513156) (lf 100615985488019)) (node (lf 1466523) (lf 98966515908636) (lf 1466523) (lf 1466523)) (node (lf 14832803997) (lf 864790089736650804) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 1130512369261789222) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 8264916051025648255006) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1008911876090347584) (lf 15638241445) (lf 15638241445)) (node (lf 3309881) (lf 1130531063107223622) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 108861046964236) (lf 13356032135)) (node (lf 131403384971407) (lf 900806796556959774) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 123156577517664) (lf 14295916691) (lf 14295916691)) (node (lf 139654017630382) (lf 14362214486) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9731948684) (lf 10940022812) (lf 9076897053841562697766) (lf 9731948684)) (node (lf 101717107859607) (lf 1179772) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 7379517380278345973806) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 747682760227078164) (lf 2089087) (lf 2089087))) (node (node (lf 237595) (lf 918829986596020270) (lf 8707836089169320017990) (lf 237595)) (node (lf 8389107741) (lf 105563585773596) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 116560312827956) (lf 17114587351) (lf 17114587351)) (node (lf 3162391) (lf 16844881968) (lf 3162391) (lf 3162391))) (node (node (lf 96218610196615) (lf 963882476215304259) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 819741998834958366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257863) (lf 9371954901322555981888) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 16846323828) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 9932275720) (lf 1106053)) (node (lf 7181017131) (lf 116555749425219) (lf 7181017131) (lf 7181017131)) (node (lf 14497161414) (lf 954849990743326750) (lf 14497161414) (lf 14497161414)) (node (lf 1049465172316979368) (lf 116561923440716) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797112474035109892) (lf 86871082819614) (lf 9932668948) (lf 9887797112474035109892)) (node (lf 7717969971) (lf 11543904300) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269854716114) (lf 9371756731943835041836) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9224480056519836713138) (lf 137998775795720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626131) (lf 954870333990141982) (lf 17180917808) (lf 99516339626131)) (node (lf 106115288719541) (lf 7527046286976412385308) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 112161863598126) (lf 1810635) (lf 1810635)) (node (lf 70927023841345) (lf 10403102742) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 855771350710796430) (lf 13087703092) (lf 135256305746036) (lf 855771350710796430)) (node (lf 12953575599) (lf 116558702215196) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 7896125297933001785398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 1130531062167699512) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 108856349327368) (lf 1409359877)) (node (lf 59926672416781) (lf 917571) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710789) (lf 1144008874627416108) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1008923970718318670) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 10939924592) (lf 9076897045045469675542) (lf 112711552835717)) (node (lf 64324987297813) (lf 864791193677463606) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 8265060173910305767468) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 138004279394312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777031044682629126) (lf 112161460944931) (lf 9445804923614265196600) (lf 10256777031044682629126)) (node (lf 417835) (lf 8264925057125391384604) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 123156980039726) (lf 8389402717) (lf 8389402717)) (node (lf 3162371) (lf 1044925283906158628) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 918841539252813888) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 774711505488019486) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 12214829110) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 134148203773979) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 17180917768) (lf 4764803079)) (node (lf 1062952877763674252) (lf 810733704497758236) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 129757137707148) (lf 954875282463555660) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826572574767) (lf 963886876812034132) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96216999387275) (lf 878307490923020316) (lf 9003074047650059616292) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 112159850725452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 9371909854331165917228) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 1071941932861472780) (lf 1024123) (lf 1024123))) (node (node (lf 118209782210711) (lf 1008900880973979692) (lf 1062968266563715140) (lf 118209782210711)) (node (lf 2056347) (lf 819740899323330588) (lf 2056347) (lf 2056347)) (node (lf 6510338127) (lf 864790092018352180) (lf 6510338127) (lf 6510338127)) (node (lf 3260681) (lf 1130522264866586662) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 1144019869408149568) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 8264925058224903012382) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1144019866924728384) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1130538759688732742) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188989884648439812) (lf 3416479) (lf 140746884644876) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 10604380190) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1376368) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 139652339056726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187980) (lf 107212853706780) (lf 557104) (lf 1187980)) (node (lf 135801968418983) (lf 6346391615862070296604) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493385) (lf 100067235512366) (lf 123709622493385) (lf 123709622493385)) (node (lf 115457138711704186634616894) (lf 85222083821588) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286299) (lf 95668451278894) (lf 127557845188696) (lf 1286299)) (node (lf 12685058221) (lf 900805695703154716) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 9371909858729212428340) (lf 6510338137) (lf 6510338137)) (node (lf 3391773) (lf 2056240) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 13690830915) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 8265006123018195828766) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 139650862661696) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 1044953871208480856) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 11006148616) (lf 1597573)) (node (lf 15772000427) (lf 116556554731587) (lf 15772000427) (lf 15772000427)) (node (lf 15571026121) (lf 1008893186271871006) (lf 15571026121) (lf 15571026121)) (node (lf 7449976939) (lf 9371909871923351961676) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 107213927612460) (lf 9445795896623801139220) (lf 95117487743115)) (node (lf 12282388627) (lf 918829991159496750) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 100067101294636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329169461) (lf 3221446664) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474325) (lf 1008913529518686238) (lf 1071986461069115440) (lf 14295474325)) (node (lf 12416639145) (lf 8264916049926136627228) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 11677581358) (lf 1827019) (lf 1827019)) (node (lf 70926889525345) (lf 1130538756467507222) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 8191210140077751713934) (lf 900819985864613942) (lf 8781713147352444665944) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 117658213859356) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 954863184077553718) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1153059505665212472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 129749620391944) (lf 4630618117)) (node (lf 90673421184014633310388236) (lf 139648916504688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 98967321706548) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 1144031961552699470) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7527046280383705464964) (lf 1179715) (lf 101166076067876) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 900825488254632000) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 1008900880974069804) (lf 122610110881991) (lf 122610110881991)) (node (lf 13798700558169410289718) (lf 135250333057032) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 972886377069330500) (lf 12282159251)) (node (lf 1548459) (lf 9371729701549977747484) (lf 1548459) (lf 1548459)) (node (lf 6241820701) (lf 1144009971320356910) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1153059504323035172) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 963875879145463872) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 1008898686111711262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 918839882334961728) (lf 7047258149) (lf 7047258149)) (node (lf 3506485) (lf 138005219033156) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 1062977062656868360) (lf 2617434119)) (node (lf 61026184060971) (lf 10470162460) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920488879339946054) (lf 123156577386574) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438094895) (lf 14227996756) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911371) (lf 85767142006812) (lf 1153012772662280230) (lf 96217938911371)) (node (lf 65425170178103) (lf 1179726) (lf 65425170178103) (lf 65425170178103)) (node (lf 48934106603593) (lf 9371954890327439704108) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056427) (lf 828747553117241358) (lf 2056427) (lf 2056427))) (node (node (lf 14564139159) (lf 11544059948) (lf 118760544075846) (lf 14564139159)) (node (lf 4362575917) (lf 100066027552796) (lf 4362575917) (lf 4362575917)) (node (lf 8523604055) (lf 918833285265195060) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 1130534359494672422) (lf 3195149) (lf 3195149))) (node (node (lf 8412526037914533249156) (lf 963880284506996808) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 7527082316872943042590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 954868682440998976) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 16846094424) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006739467) (lf 3539325) (lf 8781397854696597929998) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 109962438246472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 17047027838) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084153393) (lf 1144037459111051360) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10134659219) (lf 774706001822973982) (lf 13288128560) (lf 10134659219)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905638600) (lf 864786791201767470) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358887647) (lf 16845537300) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1286173) (lf 95665833664558) (lf 135254426697816) (lf 1286173)) (node (lf 1564735) (lf 918820093407363100) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 12080513076) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 138004547862576) (lf 3359007) (lf 3359007))) (node (node (lf 101716168335525) (lf 112163273277516) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 109961766567966) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 109958679609416) (lf 1908841) (lf 1908841)) (node (lf 3440973) (lf 1099005862830047336) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 1108019659154571380) (lf 90117)) (node (lf 127554691580068) (lf 7516831811) (lf 127554691580068) (lf 127554691580068)) (node (lf 48933166964745) (lf 112160789856286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621357445551800392) (lf 963880279742267464) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13624254603) (lf 3473791) (lf 130851414065166) (lf 13624254603)) (node (lf 1369129474381430828) (lf 783720902826508332) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632900) (lf 8264925065921484406828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577380161132188991536) (lf 17046683760) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 1153030364848504880) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 900812294920405020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 864786794288775214) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 747682760361295894) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846763051944411276) (lf 918833285130903604) (lf 140753058660456) (lf 846763051944411276)) (node (lf 4228309039) (lf 85769423798300) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652184) (lf 7527136373262611120182) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211553) (lf 101165472186424) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 3359067) (lf 393224) (lf 1204363)) (node (lf 1417261) (lf 117656066375747) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 139648580960286) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 13691125836) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 109960827043907) (lf 1153003976569258006) (lf 95117487743109)) (node (lf 31339638579237) (lf 1144009972528431150) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 8265006130714777223212) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 10402430984) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670533) (lf 86869740642334) (lf 1153055653616320560) (lf 117108525670533)) (node (lf 864792845495992488) (lf 6715398554930970476572) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 954858786836348974) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 90170355908644) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 158333969612828) (lf 12215148598) (lf 9445804950002544263272) (lf 158333969612828)) (node (lf 1581121) (lf 9371954881531346681884) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 963870384137617462) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 118757658394692) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 1071965570347876360) (lf 11074117765)) (node (lf 130303739125901) (lf 17046986878) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 1008911880922333248) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1067481769849749676) (lf 917582) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 43432789794827) (lf 878288799225069596) (lf 118758262374436) (lf 43432789794827)) (node (lf 134702591025301) (lf 12886081600) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 116559775957036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365782) (lf 747682759690207244) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12282159239) (lf 864785690951942188) (lf 15570108484) (lf 12282159239)) (node (lf 1564827) (lf 7896017197248293535772) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 100067638165556) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 91269867536422) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 105560633008192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 6641602572536254922782) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 918839885421969472) (lf 6778560549) (lf 6778560549)) (node (lf 3506487) (lf 16845946950) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3309943) (lf 1153052355081388040) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 810734804009386014) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 14228455508) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 1144030862041382996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206245908618) (lf 85769423708188) (lf 8781713119864653971494) (lf 783713206245908618)) (node (lf 93696104730989123407855654) (lf 15033565280) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346960968) (lf 8264952088618760306734) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852675792889672658288700) (lf 1071941932995690510) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14497022102) (lf 1144008871808360492) (lf 135253218738246) (lf 14497022102)) (node (lf 8389107765) (lf 7822284264148849655836) (lf 8389107765) (lf 8389107765)) (node (lf 15101321431) (lf 98963563331636) (lf 15101321431) (lf 15101321431)) (node (lf 3391763) (lf 1153059504457252902) (lf 3391763) (lf 3391763))) (node (node (lf 10847144907794593103878) (lf 112155421147203) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 98966650126366) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1008911877164236864) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 15972810779) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3391829) (lf 1153059509691744372) (lf 548871)) (node (lf 1400875) (lf 139646433083459) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7896161313535881281566) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 13422788680) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 85771571191836) (lf 9932505108) (lf 1155085)) (node (lf 1466419) (lf 94567664304172) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 8264952087519248678956) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 1269883) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 86866653634590) (lf 15972810800) (lf 10537312403)) (node (lf 171527639580724) (lf 92369446731804) (lf 171527639580724) (lf 171527639580724)) (node (lf 104576584825608356753915930) (lf 109962840309806) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105473) (lf 85222218039318) (lf 2105473) (lf 2105473))) (node (node (lf 1302559) (lf 1008905279020490804) (lf 140753327095916) (lf 1302559)) (node (lf 8523341871) (lf 7896161312436369653788) (lf 8523341871) (lf 8523341871)) (node (lf 827427) (lf 105565330604086) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 16845832248) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 130849266073608) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 15033983072) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1008900885806055468) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 14227767374) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552868493) (lf 116557896908867) (lf 9445624760937472376854) (lf 112711552868493)) (node (lf 64324987412517) (lf 98965711093812) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9371810775139363586092) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260727) (lf 1269768) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327047) (lf 109962437656611) (lf 129754720993336) (lf 30238650327047)) (node (lf 1007677) (lf 783712102304301084) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 963865986091106350) (lf 1810525) (lf 1810525)) (node (lf 141304291655872) (lf 11006861348) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 319523) (lf 1144014369366499382) (lf 9445840982098098176110) (lf 319523)) (node (lf 70922862534705) (lf 10469998620) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 9371954895824997842998) (lf 1990851) (lf 1990851)) (node (lf 3506479) (lf 138004547862596) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 15972810760) (lf 1006706695)) (node (lf 846771849111306380) (lf 139646433460291) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129756131049612) (lf 963880282695057480) (lf 129756131049612) (lf 129756131049612)) (node (lf 1957999) (lf 139646433460302) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 783712101566103580) (lf 134151425392676) (lf 9961593105864873598986)) (node (lf 9002857885867424759972) (lf 954875280852942924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 963864885774172204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 10403020812) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 16509747268) (lf 118208171532435)) (node (lf 2056371) (lf 810733703155580956) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 7822284277342989189172) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 11141341222) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 105564056027200) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 774706004842872862) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 105560633098304) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 1130534361642156102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 145136138895364) (lf 3219847) (lf 127552744914956) (lf 145136138895364)) (node (lf 131404458746023) (lf 86871082909726) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 15033761888) (lf 16309215443) (lf 16309215443)) (node (lf 1144045712696983726) (lf 117656066588758) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731948684) (lf 10469531676) (lf 1062950674377408560) (lf 9731948684)) (node (lf 135802102669479) (lf 17046831230) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 819750794927980590) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975227999) (lf 1130494775867523092) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 253979) (lf 954858784151855150) (lf 8781623065464292442182) (lf 253979)) (node (lf 12953559221) (lf 864776898684125212) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 954862085371232308) (lf 14967038111) (lf 14967038111)) (node (lf 3277079) (lf 108862053597232) (lf 3277079) (lf 3277079))) (node (node (lf 100616656707719) (lf 1008918473160097859) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 100066161770526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 12885819456) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 16509747227) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 10066509832) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 14228414548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15570903238) (lf 117658348077086) (lf 15570903238) (lf 15570903238)) (node (lf 128108541313192) (lf 954875279510765644) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9887797121271134789642) (lf 107212988088350) (lf 108861583835156) (lf 9887797121271134789642)) (node (lf 12282405043) (lf 94567664681004) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 7084369473998944649260) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2007157) (lf 90170355646472) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 963857187447791646) (lf 1044953867785797680) (lf 117108525670547)) (node (lf 12416639157) (lf 774704903049543708) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 954858784151945262) (lf 2056413) (lf 2056413)) (node (lf 70927023743073) (lf 16845553686) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 999886538786652302) (lf 98964368547892) (lf 140753998184566) (lf 999886538786652302)) (node (lf 12953575583) (lf 954848891231698972) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 112162400469046) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 1071957876786708536) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 557064) (lf 2483101701)) (node (lf 59926403915789) (lf 1597552) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1008901985317683246) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 117655261069390) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552966797) (lf 9664593987) (lf 91270471270436) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 918834389206007862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511405016791359471638) (lf 112161729380396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 65427854778423) (lf 130852286480392) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10256777044238822162438) (lf 11275206691) (lf 9076897063737167347768) (lf 10256777044238822162438)) (node (lf 94905178124558540946620442) (lf 783712104586002460) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1008901982364893230) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 1062939682415673380) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 105558351306816) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 864783498035593246) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 139650191573046) (lf 7315726437) (lf 7315726437)) (node (lf 3309873) (lf 134150821412932) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1044953867785797640) (lf 1543626759)) (node (lf 1062952877763625100) (lf 864776900026302492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 13691584588) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 9371909876321398472788) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 87420906365063) (lf 900805692213452828) (lf 9445795905419894161444) (lf 87420906365063)) (node (lf 9002857885867424645268) (lf 1144026465202847820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1008900882047959084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 698139315632504846) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 94568939651116) (lf 1071975465952673860) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 7822239228152575868956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 105565196386356) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 1044926383417786406) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 1144019866924638272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 783713204097630238) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 7896161332227578953792) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 1153030366660919366) (lf 3522875) (lf 3522875)))) (node (node (node (lf 145140366778374) (lf 3441021) (lf 9003074034455920082956) (lf 145140366778374)) (node (lf 1071952929991475342) (lf 1144001176435408926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972369477) (lf 11275305072) (lf 48933972369477) (lf 48933972369477)) (node (lf 70926084186217) (lf 1144031961553010774) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 1144000075715076124) (lf 118753161936944) (lf 1204243)) (node (lf 135801968418967) (lf 6641539521041959993372) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 819750798014988334) (lf 15101272277) (lf 15101272277)) (node (lf 115457138711704186097745982) (lf 137998641954836) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302683) (lf 11678277678) (lf 129756868477016) (lf 1302683)) (node (lf 12685058205) (lf 7822338307344378200092) (lf 12685058205) (lf 12685058205)) (node (lf 8657838169) (lf 123157382692916) (lf 8657838169) (lf 8657838169)) (node (lf 3473693) (lf 127553751547952) (lf 3473693) (lf 3473693))) (node (node (lf 8486285992611741450374) (lf 13691805772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 864777997390446622) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1144019866925105216) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 1071975468972752984) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1153011673150554120) (lf 1138823)) (node (lf 11745452171) (lf 1144030862041055299) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 9371954882630858309662) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1008918474234003532) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 98965710725172) (lf 90170020102166) (lf 112709673787531)) (node (lf 16308953267) (lf 95667175931950) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716052) (lf 7527136367765052981292) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13724904574675183108148) (lf 10402267144) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925125) (lf 107212987826206) (lf 1099008059235991600) (lf 12147925125)) (node (lf 106115288703145) (lf 774704905331245084) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 95665833754670) (lf 2056415) (lf 2056415)) (node (lf 70926889525313) (lf 747687708499165220) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4362330141) (lf 900827140072210486) (lf 9003074076237361938520) (lf 4362330141)) (node (lf 17114325175) (lf 963856090486456348) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 116560447045686) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 108862053597252) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 130849266237448) (lf 2483200005)) (node (lf 90673421238059478307651596) (lf 1015843) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 12080971828) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 123152819290190) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046286980976582794) (lf 1597584) (lf 9445561718239270469668) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 918839886764146752) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 11543363628) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310421719) (lf 138005219033096) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429642899) (lf 783720897659125804) (lf 1044943972181000260) (lf 14429642899)) (node (lf 1548443) (lf 6715425576528734748700) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 11677958190) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 91269867372582) (lf 3293443) (lf 3293443))) (node (node (lf 29140078338053) (lf 1008911880586788928) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 92369580851230) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 7822338327135587500096) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 140746078847003) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 1071986461069115400) (lf 4764917767)) (node (lf 26941189316623) (lf 85771571658780) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322848423038629232654) (lf 1376334) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110621361578709332567834670) (lf 116556554960980) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 96217938911367) (lf 954848888547205148) (lf 11140628518) (lf 96217938911367)) (node (lf 31339772698647) (lf 9664692302) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 11543642156) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 85221681168398) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14564139157) (lf 11543273516) (lf 127556637229126) (lf 14564139157)) (node (lf 4362575901) (lf 819740902410338332) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 112162266251316) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 1130537658029604902) (lf 3244301) (lf 3244301))) (node (node (lf 8412526040113556504708) (lf 13423108168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 810734799580200990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 9371900858127027437632) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 15570526312) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 1152999578522746894) (lf 2885787659)) (node (lf 35737416622125) (lf 112161461502028) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 139649252049020) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323242088) (lf 15033401440) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 878296495940796446) (lf 972886377069330480) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 711654510547943452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 7822284274044454305838) (lf 778333) (lf 778333)) (node (lf 141304358887615) (lf 1044920335634071572) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1946329101) (lf 1144009971319988270) (lf 140751984918616) (lf 1946329101)) (node (lf 4362592311) (lf 112160655638556) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 12080611380) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408159) (lf 130850138996784) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402149) (lf 1144026463994478659) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 7822338308443889827870) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 13422411848) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457357) (lf 1099009161364930670) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 1130538762775740532) (lf 155653)) (node (lf 1044936279962468516) (lf 639043) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259986953) (lf 918821193724297246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551784008) (lf 123158724870216) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11476787339) (lf 3506559) (lf 9076870019049658892302) (lf 11476787339)) (node (lf 1369155862660497452) (lf 810742500590780460) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 102762089264516544363790356) (lf 95669054717996) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 139646433460336) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 900806791725080606) (lf 14496235568) (lf 1220629)) (node (lf 9076653868811560468630) (lf 918826693429919772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 9371810776238875213870) (lf 680011) (lf 680011)) (node (lf 9445881521099733975230) (lf 1130494776001740822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990878240020267148) (lf 98961281540148) (lf 130857722298476) (lf 990878240020267148)) (node (lf 4228309023) (lf 10469621788) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 864791189248278582) (lf 843877) (lf 843877)) (node (lf 3244321) (lf 138001057873976) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 3391835) (lf 118753161773064) (lf 1335435)) (node (lf 26941055131661) (lf 1144031961552699459) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214667) (lf 864785697729937452) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 13691224140) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 112159850332227) (lf 10066886678) (lf 112709673787525)) (node (lf 31339638579221) (lf 864790094165835828) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254295) (lf 864785693971841068) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 16844881928) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957683957892) (lf 107212987924510) (lf 12348588088) (lf 7822230220957683957892)) (node (lf 499763) (lf 7084333436405832597532) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 9371900848231422787630) (lf 2056395) (lf 2056395)) (node (lf 17249059040) (lf 891802896575283236) (lf 17249059040) (lf 17249059040))) (node (node (lf 158336117096476) (lf 12214362166) (lf 9003083094431732973676) (lf 158336117096476)) (node (lf 35738222010417) (lf 10469900316) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 9371909859828724056118) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 138003205521476) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 14496235528) (lf 11074183301)) (node (lf 103915460010125) (lf 17046683715) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601103884) (lf 12886278208) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 130307833036972) (lf 8322416718) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 43433863667727) (lf 107213659275292) (lf 127554355527716) (lf 43433863667727)) (node (lf 103915996881045) (lf 105562780958784) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 954857687324721196) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280365750) (lf 85221546786828) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 14429642887) (lf 878307491996762156) (lf 15838576708) (lf 14429642887)) (node (lf 2056383) (lf 8264952078723155656732) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 819754096549871668) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 137999849914406) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 12886237248) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 7084324430306089467934) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 954868679756595264) (lf 15906709733) (lf 15906709733)) (node (lf 3178809) (lf 1130522267014070342) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3342711) (lf 90169349013516) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 819742003264143390) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 116559507849300) (lf 5839167571) (lf 5839167571)) (node (lf 131407344877742) (lf 123159664394326) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206245908614) (lf 107212853608476) (lf 9003074048749571244070) (lf 783713206245908614)) (node (lf 93696104730989123407855638) (lf 1179760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 98967723868206) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672121417788) (lf 1130534357884059662) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14497022100) (lf 810743594935025710) (lf 140750776959046) (lf 14497022100)) (node (lf 4094009373) (lf 8265006121918684200988) (lf 4094009373) (lf 4094009373)) (node (lf 17114603743) (lf 12080234548) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 138001057775664) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192639614982) (lf 954875276826345539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 47834057990151) (lf 810734802667208734) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 123158187999296) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 15973179502) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3424597) (lf 1153059509825962102) (lf 155659)) (node (lf 3154485291) (lf 139651063988302) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 954849989938020382) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542568) (lf 139651399532616) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42333143932939) (lf 107212853870620) (lf 1062930883168043028) (lf 42333143932939)) (node (lf 3691421747) (lf 954857688666898476) (lf 3691421747) (lf 3691421747)) (node (lf 134705007239381) (lf 98967589650476) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 85221546491912) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925139) (lf 107212987547678) (lf 16375513136) (lf 12147925139)) (node (lf 171528109367350) (lf 1144006674798854172) (lf 171528109367350) (lf 171528109367350)) (node (lf 1827037) (lf 9371846805035894243374) (lf 1827037) (lf 1827037)) (node (lf 70927023841393) (lf 137998776172566) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 2080563215) (lf 12080930868) (lf 135255903092846) (lf 2080563215)) (node (lf 8523341855) (lf 8265096193911231774748) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 9371810780636921724982) (lf 843843) (lf 843843)) (node (lf 3227941) (lf 972878684984377400) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3539291) (lf 140746078683144) (lf 1089541)) (node (lf 59926672416805) (lf 123153624596547) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053954476615417994) (lf 94569275195436) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 116556554731598) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 117657408553027) (lf 129752439291926) (lf 95118293049477)) (node (lf 31339638464533) (lf 12080775220) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 109962706092076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 65428660084791) (lf 2056200) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47832447049751) (lf 109962438402120) (lf 130854232637496) (lf 47832447049751)) (node (lf 516139) (lf 7822203199355556839452) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 9371909855430677545006) (lf 6510321749) (lf 6510321749)) (node (lf 141304291655872) (lf 16845668388) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 352291) (lf 900825483422752832) (lf 352291) (lf 352291)) (node (lf 8657575993) (lf 139648446742556) (lf 8657575993) (lf 8657575993)) (node (lf 1990819) (lf 12214730806) (lf 1990819) (lf 1990819)) (node (lf 3522863) (lf 130852286480452) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 16375513096) (lf 1543577607)) (node (lf 1062952877763674276) (lf 711654512695427100) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 13423149128) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929871) (lf 963886876006727764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961593105864873598982) (lf 810733699330375708) (lf 135250937036836) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 112159850627148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 117659287601196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 16845471756) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 94563235029036) (lf 17180917828) (lf 100615985488007)) (node (lf 1400987) (lf 9371756723147742019612) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 7896071253637961613364) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 16845684774) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 105561438314560) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 94568603549726) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 12885540928) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 1098987171132375110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188989884648439812) (lf 3375485) (lf 129751768203276) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 954849992085504030) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 123156577615968) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 1144031961552912470) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948684) (lf 13087506460) (lf 1153022668266995760) (lf 9731948684)) (node (lf 135802102669463) (lf 139647641436284) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 7896026214343152943150) (lf 15101272279) (lf 15101272279)) (node (lf 69826975227967) (lf 85222083657748) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 221203) (lf 963865983540813870) (lf 9076870049835984470086) (lf 221203)) (node (lf 12953559213) (lf 9371810766343270563868) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 9371900851529957670964) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 138001997414448) (lf 3326231) (lf 3326231))) (node (node (lf 100617059360903) (lf 112161125695564) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 7527136360068471586846) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 105561438683200) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 16846340214) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1062931982679457800) (lf 1204357)) (node (lf 11745468587) (lf 14227767363) (lf 11745468587) (lf 11745468587)) (node (lf 127557845983430) (lf 963857189998084126) (lf 127557845983430) (lf 127557845983430)) (node (lf 128108407095464) (lf 9371900864724097204300) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9887797121271134789636) (lf 94568939913260) (lf 129752305074196) (lf 9887797121271134789636)) (node (lf 12148170899) (lf 1144008873016803372) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 7896026213243641315372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 91269867290632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312389) (lf 963877533244899358) (lf 1062968266563715120) (lf 10537312389)) (node (lf 106115288719529) (lf 7822194192156302082076) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 963865983540903982) (lf 1810587) (lf 1810587)) (node (lf 70927023743041) (lf 1044920335768289302) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 999903581552459926) (lf 1144013269854871604) (lf 8707908156658962727000) (lf 999903581552459926)) (node (lf 17114341567) (lf 9371900838335818137628) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1008906378532208694) (lf 1925349) (lf 1925349)) (node (lf 3260711) (lf 1130534360702631992) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 118753161936904) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 10939760752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 95668786921518) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 14362001486) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6346382602072256233604) (lf 1179683) (lf 11006246948) (lf 6346382602072256233604)) (node (lf 93091568025198314593337364) (lf 100065222443062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038389123694614) (lf 954857684640317484) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390102) (lf 138004682096648) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10256777044239291965446) (lf 1376419) (lf 9445831945212029468728) (lf 10256777044239291965446)) (node (lf 1564861) (lf 95667980976156) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9371954891426951331886) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 1071946881670430756) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 954868679756505152) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 918826693564137502) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1144014369366966326) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 138005084799044) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3408241) (lf 1062968266563715080) (lf 2617368583)) (node (lf 1433647) (lf 900805697045331996) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 112161461338188) (lf 61029271330887) (lf 61029271330887)) (node (lf 61030076637231) (lf 123159530176596) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 96216999387271) (lf 918820090991370268) (lf 9445831934216913190948) (lf 96216999387271)) (node (lf 1499191) (lf 116557896908878) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 123156845821996) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 738675560569667598) (lf 2089211) (lf 2089211))) (node (node (lf 12416376981) (lf 94565516730412) (lf 1099008059235991620) (lf 12416376981)) (node (lf 1548349) (lf 7896026204447548293148) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 864790092823658548) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 1130533259983028262) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 918844280247222339) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 95668115193886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 954868681635692608) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 1153059506604736582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 145140366778372) (lf 3473789) (lf 9445804899425009385484) (lf 145140366778372)) (node (lf 1071961176664260750) (lf 94569275457580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610195) (lf 139649252049008) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695729) (lf 15033303136) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 130849266237488) (lf 1543675923)) (node (lf 105015642742935) (lf 7526983236581629083676) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 9371765740242601426990) (lf 14564368585) (lf 14564368585)) (node (lf 115457101795695841518534718) (lf 891797948303196180) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 11677491246) (lf 130856380121176) (lf 1269907)) (node (lf 12684992669) (lf 7896125283639350624284) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450695256) (lf 1008905280899776564) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3490077) (lf 138004279394352) (lf 3490077) (lf 3490077))) (node (node (lf 8486322021408760414342) (lf 112161125793868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 105563719991326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 112163608428616) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 1153059507812696152) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 11140382728) (lf 1204359)) (node (lf 15772016811) (lf 14362632278) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 10604118046) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 123158993305676) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 105564056191040) (lf 9445471638550141501462) (lf 95118293049483)) (node (lf 16308920467) (lf 95667176210478) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 864785691690139692) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 8254783496) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 14295408773) (lf 10940039198) (lf 1153051255569743920) (lf 14295408773)) (node (lf 12953526453) (lf 94568469331996) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 7896161322331974303790) (lf 1826971) (lf 1826971)) (node (lf 70926889394241) (lf 90170355744804) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6509813789) (lf 918834384642531382) (lf 9076870059731589120088) (lf 6509813789)) (node (lf 12819226783) (lf 9371909845535072895004) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 954863184882860086) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 138001997414468) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 13288128520) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 1335420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249052438445024641036) (lf 12215189558) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307900154029) (lf 15033172046) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 13087408252) (lf 11006410788) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 105562780581952) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 7896161321232462676012) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 140747891277832) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546503) (lf 810742495423397932) (lf 1062958370958917700) (lf 10671546503)) (node (lf 2056381) (lf 7084360458003596869660) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 139649654702126) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 137999849750566) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 1008911876090257472) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922744) (lf 11275583518) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 7896125303430559924288) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 140747891277892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 1099008059235991560) (lf 4765048839)) (node (lf 61026184060967) (lf 1144000076923781148) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920480632667160590) (lf 11275305038) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 140203773485231) (lf 1144030862041284692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6420178585566483398790) (lf 954870333855924252) (lf 108862791794726) (lf 6420178585566483398790)) (node (lf 65424767508519) (lf 139647641436238) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 11543740460) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329366077) (lf 10403037198) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12349259924) (lf 13087637548) (lf 129755660517446) (lf 12349259924)) (node (lf 8389140541) (lf 9371765730346996776988) (lf 8389140541) (lf 8389140541)) (node (lf 8523604047) (lf 918833288352202804) (lf 8523604047) (lf 8523604047)) (node (lf 3162383) (lf 1107976778201088038) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 13422362691) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7896017198347805163550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 8265105220901695832128) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 16846225512) (lf 3522881) (lf 3522881)))) (node (node (node (lf 80396297311661228071944203) (lf 3383707) (lf 8781478919489890746382) (lf 80396297311661228071944203)) (node (lf 62125695688749) (lf 1376400) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 7084333445201925619756) (lf 48933972254741) (lf 48933972254741)) (node (lf 111225898279995991999184944) (lf 139653010145376) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 1044943972181000240) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 86871887822876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 7896071250339426730030) (lf 761931) (lf 761931)) (node (lf 140204310388959) (lf 1071941933398343700) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85837127663780156267462668) (lf 1144021519413788718) (lf 129757942218856) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 918820094212669468) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 139650057355316) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473695) (lf 138004682096688) (lf 3473695) (lf 3473695))) (node (node (lf 128105521160359) (lf 116553870327875) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 7896125284738862252062) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 1144024264971239496) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490125) (lf 1108016360619688046) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3539279) (lf 1153055653616320539) (lf 286725)) (node (lf 127555698237606) (lf 1597518) (lf 127555698237606) (lf 127555698237606)) (node (lf 57730333745221) (lf 963857187447881758) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608430249) (lf 13422690376) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3539327) (lf 90169885884436) (lf 13624270987)) (node (lf 1369155863667154990) (lf 864785696119324716) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974726248130400632852) (lf 9371729710346070769708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913395) (lf 17046683772) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 918821190502998046) (lf 15570108464) (lf 46732801187861)) (node (lf 1515577) (lf 1008898685977493532) (lf 1515577) (lf 1515577)) (node (lf 1007691) (lf 900815588220796974) (lf 1007691) (lf 1007691)) (node (lf 9445881521099197104318) (lf 137998776008726) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 990895282651873428) (lf 954870335466537012) (lf 134156257230956) (lf 990895282651873428)) (node (lf 8523341879) (lf 85770229104668) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 7822284278442500816950) (lf 942181) (lf 942181)) (node (lf 3277089) (lf 891813891691561016) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 3440987) (lf 127550328537096) (lf 1597579)) (node (lf 59926672416811) (lf 15033720928) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 918828893258481708) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 139651667968076) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 112163273441356) (lf 108861718052886) (lf 95118293082253)) (node (lf 64325255864371) (lf 918833289694380084) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 105564659515436) (lf 65426781003847) (lf 65426781003847)) (node (lf 134705476960436) (lf 108862053597192) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 108863999754296) (lf 1237015)) (node (lf 499755) (lf 7379481341585722294300) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 963865985285799982) (lf 1663131) (lf 1663131)) (node (lf 17249059008) (lf 11006148635) (lf 17249059008) (lf 17249059008))) (node (node (lf 158336117375004) (lf 13087719478) (lf 9445831973799331790956) (lf 158336117375004)) (node (lf 4362575929) (lf 85770229383196) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 123157516910646) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 127553751547972) (lf 3408175) (lf 3408175)))) (node (node (node (lf 90169886736517) (lf 3309929) (lf 15570108424) (lf 90169886736517)) (node (lf 130303739076749) (lf 17047249022) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137707210) (lf 918844286421270600) (lf 129757137707210) (lf 129757137707210)) (node (lf 1067481769849749676) (lf 1015886) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9961448981879698046982) (lf 774704902311346204) (lf 129753378816036) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 1144019868133081152) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 9371900847131911159852) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 85221546950668) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429905047) (lf 918828892922937388) (lf 15972810820) (lf 14429905047)) (node (lf 1466539) (lf 810733702350274588) (lf 1466539) (lf 1466539)) (node (lf 14832804045) (lf 7527136372163099492404) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 891803996086911014) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 7527046288075924013086) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 963875879145553984) (lf 16443580645) (lf 16443580645)) (node (lf 3277113) (lf 1044943975603830854) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 9395634188) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 864777999537930270) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 14362673238) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663150) (lf 1008923972597448790) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 783713206178758790) (lf 10469269532) (lf 9445795906519405789222) (lf 783713206178758790)) (node (lf 101717107957911) (lf 9664692336) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 7084369475098456277038) (lf 119311441764553) (lf 119311441764553)) (node (lf 114852565098911132447113276) (lf 738675560972320788) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 864786796906020910) (lf 8560262136579375169606) (lf 1269787)) (node (lf 8389107757) (lf 864776897878818844) (lf 8389107757) (lf 8389107757)) (node (lf 15101321375) (lf 98964368638004) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 10402431024) (lf 3277077) (lf 3277077))) (node (node (lf 100617059377319) (lf 954875284275494988) (lf 100617059377319) (lf 100617059377319)) (node (lf 98530627489893313900199942) (lf 9371756724247253647390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577798375) (lf 1008911877969543232) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 16846274670) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 9395339272) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 1008922871206674499) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906183) (lf 116558836432926) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 13690847308) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217805837) (lf 89620802043934) (lf 1153002877057630228) (lf 42334217805837)) (node (lf 3691405331) (lf 94567664582700) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771093) (lf 810742499248603180) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 85222083428360) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408787) (lf 954849988058832926) (lf 16509747248) (lf 14295408787)) (node (lf 171528109367348) (lf 7084324429206577840156) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810643) (lf 8265060175009817395246) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 891797948437413910) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86441664369572064459407374) (lf 12080144436) (lf 140753461313646) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 954848890426392604) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 109963377180726) (lf 843811) (lf 843811)) (node (lf 3260709) (lf 1044936279022436408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3318163) (lf 12348489736) (lf 872488965)) (node (lf 33538393350157) (lf 1335408) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 94569275293740) (lf 1679437) (lf 1679437)) (node (lf 68727060930661) (lf 1144030862041055310) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112710479093893) (lf 123156242235488) (lf 9445795897723312766998) (lf 112710479093893)) (node (lf 64325255864357) (lf 98965711192116) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 900814491796176940) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975162423) (lf 138003205521416) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10256632915856606773254) (lf 109964250382408) (lf 9445795916415010439224) (lf 10256632915856606773254)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1008901981559586862) (lf 6510321741) (lf 6510321741)) (node (lf 17248813248) (lf 972867689868099620) (lf 17248813248) (lf 17248813248))) (node (node (lf 417827) (lf 918839882200670272) (lf 417827) (lf 417827)) (node (lf 8657575985) (lf 1144000075715805212) (lf 8657575985) (lf 8657575985)) (node (lf 8929278100447367282850) (lf 100063880544310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178801) (lf 138004682096708) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 16509747208) (lf 2617319431)) (node (lf 1062944631225090188) (lf 92369446895644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 109962438082632) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574799) (lf 117661971955796) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365067) (lf 864776894858919964) (lf 140748495257636) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 13691387980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 963864886579478572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 1062934733606715404) (lf 2056315) (lf 2056315))) (node (node (lf 118208171532423) (lf 954857684640227372) (lf 1044953867785797700) (lf 118208171532423)) (node (lf 2056363) (lf 7527091322972686172188) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 8265006135112823734324) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 972868789379727398) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 107215269625920) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 774706005648179230) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 105561438404672) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 1107994370387132486) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1188989884648439812) (lf 3391869) (lf 134149814779916) (lf 1188989884648439812)) (node (lf 855780147877691534) (lf 86871083188254) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 1144037461929738336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 14362312790) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187982) (lf 85770229014556) (lf 108856349327408) (lf 1187982)) (node (lf 100617327796375) (lf 756691609286066204) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 8264961095818015064110) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747998) (lf 81368424079380) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 221195) (lf 1008901980485607470) (lf 9076897071433748742214) (lf 221195)) (node (lf 12953559197) (lf 109961632350236) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 117659824472116) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1269808) (lf 3375389) (lf 3375389))) (node (node (lf 127005875364007) (lf 112163273179212) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 7896071241543333707806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 12885917760) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 17181925504) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1153003976569045000) (lf 1335429)) (node (lf 11611234443) (lf 14228676692) (lf 11611234443) (lf 11611234443)) (node (lf 127557845983430) (lf 123155906297886) (lf 127557845983430) (lf 127557845983430)) (node (lf 1925227) (lf 117661435084876) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 94567664214060) (lf 9003074038853966594068) (lf 86321394720907)) (node (lf 16308936883) (lf 864786795630952494) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 8264961094718503436332) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329415221) (lf 137999849668616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12147990677) (lf 1008893184392585246) (lf 1071975465952673840) (lf 12147990677)) (node (lf 12953526455) (lf 7895981168451274506268) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1008901980485697582) (lf 1827027) (lf 1827027)) (node (lf 70927023611969) (lf 1130534358420930582) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459918) (lf 878307492667850806) (lf 8781695132953935151192) (lf 999903581552459918)) (node (lf 12819292335) (lf 963856089681149980) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 12214452278) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 1130538758749208632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 127550328700936) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 13087244400) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625468997) (lf 954862088324022324) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792233005) (lf 117656066375758) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7526974222789667537028) (lf 1335440) (lf 1153011673150652452) (lf 7526974222789667537028)) (node (lf 93091568025196665124454420) (lf 12214992950) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 963864884029276204) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386390070) (lf 134150821412872) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10671546515) (lf 13087604860) (lf 13288128580) (lf 10671546515)) (node (lf 1548467) (lf 783712105391308828) (lf 1548467) (lf 1548467)) (node (lf 8389369941) (lf 11677859886) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1098968479434702884) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 954870336271843392) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 92369580572702) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 109964048269376) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 135250333057092) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3457393) (lf 1071975465952673800) (lf 4764852231)) (node (lf 26941189349415) (lf 85771571281948) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 1144026466813460556) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291535) (lf 9371954912317672259668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 96217938927759) (lf 918841536836894748) (lf 1062940778772693030) (lf 96217938927759)) (node (lf 65424767508531) (lf 9664593998) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348821) (lf 1008900882853265452) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056435) (lf 747682759824424974) (lf 2056435) (lf 2056435))) (node (node (lf 14563860629) (lf 107213927350316) (lf 1153052355081388100) (lf 14563860629)) (node (lf 4362575925) (lf 8264961085922410414108) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 109963242962996) (lf 6376054863) (lf 6376054863)) (node (lf 3391755) (lf 1071947981182058534) (lf 3391755) (lf 3391755))) (node (node (lf 8412490009117514285188) (lf 963880277192015939) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 7084360459103108497438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 116561118134336) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 14496784472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138699) (lf 3506557) (lf 90169483231246) (lf 1138699)) (node (lf 1071961176664227982) (lf 105564391735360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 1376380) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084186161) (lf 123153624727648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82814444134824463330082835) (lf 107213659291678) (lf 140746078847024) (lf 82814444134824463330082835)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 7527136368864564609070) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 10403086356) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269899) (lf 13087653934) (lf 134154915053656) (lf 1269899)) (node (lf 864795044384964764) (lf 8265060165114212745244) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 9371954894725486215220) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 129752774836272) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707295297670) (lf 112158508154947) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 864777998195752990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 918844283468480584) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 1071984265065775208) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 4563795976) (lf 1335431)) (node (lf 15771984011) (lf 14362001475) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 86869741010974) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 1008918475039309900) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 105562780491840) (lf 91269531746326) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 11678122030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 7822284272944942678060) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706416615604) (lf 16844718088) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14295670933) (lf 10603749406) (lf 1108016358136594480) (lf 14295670933)) (node (lf 12416622761) (lf 774704906136551452) (lf 12416622761) (lf 12416622761)) (node (lf 1728715) (lf 8265096203806836424750) (lf 1728715) (lf 1728715)) (node (lf 70926084087873) (lf 137999715532836) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6510092319) (lf 954863182198366262) (lf 9445804941206451241048) (lf 6510092319)) (node (lf 17114325167) (lf 123155772080156) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 963870383332311094) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 1269828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 972886377069330440) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 1015875) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124496039062568972) (lf 100066833432630) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307833233612) (lf 123153624596558) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7527046286980976582788) (lf 139647641436227) (lf 108862657576996) (lf 7527046286980976582788)) (node (lf 101716973625493) (lf 954868683783176256) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 8265096202707324796972) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 140754333728776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12282224791) (lf 819749694678155308) (lf 1071965570347876420) (lf 12282224791)) (node (lf 1564851) (lf 7527082315773431414812) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1144009971320455214) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 828753601303609382) (lf 3416479) (lf 3416479))) (node (node (lf 10773132750418740527108) (lf 1008913531800387648) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441906360) (lf 92369580949534) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564549) (lf 8265060184905422045248) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 140754333728836) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3162487) (lf 1153051255569743880) (lf 10134610055)) (node (lf 61026184060943) (lf 92369581113374) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339945998) (lf 139649252048974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203773452463) (lf 14228095060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 711647915559436422) (lf 963856087936163868) (lf 118758396592166) (lf 711647915559436422)) (node (lf 65424767508503) (lf 14228258900) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549287205854937160) (lf 139649520484396) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 114852675792889672658419804) (lf 16845488142) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14496743572) (lf 94568939749420) (lf 130855172161606) (lf 14496743572)) (node (lf 4094074925) (lf 7527136358968959959068) (lf 4094074925) (lf 4094074925)) (node (lf 6375989279) (lf 9371864822732938641460) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 1130538757541249062) (lf 3244303) (lf 3244303))) (node (node (lf 30239724199943) (lf 13423370312) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 8264952079822667284510) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 117660629778496) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 15838961772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3408255) (lf 9530015758) (lf 9597722763)) (node (lf 62126769446959) (lf 11275468924) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610133) (lf 7822203208151649861676) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323242032) (lf 1144037459111149664) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12013723795) (lf 819741998096760862) (lf 1062958370958917680) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 711654511353249820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 8265006131814288850990) (lf 761883) (lf 761883)) (node (lf 140204310388927) (lf 1153006726691160084) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386137229) (lf 864790088998453300) (lf 130857453863016) (lf 103914386137229)) (node (lf 4362592287) (lf 954848888547295260) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 1144013269855338548) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 138005084799024) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160357) (lf 117653516173379) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 8265060166213724373022) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 116561655005256) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359055) (lf 1130538762373087342) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p30464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bce1e183eb02624bcc3f7530d8bbe12ac1f5530ba5b20144984c847260f01c4181c82f0ea50c06180833f06054c1634e82970c914c0e0d592f6a6030e548e1486390c61e5c0d585870d6a078c374825501c94bfe430875ea5fb12fc1fa52fb8356078c97cd2b500e14bde2ec805903c94bd61e483eea5e7213c3b542d380c60fca167c2d3066e0b3a978c54125df158c2bd523580d248d2976c1410ad61332975c1190a921252974c4bd07dd4b9e1ae835706b2323a972c5130a1a0e6c38252e38baa16d434385fb107e21a442f86b6a5c306c402181d28d4f1a645c846a18a8213c42bd46498d4e165c35046458c92165432252df90ea1e8642c87a0a5bb15ec2b292db8e4e160296cc5d70c014b5e106826490df099443788710f4d4b5603f80b4a5a71a2434f52d1872e0bea965c5930b2a198a8edc2650da6476a94ec07f0055442e90383530d1a0a7a365c6890d451b1e363859f0d95441e884910b0cda441a2c1c333253a21b2089c113259516062c1850d0b014b3e44387d386661f7c3e942e585ca22043dfc8670f7d4b362f686f70d894b2e2a491ae831305c40c452c98ace15ea963c07f016d4b1603f80dea5871bdc3304217836a085c01552a9a55201ca956c05125594b0616e81e4a57f0e441da52bd8bc64aee1e183e890b7213c42d52b9836617c42d752b783560b8403581e5256b199c3a552b380de1e2e3c592b190d61d32421c8430f6321843d852af8cce20fa3d7c8690f5d4ab61e183e9255701bc954c7eb10d21d2a953c01d0046037a952c483254721cc406c8671019474636891d0a54316bc36b868b0a514a7e2f2860ca53b21f43e5529b86fa0ec294cc35d0dc14a5e29886dea52b0f041ec529390d21faa0e0c1a903811b8636886e0a52309bc33246df8da21b7a947c6d106c61b82946c5e50c154a2e332821506a54a262db84070c014a1e20e852f08794a160a0856b033102fe2b683a10e0d02ee05d8013017d47861cc91e0a507151c22452818daa15a43608704a4f70d9c31b86e489fb20d441b87da832b05cc0ca44458aca49ea21fc43f09fa111293fc52d09ba15d293ec53b0c62474293dc6d50e4649e61ca87069cff1c3473e4de39cfe37a46f1870d1bcd39fe73f8e790e2239da73fc7150e3639fa1dfc7130c9e463a1dec3bf066a0ef239bc00f0e6e1cd293bc621085949ce0339272a4eb472c41852738792131c2f983f68c1f17240fd860ea4e306cc17481fd03e9207e03a84df103e1d42422c6710ba6180a39cc5b903811cce3e287c70e661ce442f884524df1ae42c38600a4db171c306526b85360d4a772c54708991c2636a870890bb213c3e3476590d61d9239ec73d10b93b8e7728ee30a5149a641787e6a4cf21ac3c552658d121b22931c5e924bd498607d8352811305dc044481f909e207a1f8c3c907e1497e1e483f2a4bb17bc2fb8270a4a70f24929525b838e00aa8eec33904e91df63a1877c9007477440152598c36198292bc7ff10d9495636a81f70be217d438452538bee0fca928c1b303ed46de2a291b6a49f0dd40c341238246044c015524d821e0474015524b8b4a1a7a0c3c549030d49262a38492a48f0f241fb52458642482a921c3c9248317dc1fb523182e248c291fc1b30bee07da91ec36f07751d6e430875aa477152408c849aa45f05c491752398f3a1ffe43e87fe8ecf213c3b3484d90c221323ddc6890d391d1e3a387baa46f21ac3f152358bee07d2409c87d102548ce3b888328e871d0c401479f90e21e7a40dc81310fa21b240bc83710351d063a08816a463152c917c36f031148b63f3882f0f2148ae1b69204a373152c8dc52298282058a381c6d50e05002e00580010b6e0f6430092278fc621ac420522582e605dc06f52238c361902910c87b0cfd487e3db886710e5487610a8270a437179c30552198b8e1a7c2cf860a8c2b164c36246138c26164c30a52178b3e169433052158b26165433052138e8a21da908c62724091cfe43786330e7e2154341487b90f621f442948578e86215a8f9c36523e5483e8e5886ca41b1b4c2ae864f0ddd482e1b683b4a4130c841da51c3863a470a903c1b5036e0d4a902c21504a109e60608278a4070ce413851e58da247928f4c37b23d11dc64388770a40347bc1d851ff838a0dc412551fd86ba0d64657419781b6065a8fdc3cb079a14a28fcc4650961473e8e78682a3ef019c1f951f58c6608ea8f9c53f0c661b928f8c21506e20d4a8f7d1cd0fb147b61b991eb822e46ba8f4c28d05c9479e18c8162a3cb14fc37151e3823e05928f0c173027e0652334c5c70c15199e434879281cb199c2ce866881c7038c00d80e4a3bf221c1d887dd8e8e1f723d6c7470f5920e639988390b21476e8ed86f2a3bb216444151db91061ea642c87a8a3b3363c1848d56a3af0e7c1c887268f4b21f43d251d581f200aa8e9c173032d474633f86e5239f21548e6c87110dd1de643e87788eff221441b877ea39721f443d51c9876a0cdc17e474990f6220c3a4874310da200c37291c789fa117a8e2c31b23870dac1da51c1842a46fe1b8824ca37b164441f8869107146ee43d887d0fad46e60b880b3236f0dd40c451b58aa2155460447458e8a1dd28d9ca91011e2b3a0c3c1710232061a8d8c5a50b3a05cc0ca8141027e1b228d7c171030d46b613f86530d01) (ReplayFast.packedGroup 6 0xc2c15082d9078242f216cd0bd006a4c741ed90cb08e21922143c72121860b64859804f00e61d343a9886b105e1f8c3cb87c9050e42e417ac6cb21790a1e143804f03560c2c0f282a10b1a0bd216cc5e903660b6485c81fd074b0bac0fa42d98e42430c16c8001009a01d484d874d098e0be443587e305dd0b6639090c30b8a01cc3a6875510d61f543f1882105b20bbc24e84df08e242f401a931d0f76432a16cc30705f24cdc84d4213878200d41ed407ba18a01ec10990b285af186c3324213a17e4cfc109422fa552128c9a542138bc606ac02883c300de4ab43a687550ea621ac3ea882f10761fcc3cb83eb2672078c12a8213219a1ab42c886170caa4324112c5e50cc9084e2f181ab03c609541e1868480f743142f580810b8a01ec85c812f83fa183203dd0c50bd602042e2807b0822182a03dd0c50bd606cc04090bf00a20f0c2e286271e563c9c99f806f0e9a1d543a9886b0faa20bc3f1879b0fe61ecc09782d503ee095485a90bd07b60f642178535266643342ef82d705b24ab41f5841d0aae129c28588251056208c438883710fa21543e887f508820894141828507560e9433d83330c9a06b403d8212844b08bc1128332a69f4c8c10a91ff0c914cce12a82d51e5a4d3436486c5266612ec1cf90cf0e0e0eac30d82830446190a9a6c5a50c7d04be85f8051267e01bc3a9882f0f9204ba9a1c08b01e14c861d4830c8d0b179c99385a50d0a164432a8665219118a6990863e89c31b2417c909a81034314314872121860204859804f09c242e4039874d10d61f8c9a190bd078200d41ed847d0d96421c86682e12697055484d534984ba42d2365c3c10d954d0e02781ab0e9a1d4c435882f0fc61e5c0f2858d0bc2433485e86cb806a0f6c98e847d0d96432c161908689c34d2439090c3009e01cc3a6886b0fc61d4c41787970f924d0c84d84e105ba433426382ee89c3013c0d581e5134a138418553498e42430c02780730e9a21ac3f18753105e1e5c3e481ab05aa0794185858d09c3178415090cd05eb1b2c85e428785aa0b6c1778135898e426a040c721218617a40d98081217249c40fe909b03ea013416a82eb00e643343aa874b094a1f5443488210ed204d42708317033e3112040d0c7010242d485e803500ea1d343a9886b105e1ecc3f183c1050d0bbe2f486c90d1242f49a290ca81031c8486181b307920b549a1909b05de0bd485e8035010201d4958d2b10fc502067968f29078200d41ed83d908fa01d42388439210e1d4c83280f9105e01043e4802b061602041508353268f05fc09253438e424d0a9a2c03526394d0e18393368d9700d41ed931d08e2432c2e386ca8e4317a41e4840f07e518a686390c5217e18a439053398356178c0f24a3b8bd649c232dc75700f90a1e1d485eb036642d40fb8255050e0a0c31a83d9217918a6028933f00de1d543ea87f307864ce4859865b219a4c3484d86290bd649c485c8051267e01bc3a9882f0f92214616a812f825e0c32314d339216617ac028933f00de1d543ea87f30786196c866930d213649c485c81b303ee095485a8051267e01bc3a9882f0f661d543ea87f30786177c1f587c90e9a21ac41d83a9061a0a1c14186ad0c5218cc51d85908cb7014499f806f0ea620bc3e487550faa21443d9933921661fcc32d82eb21720b5418682eb217204be1d490b480ef04bc007818b00ee030c07390768cb717ac0d981f503ee07f412a90b521724d0486793330cb6176c86486f7242d196e1e183eb093a1b1c37486f721921864337865aa68319dc1d58286a673014499f806f0ea620bc3cb87550faa1fcc1e181ab0bc64ce4866930d03ca426c16e815921714cfe01a90bca673178c0d5805100e61d4c99c882f05aa1e5c0f253398bce4ce2444c1ab05b607944448792a67b096c0f1533387861b24966849d2192176c1f55327878606ac2f181e507d60b5424e86c88e43430c85f80510786431c99990b30bc61c84993909b2677128c954d2a907d54c9e85f933321664c9c17685e700a201cc99cc5e303560f0c3a687550ea621ac3ea882f10761fcc3cb83eb03c6127412a9338a64f42fc8618051219a4aa499a488990d21d2c0394721a17e431c99990b30bc606ac8618051078642e403987550ea61f5441787f311121e5c99a83eb03ca078c866849d05aa095485a825d21924c9c37b86e9219e19dc1d585730e414ce636485a50d0a19942c8861921914cce86190bf036617ac99981fd24e207d484d82eb0946133c63353338bd606cc86190bf00a242e403987550ea61f5441787f30f664cd4866933721360be40fb8255216a0ea4999828701de19bc13690c8a66f049c0b153358786177c25083eaa667104456452f7878606ac84d87930fd64bdc0f1930307d60b5412a90cd093a038c3639331874215b40ca532f908e18022fec5fd0f314cb636386c90bda1112995c82f0f2d4ca62d98600a64f17b436685a50cd54c9612e81e2a6471904990c5a50d394c7e1e08287050619bc11190c70c8219142d2842f0d3a11c41eb531d878216fc23d83daa6370f0432086450b4a10bc34f83d708f6432a268cad915ca193c57544cf899e145c268525380d2494a98cc47d07b54c5e0259076a62b0134989c133000a01c2988c03500e14c0e17093028bfb1f5442485fca61f0fe430085b72179)) (q (ReplayFast.packedGroup 6 0x9ac03190772032019c84d80692166012401090b500e6430c124800105c21d343a990cd10d620bc3f18797003e161417a4073a16a103c2f480730ea620bc3cb801f0bc24ba4866426b80ce01a480c804900c641dc85990b921360b6c85a82498356096c00092b503c10036862800d00ed007e0d5933c801b42fc00690b30bc6406417b83c30092007c02f8159028a050c0aa90772186421c018806d0eaa1f543f98821266a04c41f590cd21921adc36390cb0dee11fc867857309c5007e85f800d2166406417b80492136007c80c90bf0bc60f0c99d90c2831b1fac061c8690e96000200fd33f00e2056c843933f2136178c1e1874d0eaa1d4c43587d5105e1f8c3f98797261a0fac866849d0bce4ce416a926521961a1485e400d85ee012400f806500c242fc84d901920ee030c86181fd0bd603bc0c682d503e2095400685db219209ac2c4418da13641dc0c68f290492433417581f114ca0e740c840c383fa17ac99f815b210e03d403680c3093a12ac86682eb09771b241f3c5970c19090e2e282428263176c22b92ba81871d2c43487690eaa1f543f9874d10d61cd41e183eb02620f9c2c780c3001d0bde85f804905ee019402f90b3203241dc2f1933f25f6096c85a43d98b4a199217bd0bf05ee42e41ec909b0092406425d90b300c21bf684d9077031a3ca485a80ef0752297c53b839303211a162df848107b50f66303909b203242e41e180490022007400d8f290976000485987550ea601840f581e90faa20bc83b90b50fe61ecc98690cd07b2430c25183eb07ce176c86480e505ae1bfc37b86fd218e066486786772682031460e43d9a03200043a788610f0a1d3443587e3216a41dc30390b9267e13bc27a90bd0d921a2434690cb0b7e0f6c1ec8481085e421c077818d0752068c0bc80b7024a4194165808f06d60dc454342f7a03242e485f87ed2136012425d90b30bd60bdc86186110b8e42f434290ca85ef012484d84bb216617ac1e1933f00da1d343aa886b0faa1f8c3f9930d219a18442d88597217a0f6c23882f68977178c44442f7a1363ca40309077031a0bdc25d819317f10bde36484f90d860bdc2b2819517f11fb60b180492172426c80c933f00e21d4c41787970fde42cc030907707861d543ea87f3261a433479487ed01de12ec0c6819314d11fbe16d93388fdb426c794806103d641dc07786c7031a29a42b681928f8b0e548e247af8fd621a440e84de8ebf1e4c43487c50619126e0d99234892f125c287849a80ef01dc80c46b7893a128486685e724c9003602b83c3094606341f592f30fda0034430875f018d03260648655a5fe1fb2326c5490309187630686178b2a19922c5c5e70c1916260938f2920ee06440c68a7089c31ebc3c944c5867209ba261c38f05f60cdc1da42d983560b6209ac2dd05b604d4866448f8bd20f2420792fc85cf0b9c1a942ef87860b84986933900f74cac3f84077a18a01dc03d41f780a24cd203bc58b0b0a20ec03b82ef0b6220ec03b8721218617a40fb8617217200043a9882f0f661f243aa87d510ca1d3443587e3219a42d47968f290c1a42f401a85bf21960bc416a923f04aa123c86783ab05060c3c11182a12635123e01a83c900ea11c43f7881e85e3161c2c286b7061a1ba41d183ab0e4e433a0fbc585107601dc2c581f705df42cc027865483ef42d40008753105e1ecc3a6886b0fc606cc2d8883b00ee1c8486185e907923cb479490bd006a16fc86586890b5e186c30e861f219207dc178923f05de1b1412a84c3098a0e7c98f87070a520e8c3dd85410e5d0bc617882f706a507de2d885890d3e1a741b884710c8a10bc1eb40778b16161485f805100ee17ac2f290b321924cfc0378753105e1e5c9a481e280ef42fc03b805110764cfc03781f72166138485a41f7a17a42d486680510b124cfc03787550faa1fcc986909b24e242e40d98753105e1ecc3a6886b0fc620ec2d885bf2196123c0fb825507524c7c14190c90446488a247d0cd00a2162499f806f0eaa1f543f9930d21361d4c41787c924e2214485c4077a17e01dc861848f217913862c585850ea620bc3cb81e304aa1932247c051006a16fc03784e1219501de02885890b0a4cfc956806f0e9a1d543a9874b10d61f5441788690e6a1fcc3cb876907d6127403b90b3264e1a2424740778b62183499f8077091f432c2df90bc80ef16c42c585890d121b2416a81e705f2426c03b80f5210e123c3dd483ba18e16ec85e44e18d1216242c287550ea61f5441787f30f2e0fac993849d094613848594685809a1a12124c5df04911fbe24e83f68fcf21ac41d85908f37194c741473d836607d2365c73d0fcd1ab6434885e8d0b00d498e8287a56201b2124c0510786128c1f587eb0fde21a4427874b0ed64c4a040c023017901ee862808100f617a414390cd049242e430b90b30356013c2f0865580e61d4c417879703c609542f490b50c9b097416b90c88c2f17140974249850e43340008753105e1e5c12490b3061706ac02782d98bc24b02124c721218600043a9882f0f661d3443587e30bd217147968f2903660b6416a923f03ea095485a90bd078200d41ec931d07b610bc865847100ea433c1d58283263e088c86482438c36190a03ad34f26460924121930523ae0d4a000c073000201d216cc74d0ea621ac41787e30f92) (ReplayFast.packedGroup 6 0x497a399c77506661bfe41b87d08d6f17c433046b58faa1e62048c17b012101d62f680748b0f161c35a44df807a4a24913822e894b0b649578600861b213c3e3830c87df16dc96c43e983660bac2fa81f083eb06cc0fa43db90660bc6438880a845f0f042db931883cb01a492140fd81fa14a2002c005216904d61e083da818716d4300407d8356079203ac6f70d8500362e587ba800b4064006807d026a01d4178909b000a103424e80c3217e1adc11790b3098e433400080050bb21d543a987d5105e2124300884510c64322178c005093a030c85f822f21661adc2068001000a176420687550ea61f5441788490f2e1f2c98187b3219908be002840d036648d41fb82d5045e426c3ea87550eda4c5203ac1352032003403e80050bf2080c002840d0002127406190bf00d200142068f2d1e521d543ea8821109208bc91f82f1219a175430086032652137c2d885b50cf2431c238807485e3127406190bf000a10343aa87d5109217dc37f85850ed21812117c8651092001416a82eb219a17549374135a032003403e849d018642fc002840d0bf242e4104822f2136131c86682f1093642cc09a83e885e3001424e80c3217e42e4117909b098e43342ea840d05aa0bc21f4c5d505e31ccc990422f800a103402682f1093a030c85f8005081a06cc91a800105aa1d4c41787c92641030e002840d0786175c02883ef07d501f60029019001a103411783e90fd61adc061909b07ee42cc03e879310d21d2c3ca8155210d0fde0d987e281871adc002840d094a42cc03e80c30f2501f600285d9079201f43e583f6894b06cc91a82eb219a129463347eb845e0f2400285f9040601a49204795806201c203ad0cb00ea433a1f4c005001a13542fc8419001a406485c80050bf2082411783c9081a312c3ca909b00ce1fac1fa90870bee00c4859804f07d11e561e48005081a129402690cd0be60fd403482f1a1661764444422f800a4064006840d09aa17e485f84170bae01443f687952166080c0d58c4b0946128484d90cd05da08bc843803100e21d543a987d5105e21243cb81e304ba43242f682f08f2b014400285d7081a08bc843803100e20fbc3aa93350faa43344248794845f014400285d70786103411747eda032001400684d50bf2105c206820918991fae80c8005001a1034496892f01f229e407780f100be010494e47cb8bee17bc85990c90dfb06ac99243e98792001403887550ea61f5441788490f2e211403e90c90bde0fd203ec00500d2018c859876b20ed003680c8005001a102c85e400da032430c006807d0dfa0fa484346b7809e1fac0d990b287d3430c3e587ed2136000435b90cd0be60fa43ab93168d6f1d543ea88490d6d0fa62f983e9216606cc17c92348fdb00c402680710eaa1f5442487ed0d6e43323f6c031009a01c41e485f307d242cc03483f68dfb430c37e815b21711ade35b8c4c87d300142ec8753105e1e5c3ab83e88fd7013c02690b321361f8e17492348ed7176400f46fd80fa430c006901902ae426c37e876b0eae1f2e2778c4c8ed701342e885f7111242ca3abc063248d1cd62db85d30ce217fa03ec07d21850fa600f907680fb01f485f43a58b6a4b620fac5f5074901f680c8051000a10142eb83c3001a3c9c1f783eb07d2155c3b5874d0eaa1d4c3a5886b0faa20bc4348735109221943cb87c903ea42cc0d581e3003e097412b90770f9642e40ad8159210e426c97b803101ea03c4007808b084a117c03e880110e21d5a3e5c1ab03c60974864800505b243342f687b38ed2180a0fac0050bae0f0c1f5849d03ea42e40ac909b095643343cac5f505d60bc63b492650bfe16d486541f5836600142eb83c30f2a433498692d9108a426c86480650be20bc416a81f48f2b17d437fc7690dfd1dae002840500011da600286750cf219c486390cf21921d7630d92c28dff180c002400d800a17e4104800d02b2426a039c6db1d01003680c804d000a17e4101800d07f201cc1e480690bee42f401a80710eaa1f5442486b7219a12f41fb46b7800a175498743f38c3618fa039c00d07f2406402680050bf2082410190bf0786175c1f7930d07d6433424e85f505d60fca006d019000a17e4104820300e60b54006804d000a0f0c2eb840507de4c341f590cd093a17d41f9d265219616d40ad908700624c2a1f7c005080a063203bc6750bfd01ce026815b210e00c407a8073217e0f2403485f707ea127403b4073800a101418c8d8e801b494c85f4005a032431403985e9079200341fc83ef000a0fcc00682e1219a1adc861840921791a162f483f924bd123e033848e800b001485a43efa3ee426a002c3f30356013c00290cd0bc2079499f879310d21d2c1f9804f00d5001600683f9218a01cc2f483f3009e06ac099909b0d0a018c83b825b03c21e4c3ca8869109e1d2c3b5800482670f2403384c707e9001600683f3009e431403985e907920fe40358005026612741f746b7a18a01cc2f483c90d6e00321f9d0c500e617a41e4800d07f20fcc85946b787f24ba2342c073001a0fe493190c487e701a41f94073a032003403990be8b1f21ac42545898b7e120434d44e390d21d72270c79310d21d2c03542f789c20a1217ac02301cd09ae2b2857e849321f43e5833280ef04cc035876b109e1d42039c3ff217900368628077001a))) (q (q (ReplayFast.packedGroup 6 0x4df23dcc28d06c61a6408382b50f721edc3a2887302fa1b9c045862704a14e0632c86f2a6ff1ac4734521fa43e0ad29bec6f31006117a9bdc3b5068209329bcc08b02f94dde1ca872307754cb6082849287b34cb42f683d8a6eb18dc5d35373a41e1b8a9b8c7d511094dbe3e68884a6db203424152cfa59e1bd29b5c3e122d94da61c883baa6cf0e4413a448b891614a29b2c55d07c21ac426c846509594d8e2a2892ea6c31ac4378535f8a2e12429aec28d04914d6e1af8535011e4d66083817ca6af035c427535589e615042be535386420ef29a8c723269f0e5491e534da41e1bc2403c0d704e907c62f581f08f5b1eb4403534b902e22129a4c7d510ed4d1e2e781d4a68310b4294533f90ea4cf63fd8440a677029c0c453398496086431f53378b964d3434f41d3808a074a999c1e704dd4cbe2a2922ea65715140c4532980ce0fc2993c38f062e0ee201bc5c3006d4c9603e93238f1600020c0c041024a05c40c08528a643172494651d580be475298fc5e303c51bfe23286fea6374acc01b531980fe03c207dc0fb053d17c603085f085eb017c17a8152a62f09943d48332a62b018c3a95313809e0a1a987c04301e1297e2408a5e9477127416a8a3aa61b1d0c40f483d80c220f2985c5d90c014c1e02092b7024a481c42f530586de0ed297fc04b00d54bf6124879d04754bde2cf83d8a5e700c420490c4a5e30ab40df52e9897e491a96cc79707f24c1a960c5c1056201ac3c581c2a4f3011493c52bd83f6076295dc0ef01754ade0209346a56b01142e782c703b14abe40a84ac8b7316e401b47d1871e470a041c0830fa14336000830321990a163d882848c47188c11044b983f20fda25bc4b9096e14a23b3c76703854aae2179294a5530c0c997529d908e0c0c0005289a61217fa942c5c321894a0609a92950a6a49f623286fd88821fec40f45dd8bba1bf293dc10b005549e60ff85c924ef0afc0ec5265855e4992938c06724c549be2e19294a4cb17040e15255884e1892920c29305fd1d9e3b38108a47f4ad40f152358bd2103c30852278bee07ca8fbc04b255604c283bd077252900de01b822b038101f601e82ad0385016602c82db00f947d64068820a3e7173c0ec4843850a210c30151e98156112a8f2c13b020546de2e481d6a19f0e448e24787a4ce1e1a866c8470c05432e24990c98a2e15ea863c05d0bc61bf2862c47d0269430e90786f2a17f0db41da90bd868209423b3c7670f1d114608b83730a9646ba225c44b0a221142796c03d1e5942e65708ae3216b135c56f45f184da17c4928483d84da20f2859c3170769426e3d083328193015c098825f0191087610e85ae819b489c30140cb819a00240654787908217ea3b0c7870ec1421e2ce863ea0ef489c2fd48598bda2162832d215253d40662f28f2a9e5b11f41eb4f2b8b8a1832794c39b06a53c9e19c8188989717bc9234a79874229a62b691d294cb1a2403a4a5f8b7e04d251dc07d00f60faa497c36f235d24b61c9819090fb152c0c248718b0a4a52435c51f0891181628c857a8c0718142c2860290d3159c0c941998ada0662433c429011121963f585b7007a210491b81348ed701543b548638bb2078a3f5c5b70bfd1ad635a87ea90c3079c331485f812e00aa42cd2170d85215690a928c90a321fc8e687de909f159c8e9484b8bca4962424c54503091ad63f986b503c520f62f881f2907717dc1fa48378bd20fd23a4c6d10e9120d602692b6905f1b4493e40778b6601da252c5d9094920b60d9925490570d9c8fa43a588020e92414c04b0ed5209e027801e85df0174177473987864c320d4c1a90e712096368927a8dcf1b4437341bf835206fa0e1c1a9038505f60b4817c87ab0f041ea43d787820f5a1eec3c107b9208e18491e8831f05ac0c741e1835607821f5c3c307d5078e0d581e2832f0e740cb46f58da61bd2378c6d30de11bbe36986ee8fbf1b448f946e38da21b8a372c6d10dc91bce36986f2845f101c11747778fbe1dda3e6c8370f99201641b88348ffb20dc40247d5906e1ff23aac7d50ea91cee417873a8ff721643fd47b790ce1eda3b1c8710ec51cc6438873081ef21c407b465b90e2196a3fbc8710fed1f3e43e87ce8f7b21f43de4787909e1e1a3c2c8610f091d664358758801f21a40074591907a1642285c82d0a152086413850a903f20a428547cf9046142a3e6c82b0a151d8e412850a86671f3c19947318f9a0cca07bc76301ed003e398800e8e771cec007481d8b964c8a405c5a50c8119360b8864c8263015c09847f18a8a4b223f7c4e525e11fb602e933883ef100c0fb42d387920b4a3f5c05d25791f8e0b992848fa30f2c93b47cb8722482a3e4c6d524f1183e2f5860e8f8f05c48db410382ea040a348c6d70d2108860da82208e031b5438047058daa1c12383c6d50e0d07ce0d981f283e306cc0f8442d879610b20c1c171030506160b8818483b706c40ed41d9836207620eac1b103a9075e0d881d68c4b1b6431243f587920fd214fc1b7053d11be1e6846e83a706c40e9419382e6064a0ccc173033106460b981908f670da48f241338be604ca3ccc06514751e4e1cd9280817f1b5405f477580d248fa3b6c34706820bf226fc1370055094e20384de849f093c19c82528ed319b42fd46ff8a160ccc37f882a845f00f411747538bde) (ReplayFast.packedGroup 6 0x3b8c7608ece9dc708ac1188f3284bf3b8c12f825b1ead3b8e293851d0a2a148c76b825d1dc5513e0bb817301cd51367b78fdf289a08c476552fb82ee05cc073825525f551367ef833b069a09442938515089e4cd40ba8177128e252c015544b88160144954c5d70b6e4aa4037544980a201ba3c3c78703514cd676584391f3d4a262eb92889d8308b476047af89421ebc99a544785820752a22c1e70632081aa21c14b029e00aaa20c5530da605a42998762a5cf0b1c973543f843609d2a1ec3cb088d0e6629793ee82a30e642b58151032950ee2cf85930d4550e620c84110bd2491aa14c399027e0642a12c56b0282064a9e6c45b10331d0c40c43278ad605040ca423f873205340c84239847e0c9c11c53bf89d250c29d8ca53033a299a5fcd143208e0ffc8ad477f8da21c6c9e642e3871a1dfa0d3c1a717f20b8c9d8448786b209ec24353bb86720cd40f493baa5cf173c0ed427783d20802139c277068209ca8fec1190c9911061b98440904b14bc9c78824890f083411d42e3834e0b8c6db43a788ca1f3a171cac917f2069c9df92e71c1a0b8c5fc92e7074e15141bf85650af613cc70591fd284a381a1d3c545284250b41d483ad074e38342b2857b09aa13cc6ab8cad1c02382c7038dff0c6614dc23286990dca21cc43a880d0f42121c08282ad285206129e6d3cd0dc94e5e3609396a86f192489154318232124a3b6c1e70eda09c29a6c4730f9d4b9e2a292e728423802973cbf915924b9c9a68dff023213cca18534da85a355c2b0837f08ca4d3435486b11b1e50dc6fa80a92656382c19b83350e2214dc9f082ff10da049c3bc818f018203aaa1bd42d1aae382c29a85610da605ac38893e110da50dc3e7534da85a355c9a68e0aa86f10746fd534d8e2214dc9a693e0a86b05140b154338b92076aa18d2e702c950be1cf8706a5cf069c5fc92e7277e50b62a291eca85722043785429811602a411f86371be9509e27992dca5cf069c5fc82e3277e36dc703854525ba4b9c18384f31c160dfca12ccad0e360a0431983b10fb2473437285371bfd508e0548184a843158c276857aa83f0e543919410834f069c703541d872209c2a0dc699056950661c89208a82f0dbc85941a7834e2b22a0ac56309da1334287857aa81715841c686b1281550461b5831d07714f9e13e820d0c6a023c11d539da7ce21ca9cdc65125f94e5e0a382fea5fb0e342b086f2834f2fe417181a7273a0dbc9fd8df5195a18d497e8395272e0ed297ece051c161c642aa8e0d0e4a0e349c893691a151d2632787492769110608b8182834f2fe417181a708811eb613287ad08bd11066568b6f1c16110404792fc8883110497ecdf50a865024706870d28221f7a220c6330a7e1b441b2816b25fa355c4ed8dff09e615046fd855f083a11043fa87fb0f9e21d423193f70d26124297ec6330a7e1b441b2816b06d60c74a098d0b0712083413e93f925fa1e8c3d0828b0e8a21d40be93f7020a4e6aa09c3912385276e1b2935b0d321ddc43c93f6834f15bc1d1817906de061c9fd8545265e069c8d7809701421e1408581170e9e37d465686350c8a277c4ed8dff1bea19246ab8e0b00561a64024915520ba0f4c036541190da472c9ec8dfaa81f14ec372540d841a4bf2345c68b08dd4e4613e9390a81704b437a877f8efe063aa04c72304d51e76124879d046d501e2e681d485530aa40be54058882140c2ba5403820a060aa00c1e704e14ffe26a8164a7fb0ce419a833703ce09c437b82fca7f702a491851a381ca468a9fcc20d04fa08ea9fbc6370a761b9a9fad1cb27694fce29d8824a7e31a6490f53ef883a11029f6c31f02c94fae38a83810c9e157491053e98aca1c229f3c80d090d4f960f692d0a7c70e0437853b58aba4ed2859c38f21654f861b186990dc50b8e1718bf8a7bf0c541da53dd838a0a5416453db8a8615ea9e9c0a327a54f662af838d27694f5e0e282c8a7ab194437953d3813200aa99ec08b26794f460e28200a79f146422653cd8f9a21da9e5d2010dc54f2631893c7876247bc37253c5a69210ea9e1c0ab01e14ee620e843aa4f715143e391af0082027493d521f86c6487c37153b780c209d2171c2e315914ece1ba93b285c70b8c9dc8db706ea4eda9e0c0ab08994efe9db8db6a7730b8c9d893b91b6d4ef62348102a777035413753b9a7664ede0cd8b6ea76b193c37953b38a8a4cea9d8ce05033e36da171c36d15920b8c1ca9377076a0eec8e1831706421c2c6c78e0527664e7405393b0a767082c6ab8385051a382c0b586d10a620d8c124886d0dc61a649ce81871bfd4ec60c18251049604549d553af8abe03140c753ad84964eae2e681d8a7530db49bb42e385c638329d3c32102c54e960e282caa7470db49b453a188ce132a171c2e3273a2b249cfc0a701e14e76702819d16dd4e6e34982cca72b029c0c147b98a7e1ee2171c2e3272e0ef2171c2e327294e6620e845ea72b1c2c2b0838d06da381c5b78e0b06d214fc5649397076a1f2c1a08d0b0ca24e529cbc32118994e56379887f239a1b94313863104a202ac6fa539380c200aa9c8c65124410b8e99780a71591095e12b82e2a71f21dc4028574a4434884379538d8ace47829c5d2df046d4b3e36986b1051a4b3a9abc39d26ad4e262f686c2a70f17cc97a5385900611629c1c55d083a)) (q (ReplayFast.packedGroup 6 0x44342800f801e1d747ed400f90523dcc7d3803512323d4c3658fc7001e178c027806f1d7229943a5400f905224647a9804f001e3e9c01a8fdf1f9e01bc798874d0b9a0fa412381db246e081c15f82c11df6297c7fc46cb905224647a9804f001e3dcc7d380351fbe05c40bb86cb0022018c7e78ee100de3cc43a6874b048e48dc33380bd003e10bc43846cb879220a4007817502ee1b2c79881b1008600aa365c00f123220a47a98f73009e3e9c01a806f0e96199c2ee8ff70bde1d34933923702e206e42e18fcf040604d40e180411df643140838ff10d962c0a48cc829001e3e9c48c83c90b1a01040218efb1e62170c9928f3b1f1e013478a815900023fc43a6923725e53cee414800f1f4e24641e4858d00863cc42e180411df600d4037874d246e499c09a8a5f038611c479d8ff89f9f3e9c788c5c3006a05c40bb806f03c61d341119237255602f2414c8291dc700d47cf48299f3e24647718f110092018c7b788291e953c467718f4b009e3dbc2ec92fb10533b7497c88289dc724641e4858d001e010c94e806902e200043a6923724ce3c447e78ee3000a06a411192ba9f9f3f9439a8f6e9e770a843244f11885e23847cf4ed580224892765c22301793ae60278011005a4bea48cc173045d0fbe004834d068601841388eb8801f003c7e0800900923f6c2028ecb005e01bc181884707de3e7a470c5b7252904c676a81311e6901e622b92ac801f0024034806300ce01247b78edd1e223b2c7a5802f00f2096c007874b28a9234603380631dba3c447658f4b000200bc03c825b1f9d03260648f3a87d3010c46841f5869a0d0c1f493b703e91b2e27792468b131b2c2c448d18b9a091c0eb4225844a066c0cf88e0844b089446849039206230c0d089189ffb05d40bb85a70b5200aa7fdc5ed0cc93f5e95887948ecf170415887669f9f003c3a548358bc220d27e6c34d067605c40bb80b70176010c126458d82ea05dc0d980690055078e2e1803f25660702007c1ab09c6199c0f181e1018e1634094800e9eef00440734f1d9d8208cc78e4bed833a2fb27b5c06101cd2c1e6218b0703362ee27b3cae315d61c5c5614ec79ede3f942ee8f4a9d8714fc1b486e49d7305cc753c0f101c53a8e034922694f746cc52c42f784ba0bdc2ee49bf833629622c3c47b142d0a16142878c844b06744df41618c360892076ca4f14f6023c53a400d869a0d0c75140099ede0d341a1817702e605847e080091fca00341388f4b01ce09740768edd08ae2a6a006ceab02c23f040288e951ede3b2c00680050b0e0ffc7cf4587a636170c7cf400d801a3f6c2f58009069a0d0c0fd81f30b0e09d2004cea70012186c00681611fb617943328eab1f82014474a834d06863ae413793351e953ae6004800d1fb61d6e1a6833b0eb6092c0fd90189d4f00347ed800907f23a9a75bc5c507e53ace18f82009d4f17149464161801a05847ed43f783fa40620b0c0090b8a3a9c28e852302c207f41fb923503ea1334a1c88368a4f3f5c2048f9e82c3498c20785270a2a11240bb817507923a9c0d9802b00123acc0fd8045093605849214eb3869a0cec125864482c3051c0b04ea79d563b2c75386851d65138602784e10bb93ace7b78ea7001217141e48527069a05d419d851502ee1124759861b0c86092c0d8802b038e4062759c02f1e96013c037874b0cce17747f24ea7801a3f6a064cec31eae3d1c0648ed69d4709c4a274e95805e00d4763412f8bd604ba747cca3161e06745e24ac19d1e3a54543827d15813a5613d827f151d3a3e5418e8f15393a4e92586409d1f0a0454b4e8d808a4b9a532c667104e3b823f5c1fb0c190036006875d9d56102c7cf42c78e9a01aa006cecb0bf205cc006822f8826069a006c5270a2a08bc22480090b9a0fcc7b78eab001a3f5c7f28f9f0ce20b1a117cf6f1d5608bc00242c7a53a1cd43f585d10baa0b1c7fe45b9a6121faa2c3c0f12449032603c845701910e962f6875c858f12f4923400d801a3a8c7b78009253a180c42286791f5a3ef430d80010e964a4c35682c71f3617bc923875d0cc212747db86e90baa161c3f242c78bae07dc1d280371f6e3ecc24e8a64845f4c8c2dc400d9ede0034004403780a20faa006c5b702ea05c4006860104a62104423923724ce0c0c0008e8d1d1e00e401b8135263a3a4c2388eb7008a0b1c092400d8ba2174c2ea800d0e9a210475980010c06186c75c867925863af2006c5d90bae05d40bb923724ce08bc0068603108e0c0c0008e8d1d4e3a54747803703663a4c02283c900553ace0008eb2801b17542e985d10b6e19e40068eb31d721d7475e400d806a4d1494a8135085e11c40068ffb20061d74804400d8b9600341f98ffc9ddb186c95c4e9b9f9e00347e647e58baa18023c5c1cf04951d6e2e285270a2a186c2248642889b35ec3888d7c801311340048f6681231e2c0354009889a3b147bb944d0b7610e4a2882331e3a01147768e9b005a00241fc840b07fe3dac7b94009a52a1f943f4875b0eaa01b40048090a8a31454293844f089a3b147bb843928a13dae9318f6a889b11347ef5455809a01aaa29c3f9000111362268ecaa66b178c97d528980a219d42d984052511113699a85270a2a1134118945186760d3412880f115113cce028806a9dc705dc0b9826d01cd3b3e02785dc9d83) (ReplayFast.packedGroup 6 0x3cb60428ee69e4b1a741664111822204840154f238a8e111a790c37d06fe2f4278dd44303293c562148ee694d320b40308a688c2f164c30b421d868e0ce41a6821c9e2303640154691821a00aa14bc2970d2116262c4883a9e1f18cc6584f0b8a7614fc5bb4f03852a00aa763c5471d8e124277ec08700fe112277dc2711dea09d210ed207043a0d4a77bc043236d3bd6030873c9de30a5c1a94ee98b2e164c3644edd86e23b72773c19523a6017c0704ee3810a0882770c4f5092d3b7612682b985720d4a76dc71b1ce93b662b683a10e113b5e32f85ae9da7086492a4ed189ea50c2765c7a1090d3b1e28f84469d7318c4a074eab8faa1e8a74dc21504993a561c593909d1700ec960475b8e421d6a581c38b27a9142e2a7850a8487174c12145c18b6a1f920f1c5c103c501f603e8fda94cb0e6c9cb4a5f88ce4efa48cc371274905b601d92f0803f015400f40f782da03da32dc16f0cb51ad62b086b48c530e1c31448d1807e49ba444c05d263d21c62e7944690c714dc9f0484f88124d1241dc03d14bd20a61b393f6904f0dd499d47398b924af202dc05b0e7120761c9884e8f2b4804947419782e6065a3b4c36f030d0ca62e683288ebb01a441d475b8ada02fc22a91e10bda1b22390c393064d1b2e2b384f30af91ad61c686f08d0b079c96846298ab24d822c6c37524f5161605384408a4f02a48fe4523866a093228ec373030d142e26b91f888af0e5c99944558ada0e84382440f883a14d428543ef868e0cdc0e2824c87af09c413a807f27250cae2a5818883330e840cc43298086091c0ed42d9806a512a141c32b0652207a0bfc55708ca4f342574081808205fc04092b684bf013c43142438b661da20fac5cb0c51078e15881c282cf017c0a9413180be039a064c19b1b7d02c619082008097170c025407d9f820ff47cf407980ba149a025c03f00f9003e01f85c303810036755804b0486012c1fc83c9001a16347b7834d02ea0d0c0bb800f00c64c547a58fe5005609c412e8972801f3f7c1e4800d0b1a003c1a6834304de097c77183c9001a16347b78f4b09c23f92025c04b01623f7c00780c900f207d4792800d1f3605cc2e18f11009a3c3c3cc8f87034e4c9420881571de901e6058804b019200347ef800f02e205dc7a3804f00f20fa41238f9b03fe02f401a8f87085e01bc3a6874b246e199c1eb929505b211c42df8e9a80f3012c0588f47009e03240068f251e223e6a025c0c9001a0f242c68283009604c47cf83c90b1a05dc0ba802b036201e40b8803500de1d3491b92fb0b0a4a5421780bd0446078c002407980f23d0a098c04f1e95012e1e4800d0b1a04c4027804b1dad04c61a183c9001a16341a6826f05063ff400785e90cca059a03cc17102ee3c6c098807903c50a0e0078fdf079200342c6834d06860124031826f02ce097e2f482d682cf3e7c763803525f104c678d8f4300660a1c93740c981623dbc0068009009200847e0858d11a102c60588e95016200cc01a8f231fbe003c0588031006a01441ef817307d207d40ff8ef11e863e0c2f188891e16069c0ab841081630324058800f02623f7c0fa808b00a201bc3a592930e9a48dc0b38fe51d163e7c00285db24de170c95683eb083a115494041f583f60fa2098c40f1e9503260588fdf001e171430d86410446091c002805103c63e7a058c0091fbe003c05880c900be01842e285e50c360144037874f0f621d2c94986671ede0d3419d86410446092c332866104aa0a0c98f8f030e723d7437b90191ec207fc1d58f3e8193179430d834d06861d6c94840b180a201bc3a592930cce3dbc7ef800f0b8a0fbc05885eb019216142ed8ed126361fac09840c9a55a3f9422b8edc81630f7c064825f263d01f694a922d038101e62178eca801b3dbc008800900860104016800f069a0d0c0fa800d0bd601e412180b104ea07cc0fe851d00a2148c34286b500e201f43a5929302611ad67d691f71db51a160088009008200b477e91f71da5148e7c991f71db101f6959807c8a3b3e6c77a8f2507ee3e1a058c0110012489405180a50c8a3f7a03cc00f0022002428e8fde801b148c0fa801100123f7c00785c5016200447a18f4707fe00b47ab800d0bb601e476b452383ea00440048fdf001e171412180b10a45149e2f186b48a4700b4207c04f03ba01bc3a586671d8d090e7cf83ff1f8107d60088009001e07d4390804f0bd2010c020802d002e004400c8fdf0b8a149c20785231dce01bc0f1874d0e96088c91b866724de177421782431df9148e293804f008600b47ef87950e9a1d2c91b86670bba148c97992951e5e3fcc21781e30446090a291c0431fbe170c79a851d8b8a02c630d863f01621902207c527009e3f7c7788f230f2a1384960874b1f5a3ecc333861b0b5e1a247db85e1104e4bec76d41f5801e004400480430d0a103c365802d0eba07d428e80010e9a48dc93385231f064a14790452380220024020804306760d2416485230a2a124c0168fdf103a3c8c52f8f2d1e6e10bc99b481d9fbe01f49789265044620747d9451d9f463cbc7c683f78b864c9203ec5c300f907d629180111fbe14740fe879907ee07d426692428ebb004400480411ded1b2e0088720881f1a1400780110012010c020802d02e63d0c7748f1b0b8600043a69237218a3d3c20781a68d0b)))) (q (q (q (ReplayFast.packedGroup 6 0x135c6954625843e189281fc7d9076140d689c9035207e414aa4ac33f066a0b2aa48c1b12921524e1b48ca8a2cf102c8a0514f879a16ac2d086c509a544e689c914f07fe459aa48c1b5049940fe1fe903ea2731014205913888db1734323429588da0a52a47c52f0a5a2b2aa46c22d045641b2a45c6b11bbd5226299852f0a5a2dcaa43cc0f09ae304a4f3c52f0a5a279aa42ce7109ae3982a41c31f23cb047ca074bed83622fb2052c0a500550a5614a91e4a90306740cf8b6895732fd40d08afc891b14c42978ad0891712342454a559572068452a4a7794ee0684527547f9db20e8409981948d7b1af40cf81a115dd2ece29885330a5a2e4a35ec6bd17651a46020869097db06cc1004b01817a03c257acaf517da2d7a57ac19f03422bd235ec19d16010a6e1cd86bd053551f608d8046857b0d6c1ac835d163d0ae615e82b89e531b541498f28a8e7057c15f8162a76351cc6ef4a4da76206840cf8a4ca40f2a6413d8a889e070dcc0b892071e060d4a85cc56f217151ee2cf85930d393f3e0d881b71f9d51e60e28eb2865702a41954fcf8b5a166c7e754779bae13746db54758aaa209274ec90911f64fcc4924e999d3a3a641244e138a6214bc2968e12a8e7135c6eb524b8a1e040a792d24b1e4951c62a78824a8df153c256546d8b561684364546b8a92209aa34c01d00220492a33c55b025a063a351c5ab0b321a8a33ec67d11054eae1288045275508e631a808f04715196581920f1d71518e90786e4a8c30a34a0d545f8b8a488aa2ec65f0d91516e2e7869e94bf152452f54598a920622a2bc31506360a7a352c5cf0d49059e179835281bb03740b35455815a04540c142f385e65152311c0130c45037e009801101bd0376011801d01b950be2b4942ea8ab03fc3465451863e513e0e582008d1b1a3414f535986c214e49ac4af982d205ac57c544d88ca1d8aa25c0c1285133be2a5811519dd4d8609c9360a3bf477c314534786ba0c244319335a3de4a6a991c20d26694ace18b83bc9e3704b417243318ad63c6a11ac169066208d40be46f5870e1bd20e9d347280e4b840e992b284530d7c11482af05464c8a15ac3570569511e022824a99df02bc0c24ce399c60c24677543186ba1b92813d025204e100481052a18be64a8278ac5191e29506e106835f0e611b9e1b186e69e1f1a6489a46e1a39a1b84155c79f0e620aac11b4e7789fe1b9270dd2230c364e92669ccd31c3e335c31a8e7699a7334c3188f0e99a7386c669540f89ea05929fbc24b0c364fd62e6863ea7cb0e0c9ae53819bca4e046d3429b85360bf2159c28d05654f860f3839724394f7e19386c6853b1b5c14e8352a7ab168c2d48660a79f008c00a80b6a79b1c949d153bf871e4f7a37ac5590de94ede1b18eb89c771a5c3f342a59c760a9469a4e3b9c7634bc68bc64f1a2d38ee3288e3aa74b164c3315209872648229cbc29905fd4e4e1c9939186da0eea9c0c3091ae536ae1bd83811b55426e34486c49f370e6c7cd4e798bd216ba152cfad1cf108d615682a5213608d2198c35f06614df61848daaa6c30a64342534586a602161348084a6770c541de5335870619442ac92ce86631dbc3b982490f420cc41518234a66704fc2615325817e11548d88ffa85cb0e1c35882e50c514c8e3e988790dc13a4e2e58e92a63f0854902824d0086099e2e481d884c7099c1968262a637171c306859f0d3d4c262e4824ea5f7041ca0d4ef58bd63bd2978c53f020e4fc2973c137053d4b0e1c883b6a3e70944126804323e54b066d38e7d0d62399295ec15302b94aee1c093b49daf197476b423b86b208ea95cc27504e2018496252b78036004405c40b5804e006405a52b38a8e113c28f8498a5630dac95f4e1b8c6e386a433c21b013e219a955c5a50b3a1b2294fc5cb0c814a4ea1787030ad217d43645291836a06cc138467d90ae19f2947d2df0dc14a162b48708a5034b7c11e527b8b9a190237ac6b10de9139e23384e724df151c24852638b8a18340a6c59d0c8105260a6814900553bc636b8ef09db73b6c6f2525587423cda311c01101c102160428622a4970b242e782cc8a0b1fdc178843d0a0a120a921c36704764b7c37352358b9a488a7c9c11b1f2548b61068234a44f117c28284b084cb0e2c3288264a44b1b2476c51f98726474a8fbc39323853f062f28fc0a3e311b426551eb8aba4df28dbc14327c946ce2d085a70cc144561c983b887cf179c1f386c4a18b146404e8088a0071c941de4ffd870e4fd27fcc3fd20793fde32c91aa9fe7065402f91d29fe30dc409080ad03053f964368fdba39618a27e7c69d05953f1e94f860d1f83179c3844fb78bce1b127d9c46f0a5112ee2f384ba9c77196471d4fad8ca6390215dc2bb06a53cbe2b68f2e9f4f445c889866d22293e8e2ac8b029db73b6c73d4a698ada0e845344f9f86ba1b8a7cdc6c10e113e4e0e582ce9f1f192c3548ed89f1b15749c04f8782b206527c1c14507da133a7b9c3cf087d3dbe20e83e102fd065e1b8839d088247ac04e80ad0a1a144c0cb8f4f00553d8628693ce89bf04f426f4f5d8c66083411b4f57826e4ef27a9c4e908ce4baa7a7c175052a47c27a5c4ef02c53d1e26a81629e23036c7884f438e164fca79fc1b905913cee3d087729e6f474c03f8ee69e6b01940f94f318ada4782797c35323a6) (ReplayFast.packedGroup 6 0x1c60d88079005e17342fb8ead03f601c47ba8f79219a1b6436a866d0cc23df2038c07903f63ab40d8802f0b9a3f747f086752199016e29092e9083204cc1fa92ed034d00be36c86d70792525a000cead00f207ec7ee80c300f207e4000802f1efe101402885b90cf22764805402f80a21b5c2e78ebf0e9a48dc34e847105ed000620285d7031a00dc24e80c31f6a173c03c8f69080a175c028805b1e1a03347dc81f71f4a0004764802f108e0c0c038803102ae3bca017c6d900ee0edc7d54001880a1b5c36a802f00024a241818fab108e21147d791b31dd9033636b86d50bea0be4366405b893a1b5c36a805b019a3ee2061c4050bae4a7406140cd8bea1b0a03cc2c105de3a5c7a280791e7a033416c8f48819b102c0668f5106163d6c1298f5f0b82210491b883b02b63baa129c6d70daa1302066c3c908161b6429283510a36144c0d882531ebe4a842e685cf1eaa3d6c33a80cd109d094e20585b7006a1b5c2ea87e504a621047759237057e0bdc98e84710d4a3d6a160c2c11d5913062f984bd897a1b0a1dbc24724f50bde2db840b04250b06160879706060bbc17b840b1f410bde17b8fa08583013c17782c107f210147b8876b0bba3f9c7e193151dbd0b0603c86d705820bbc260884706060bdc027807905de0edc42383030bba097c12a85b526063c340aa806f00623bca300c6d90daa19aa2dacfaf0db21b54a648fb8898316d498543b78bb2013c7b485b70c02211c1818ebe86171b5c160c2c128b50bde01a94ba85df01e40ff8fdc80f719bc17b4079840e01e4177833d0a360d141a585210362172473c807b0bce181c17e830b0fda13244ec83b709821b5c19e834b09d2055c79247ed93b21b546c78e0b1c1a381c700870d0d624032260d1d91b6d0c2e0d885c91cf20d2c1a282fd067a265c7e289d9076e266c7578fd480f706c42e48e79147601e417786d90dae0d141a585af00f63e747a4803506163a9426082fd13c23f42260c6d70daa3d62185c6d70daa130418542e38ac20b8a185cf49009e3f4497c830a80f701ec1ff87ed12fa0d2c1a282fd13c21b545238a4114661c344ec8f6292fb0d3c1a286d51f023d7c78c827112fa3ffa3f6c6d70daa130636181470d8901ee36b86d51e8a178c7588fb90d861b1424e84c105aa3a943f6807b006d3ac67848f4494773c1403c82ef03623ac42e48a3b1d2e3a7c1a783450696179c2f282fd1d7609c4a688eb4947739e47548e970db21b5c36a85af1e823aec51d8ea51eb313043614a3b8bc6017436b86d50d8628ec3624f419d2e3c261a2834b0d520b7417e89a69cf31b6436b83c91cf13a8636b869c8bfb17f41854d0d8bd2081a03ccf85040e3a847848f8907fe3d041a783450daa06c42e48f651eb2181c2f282711f2a097403c8d099a1a193c6844f599eca3d0436c834f0dae0d1436a85af1e3209c47ca897d84ba25f403c4f198daa46ca4bec97d0c9e28ca784c6d90dae06c41e48f051f22172473c4f058bf2081a75fc40b262112ae2058f9c85df0d2c1a282fb069e146c29082071f6e0bbc2f285e904e2134c2558f971ebe3e0478c8fff05b6533a255c34506960bec75f84ab069e0d141388f6d1e9253447e544ab869e0d1413886d51e123c147ac82df095633c46d286511b3d3c2616e8f091e2e33c412e8f069e130b742558da09d7f0d3c1a2827106960bec7b28f411e123e247ca82e10956534a4cdc2dd13353abe7df83ff1d7d266e36a8d8b1b621c446d942ef83620d2c1a282fb040e17247db86d90dae16bc1e4834b068a0bec177899b132e3abc7e2cebb1fa20ffc7dc4eaf934e0b741708f08932f3a5c7a483ff1e890bbe1e4834b068a0bec19e83f905de27641db8eaf1ec63cf47828f5f07560b7c4cb4eaf9fda278616e89a693b30cf41a286d5076a1c9a177cf411e123e241778f969337146c29083c909a60d2c1a282fb0daa266c4ec89e10d623e5c7af82db1e313a967528eaf1f8a0ffc7d24ea5a9aa3a942018f9ca9ab0fec2048ea89f6f1b5c36a8fb6a9a7097467649bf937e2b0a25fc4bf2651534616e94cf84ba33c2a66cfc307fa3e82335c5ef0cd5532e2c986c2a99317b4335407984ba01e27d4cfc91f520ffc75845b58b6e16d47da54c7845a0702a08c01b08594f8ea08812495cf1c5c9f14acda98e2b9c31b8acca98f18d43198ad0a98b0dbc0c1486b8a8e21ac24c54c3832a069aa60c567072606522dcc0350bae16e2a5fd05122f6100c8b254bd806601baa5dc04f00dd52e69ab8664a8b30dbca2c54b78a3e144424854b58156093aa59c635185d0cc61c983308f2b0d5c14086330f2952c68e183bd072a1c92a57c36d216552b61ce856d14f2065409b8f10a95714cc52c54a985020ec2a53c309076152962f492f4a73b218c34c939ca9470e340c75333862e4cca768c5491da151f61ad947ca8cf0e14a33536186324d827c9c31f1f2544561b791149eaf043c7ab4f0b8a623c2a7c6c38b1f191b2e2a086ca83c700ec0f154a1869a0034313833b04a14a4601980048e931c343a443d7a5220f5a3bfc35d0efd4b3e1c392ce99cf0e1c673429d82ea0a72a4cc4bf293133d61c0837d06f633d2a4fc3670dc5524e166833505fd51f61b29492839f073ca3e549d8036004405e4295821a0a52a4dc1a117e9526603383f4a92f17dc2d750539a46)) (q (ReplayFast.packedGroup 6 0x1994375c0d714f11b762978555033e15d441289b7106625148e6858510c62602367c9b1033e2422366c925033e273a35ec91b033a239235cc5330a5a2372356c3c90d5a2fe41fe86b7880a40ca356c3c9226e0b748ad46a587c2116234bc19f112519e60cf89208ce70684476466d88aa17de8f085f68cd7039c077463b87c20f3c89b462d8aa2155448642ed873615b40ca845505da0ef2315c5990b561a7c28e869c8c0f107499f430b8b4e16842b683a114f247840ca80d70cca0c2a301c3c90ad605040a8914e8c030a7c9a245ff8796152c2fec0a9089117ee2a4849885ef0dac17b45f78b4216ac36486c50beb0e8419344d382b2134a2c3c54b28450fbe18e83bc87730d749e543b786c64804431434987de246217bc29306220b32168c1d705a247ec7de83c91fa60cec0b8834302e60bdc1a4815b1d7a0ee41ff805309ee069a1a4cfbd067605c41a48173079a0b3477f8499063a120446e89b70336244217bc2d123f63ef41e683b71dfe126417b43b79f7a0f247e98171068600a400c8157024a3af427a83ff29850b461a5833d0002161c16582d100023ce47df83cd1e0212641db42d180023ce40ad8f99055e2642165c2d102b60b2a2c3cfbf079a12442c38ff48baf0f2c1e69009201614a22e7d1cd10c516f693a8574881f1ddc20745b9879210422dac71b139104d609a81a68b1f05c42a282128a4b46e432041d7879210440eb45218ac61322260c70d148d12f625e89ef0c6e255a25ec6310c66252a0ebc1d713bd12e61c987e289570b6c3af44a5a95e4942236c5bd298d114e1ce8326886f14348d743d5a272100c206840922750d461fd8401206d075e0eb8350876f1204158898686a341141e4914107fe4562185c5a10b56050491242eb873a474a16cc5432879075e0eb83c905b10b762058ff885b340cc143c3fb2079075e20481d6848714fc9e28ec28463215c33d42258af215dc8fd42138daa15948fd41d78792100c89b41d18a3e3c8a0d7c48107b906b62db840b2626084a0d5c36f26d104d62b3857c819b0d9c31985310dc9030e9c693de80ef48cc2ba4073961201c60ce8bbc80d315042bd405b8d7a2c1a029c2251205010e30d93a50c7d00be01f8134801719cc03940078d6231e2000c6d9019a0b6402182231f420a1c7e180711fba16dc1e083c900ee000436c852506a2146c28981b1005e3fa40038fe70c3219b42e98243108220fc2c78639126620e434386971fda30e40e892a0800f0a1c7e180711fba075c02181b10dae1b641438fc3079217bc2d781d100e23f74029802f044601dc0008603108220fc7b880070bb23d341188ea2800f3fa47d092371fba16dc1e085130a42002c1db8fd909224c7423d800707aa319461b862b1c75002e7c58fdd1fd23e842db83c11fda1a1c02d849b1e9a06ac25282dd1072002c3158c3e80b70d141a582fd05fe01a402d4053850e3f0c0388fdd005e3fa402182231f4216dc744807700021b3c1858f4d093612e416a82eb1e263fb42ea80c31fce20f47b88edf0cea014c2fd884706064c4475640c38baa1a1c2db83c10c3219b412192e3108220fc37686eb0b1e48dc3f386ad018618e40d68007035e1ae421884370dba1bfc09a430b850e3f0c0388fdd005e3fa402182231f4216dc1e080770a2614840d585d906163f9c30c866d048621042c787e70c721a1c34a8fed04a6124472c430b844601c47ee80771ee219d4300823184aa210a0ebc6751ee100be1438fc300e23f741e48fa10db2149436b83510a36144c0d885cf005e4a842d785d10bde3f9c336830b1fda3d342db8f8b0bfa3ab2021c0cd00863b3411881d71fc108c636c846c83af3e8421c8cb304623dc2021c2871f8601c47ee80010086075c2e78fe90b260fa47f08fa10b6e0f04066807708a631dc36b86d5095612f47f644ab8b821a1c2ea883f0956309c494862b107112ae3168637126220e2229cfe91f42144c2908fd9092211ec6288c290c6e31921dbc6d70daa12f217bc481142d0afe36c85e50daa1982143cfa1057e172417b85bb050e00f4066807700020edc7508471026a1fa43aa94491d590ede08285130a4212647f4848118a631943188c60857f0bdc1438105019a01dc00085130a420afc2e784991fba175c7f4848118ca31443188864857f3f742eb82f7050e01dc36b8f710cea0afa17bc0cd0db20b669fa8fe0857f219423884810d3a3fa2143c0011df24ad415f847100ee3fa42df8ead00a200d41438212857f3be406680771d5a014401a82d91d9a0afc9548fdc857f000417b82bf1fc10bde2e486d90c7d0b6600092b51fd216fc06680770db20d3c36b834503620fa47f08f7105b2172493c82f7126e16bc2f585e51e9a09c47f3825d18690bde36d82ef93b23fba16cc3df07863f7420985d70cea31244958c4f188e17fc34a862b23790b0622987ce857f10e462941f98dae1b542fa82eb0d8907de0229276831b063432986591c1106366fe86511bf101de03b81339d5a0ffc7d0407780ee3f0a03dc04f00f5033600085250a2611241f4844680ef01dc7d040c38c3219b431d407780ee01e62058eac80ef3f74038c1b10b9239e2000c07900e20fe49298071000201e40fd8ea909563f22038c00100f207ec75680711f924334000807100f23db40fd8fc90db21b5433886b71f95) (ReplayFast.packedGroup 6 0x12962de8b02816715ac17440398aca1c02013c1d700120f242bc80b30e4d00863838701073651b200cc9c90013008416c802100720db41ca83b5001228ac00c83210fd100862698009145600642fb86bd094a25dc01c836d2166176c010802701ce18b43f483210c5518b63288653141918ae2d085ab0d8a00a483c908513c241f22fbc0390012169e3929392803322ec01c85a70b3200622edc0c10bb517761b4817c8bb703bc45d4019814e4fec31f80390b32006485f824f06420c740ec4311871e0c422dcc5531605129601c836d005216842528391042a50642238efa894b00e42d08021094916d61c8921c89a700e41b680290b4200841c8921d09a642cc39e44d3807212f61b6941887ef029c12543b38e1e4fca188c31124810d0e1c893048617285c26b8a2085b300a476c856d0bed0b469c780cc845729044c88699142d00e626983c91176104427784130072002401485a70b42166401080270c1a4d4c19080ef0c821c94a1e8395061614341da870901ce4ff4a3640b98aa60fda01cc4bd017245141e4915d007241241ff89de8173169c2cc864680730f2420980390b7101be119822b221100e600480390b4e166432182d880730064013806f017213542d385990c860fe40048a2b00520f2438584bd22ba46148a2906d2092176c01c88a7113222f4956812f8aa22092037c59906860b441b785a70c860fe40048029079212f4392915d230a45148249109072a00d4028806f076a1d2c09786670bba43821a1c5a70b32190c00482d9945612f42da918a85a300640138b00845f1c941dd42258e4a4c9a004c5a70b32075c16885790aee002432082d9097a3f7c7f091fa801308941b681d705a215dc2bc80090c4e00348fd834513b23e1c2db85a10b320f243058777034d002600482d91f9a0ecc8fd422586da075c16885770af2169c2cc8009015618fc1d9822502e60d0c11783b487670d3c3f3422f85a20ecc2d3859903ae15e42bb8009015618fc01483c90c561dac90e8225025e01f4117462b8042009c33542d18042009c45d82d127464e4c33542d185a200a422284c10ebd0b46014844503ae16842cc85ab09e613dc34e860b09820b442b38838898328cc2608a408a4b149431f45fb934e291c3588a208baf483c9f942d185a2175a19ec8ed03362482004c021001247ec19e834f0002092a2dbc4f703ad0f3631583cc888f0c5c3e543f78aa228321e6c3cd023217ea1e5c36d24110bae2db803f20ed0ba606b82ea8443518c97e421381ae03ba05ac33905d209ba059c07d0425014e03e81a6805346cc36a81d709aa0f2c0598029016a088435683f71456014c37f869702e2111c8fd854d0c5a02a4227462d8d9a14c42ba8833239a1b3c74e8825033e2512223c6cd0d2e1bfc2a585490d9e1b7449043f78b4216641e4856509ee182c0d3857f0a8612f48ae914507fa45f2110c0b5005202cc8d981d70df208842bc872e84431b548fd8fdf287a12f205ac0b30b4e16643204029888e08840148a2b0d7202d437680b303ae13542da86bd0c5a15d44198a41239a03344ae402987ee111c11091b3072a02cc2d385990052006401393e30c821d6c2a180bd0fc91d6e2d391b30aca1b543cb40b5a36602cc110844707ee169c2cc8641016a0e5436a802900320f2c9f1875b145615943f691fb089e12f47ef47ed8b4e166432080b50a8612f4836909502f622323f2c4bd20da42540bd88ec8ebf169c2cc86410a8612f48c543f7844246cc3918a2b07ee1af4356c6ed11750fde45d80b30442111c37685a70b3246cc320872314560e542d083c90052006426983f9082618348e2832103b6049400286ad225642548a283f720911ab6356819d119218cc47846ad91f618cc49244d38b42166430586ad13bd111e11091b301661b540eb85a70b320f2c269875f0e161c8c32088bb0dda1f948fd8fdf088e12f23f2ca2b09aa151c3f288c91186235ca3a88f08fcb151c51587e5033a24923f2ca2b09aa067427488fb121251c448a44bd897a28dc4b0863513f11d7e11091b303ae1f943ad84f314551d6e2d5875b0ebd1f962cc81d70b421bb43f68541145616d427a860b0fca069a3f6c4d323661b542d387978b4247ec332833b26d1134e8d981d70b4e16842cc85ab079a143437c866528260ef434f815b093108868d9858f03ae08843b484f906de169c2d08665236615a40eb83c9079a4da495f86f709a519b61909304844346cc1b78171072a02cc36a85a7004e1e5c3368353283208823cbc5a10b320f2430684128cdb46cc1b783950f2d16d63f6866d146d02ce2da80b306ea46cc1ca85a70b42199436a8171042a0d4c3cbc0290b5642cc8e1829e8cdb1c6451940b38b4e16848d985b50b1e28ac397866d0cca02cc1ba85990c7e481405387968cdb46cc2da858f0e5e15b433645b591761bb42da8053107616842cc83c906da50643068413107120ee2d385a10cc920e635681a68ddb46cc2d385a10dd91fb638c8a408fd323140ce88f68b6b22ec51991b303ae169c2d093a90cca4d5c36a85a10b320f2427b85b50c16069c03e82250fc916d62da8a408fcf000412647e5879245348b283fd23051e5e9d186968eef53347d4476b80020d3c19e824c81670f2c2a580b308911a5e34b88a08ebf22340ce88928dff272438f8a328ddb))) (q (q (ReplayFast.packedGroup 6 0x15743a4483986be4c8a41ac39f2525201e2ac92ce8fe70da497d434f86ce3d72165c56d28fd0ae600082b8843b0d3c10e41b58ad217643824017836206d44ac88b707ee005c16587f2802f256445b81b1036a0fdc00b87f38162271235cc39f06a506de18f81b687ef0dd41fb46918d221ae2399c73313891fb627b92c88fd30a3478d47018b46166c0d981b109ee1c023f3c27f0ca644823f2c4f70b010ad6184828d05691f8644788af033e227233ec67d25f91eee38786288ebf005c165c8e90342289a00bc75f002e13b42b185a30b5a0b2c9c681410d8a13343cbc50f25910b2e16588e88ebf23a400b85f50595005e474819b123a005c2d185ad271a1b243af88b68f0f0834329886f0fbd1d7e2d485a329723b62196c1b3036a1be49ea8270802f23a400b938d0597066c48e41b7836e06c43af401794860b2c00b8a1d0c52268a00bc2cb11d2066c00b891c85971c4451e401790fe473451e8017004b150427992c8802f23a42cd85ad0d3a22dc3d9832d036206d47618627237e159c00b802505960cd40ca87872592150c580478782ae3e1c16742cb8f660cb40d881b70f0e0b2c3bb4787802e0094761862729222c023bbc54325911d7e164811f1f9d1d6e27585808eab01a42a0935e8e97049c2574697836606d41ce86968e6b154c3794733947a1c6c51747018c16080a339c673144d078e0f1908e8dff227444a828111611be637c893912ce0a044b846f98dda250413f89528ddb09ec13e89c084b321b48e5824904b21bca36ec70d16051b3e32c80c52815160e10685828d9b1ccc9ad46bf8d7e257c4a98631128d1afe35f8a350c6a27d235fc6370c6627b235eca3d065b0cb44c640b1816224d234bc0d704dd0cb634c8a12816306cc0d880b0847721d443c87a10fba08ec19683b08d231a4434b8a488d73272c4e0870d13a11ab62d4859b23720dd431f94908d470a3418492f08d2f1c5451a46918e221c6c51c4679938a19ce38e8a3c8cd7071c10046638bd21d5a323cacd15122a3c3188a9287ab00343138f1c850f0f5481a828706a240c2321c01b002202da2fdc01b002217ea166c29306260b3231dc6d10a6e1d8a316c5670b3118ae1f084608c070e7406b81908bff09ec94d45fb8ace130406981928bc7171c3dd45d586de151499585d5235d176635f86bb05d51756a6085cb1039174e2b28723072a1c12185c5690e0100de2f1830b006d172e03f8041001117068e985bb866a0622291c2150a4648722dbc06307e116be30d85ef05d516ae1c6870d27691686232854f095d16662a1857e8b1f04e40a180a48b1b1b2479486c2801300248ea451b801252b2198c009066113960048f0289bf00243484111801204420a4c0090291130600484de87af002476b43cd80123c4210ec0090439065e0048196879300241eb434b801216321a3c00928850d16004924c82470024091430580124c1a177c00927a5085e004821685d700242d7402b801200aa12fc5950b26165c37b8861259907e67eb92f283874d5c0d341a988ca063629b939c82f721b4099d1cb1f1901e690786b4805f0bbc0178f70809705ec59a404381de2a42017c1331fba063400086d9000a3e842e180431fce174c338804b00f21cd41758841085e191c2e5802f1fd101e603c8fa0809700040028fa1007e088c0d49267108201e439a40439f42000400286d90daa3ab420580430446191470d929f085e09547f488d10fc248dc333884104be070a021c40b0002001401f86d90daa012c0d4842f0f12499c021863f0cce210412a85cb04be3fa40e1c5c103f106367d08fe1038606342ea85d903f33fb40fc8f4c838704cc7ee418d80f2000400286750b7600fc1168786805f00bc7054133826607f430941339fde1b641a783450daa04cc0c685e9262a09bc331418d831a146c28986d50385094e027923f29790636000834f068a094c2478271031a3cf478f8f811e0e0d1c74f418d86960d142478305031a3d3426083c91ffe0f3475d44c1891e3c5c74883cd806613821e4c2bf1d6a0d1e0198834857f0b84a67418d80020012099cfc3057e04cc1a7834504e21b540c68fe6867b0cf41a38d270c9e34b21a3c6590ca639b219ece391a2a1944719418d831a342468341c38af61c92017c03f246e499c017869903850c2e3f9875529750b6623384e5092108ae0048251049a01fc92d41d7872a4a12064c34706720b22010c0211d1e2c640cd8bc8814b002404d80a481730024050885e8053002414d8ed6804f2bd45ff80c916ed0086010819d033e2c3a010caf103422f1200cc11727ad00262d085ab004205c41e6800903ae13b42c78545285a1a8c3618019271a159c2fd91fb0456401200cc021079a285c00485b7034e075c2768021079222ec51085ff13e618ec50340099456002433c80188013002437f8a07004e0b6430188bb017200645238ae71f1a17ec2fb8976804f0b6430188bb017200841e685ff13ce2214402830b0ae9008631680290042130419e40218b42166430582d90042009c0d3433d8052006419e81d709da16842d586c300124e342fd8727232500a631580188043075c2768029004118b600c85b70c5719cc51545f781ae50a22edc80d0ff10b062ac86d308ca14b42ba88312396204c37886ef095a0cbc16040218aca0082269c39d100d) (ReplayFast.packedGroup 6 0x1d6e329882e8e670a4c1898a648dff22e441b88b10e66271c37f881d0182159c17488370eb613549ed85810e1622641b486a111521d7a44cc3c511651d6e41b86ff0ace271c174881d018253040938733078a229c3ad870b113222ce4bc8a090cb20e2c8f548998e66271c37f94c1024e20dc45388991163157450248998e660da43ad870b0dfe159c27593db0d4222a441b875f8da605e40b483c7078a1f3c3af886d113122be7c6855d26dd22a629f85391431229e3698169078e0f0c51f8a05143e14fc2ae889d8d2e20542574837938e20dc52247338e66271a44ad3f30c6e222e43a87fb088520de39187e48fc30bc4242473380d2247c26088ea8e0b159c2a2857e84870f041e28a091416278c501890b0e1a18c4260824311b11bfe034891e8ddb193c9c244b5878e0f0c35884b480d328fc03488a709ee1bb42c093db0a3215342b286ff0e0a1ccc9b18119106d1cce368816b078e0f14518888b0e6614fc3e7886d0fc1222e368816b10fe1a5c29f888a8e0b28fc03486ed0dfe13dc9ed854d0a32145c45386d102d60f1c1e293fb0e0a1f3c3b1886d10fe28c427b93db0aca14642c087330fc33b0c3138f23106d1cce47a85ab11b11c16217853f0a6e227446d92491e464a0c08f80ab1d251bfe27b8a3f00d21bb42a192dc8ddb229c368816b078e0f1439987050dfe1f8428686ed135e270c4e9889513651bb6368816b078e0f1445788a90a7e0da437648afa45e4ecc04589f10da20f041e383c50a761f3c3fa886d08864fcc318895491531b440b583c7078a235447188f511b2225629d88948fc3229c38286ff0da213dc0b583c7078a15ec350852b0a8a1f3c3b1875f10da21fc3f0889906c60da446688e311ea504c58188ca9133226475c8a108fc3270c38088ce8dff13dc2c0816b0dd21594391857b0d4226d42a2889906d21bfa382c4f70e0a16023afc9e511aa0da444c4733915205ac1e383c50ebe26bc4f187e10e6622ac31d88009153157c45448a789ee1c2c2c0475f8da205ac1e083c7078a14ec3e787f5087610f4318808b13864cbc3af406989ee160451f835d09ee0f041e2870b00d2153427d855f27b6278c5018eb90c6221d43fd8443011603c445448998da20f1c1e285370ddb1f3c436889880d31c2c51f86d109ee05ac1e383c50dda1f3c4368f9f0d2601a450a8863131e50b4450406980d2145c97588a1833623aa44ec8d524de236a44cca311d7227c244ac38d11274dbc9da4841908a287a41bc70b02d60f1c1e28a15138e2814391855f1462291431d887f27b11f863b4875f8ebe1db629f853b11a91d7e368816b078e0f1440f874311521cce1e183c508b2192c22288b30c9e22fa382c55f0ac226cc3918a0a8e0318c476146ff919e1c8c47a46f98c62090a376ca3f0a5614fc29b88eb142a1da496e46bf8e4615f235ed36d10411ab66f186ad0e3a1c5c74346ad9bc61a7e6f7870f1be11a5e1e283c70ec51a4603188368ce702e4793808880df523403745fd821602e22fdcd731caa1a6473d45d986b252a22eac397062a1db22e5c13f2852057406780d305dd16be14693f08b5b0e7c90e423181563d820f0c23110e9015612d805503c1005e00b8840836b005c0da45a3802e172a2cdc0170bf5163e00b858e8a37005c2d744df802e1762260c0170ba908ae00b822a8173005c05c40a5802e0292014c0170051002600b800887af005c28d4331802e0cc21e6c01709bd044600b81108293005c0a4434b802e13021a3c01707ad0d1600b83cc832f005c0cb432d802e0d1a177c0170689048e00b812285d7005c1774253802e0d2a0f1c01705d500ae00b802a836f150c2bd85190bf906ce0c18185066a06c6286819481eb1594058c5450af500ee01d80f4802f094c45b81b101621a5c2d1801683630cb42b780b10e5e166c2d689350ebe0cb40db869f0ade02c433981b3036242dc86c902d224600cc027806b0d7a1d3408c926703c516a61c591da8b47271413d8972865b094c49a875f144e15141968335235e2fb40ad87f0865b159c0d981b125923e1c100425384a624d43af832d01621cbc2a2870125b90cb61968187066a166c2d681b70d3e3d4c08c85490b4606cc0d8820106321b24382851709310cb62cd85ad036e1a7c05885a903621af435686410e66469c86a88932245094e0588727126a06cc0d882030b46166c30583f90b3616a43af86ad0c8202c43488253223a1afc19686c5815203c2196c7e50fc1094e2cd85a90ebe1ab432080b10d22168c0d985ad0362005c37686f90dfe0cb419a839706561b1435f918921a6439c82f85e104a5224e1168016911f1514a10488d89e601a23afc0b10ebe2712437c37306552196319853123a10996106826490c30d9c9f986372715217e8e585b8909f14c49c78862836f0dcc0db4679818a2b62339c6790ce626ea423c1c91d35211627592ee8ecf019c9234437886e0652142c46d045a0a1207ac0f50ecd210e18b86c68b77064c0c8850d0b7521060ba82ef294120fe08381a88b433114584819b177901be0379066835f135c2d0403d807a06ba1a8c40306a10d3e13e834e8b731c4c2dc43d581160f5241ec36d25850b662a082d890771c5495d463d8ac2528a10ec34104390aae31e8ed2819b1c64066423386be0aaa114c233045108d61b282348e93)) (q (ReplayFast.packedGroup 6 0xd6e38e871714950bde50c870f1435090e31b84428247048c32641b78a3219ca0d8c393036224ba09ac52d07820f1ca628923020a1c3c24283db0ae902c65148069913a02c409a8069036e28949a888de836f20dc0348135113a06dc17b88f50a8a4cbc497836f0116041412189fb065622fa121c3c1078e0f1412142f7906e22ec44e4069836e02c403482f713ae226417b8135016228941c681b70a720f041e387e106b50e3644e81b70162041ca0f898886b70d6c17b80b1113a04d451284450c9620044ff83c3078a11742af80c114f2244a1adc2f70162227409a8a25144611143258169036e0f1c1e183c50c76200422c89fe85ef227409a82f706b60e342ad84ad025a26ac1c78127036e14e40b488b3062e4c9c19b8a4b11860bfa256c1b70a7205a444986d114950e362ad81b70a7205a444e83c1078e0f0c2e986a9095a210440a86d105e21214a0f810713250d6e0db806909b2277217bc06913ba06dc09a889d09b20bdc09a889d036e0f0c1e2881d29820304093817f1416227440e80c1036e0f0c1e294c1024e05fc29c83c1078e174c35484b3102a0bc42428107283e261217bc927088a174c32586a9116e242a09ac89d036e0f041e386d3071a156409a81690a720d6c404874b096a13642ed8841090a120c09386b1020a041c34994c111fe0bdc47e44b58ab21b4c34b8815113a01a448294c1024e12d49c689988e9701a40c581a7026a0e340db853902d20d6c404889d07820f1c26c85db090a049c082810702ba0c744c7413591d61d2c2a18821071a1564459889d036e01a42608135120a13644624135913a1d2c2a1892f020a22cc410838d036e01a41e083c702d60d6c404813509091d2e410838d0ab222cc44e81b700d223243a589d511aa13642a284c111891d2e410838d0ab222740db806907820f1c465816b118e1fd43fc8813101a1d2c2a284c1125e241408284d909091d2e44e81b700d20f1c1e188d3118213643a594c0918f22cc44e83c1078a10ec21e863701164cbc46393931181232e410838d116622741e083c506b61fd421d843d0c4e18dc045932f118e0db485e9390919322741e083c513ee23bc99784c10116248c21e816b06b61fd209ac4d509b204d245ec20d0f5920de45988bc904306dc29b8a3e871b1b4c44e81b7016220dc46f838d104214dc511482181622274260891302d615144978105116606dc1e083c7078a20844068485117b13542c048378da622cc44e81b701620f0c1e281690a7220dc34b880113fe116c22c80c10c9619644b6839123ba4da241bc0b1106d22ce0588a1f117a23ac45985590da6227438581b702d214e437f835b0d2e2694436887f147e28c436e87df12ea111c4ad48b39166227245ec89d0e4605e42a284c1125e041452288bd113a0e340db8a3f0a6e1b4403483c1078e0f144ee891f09b205ac3f848c5913a06dc1e083c7078624bc1b78105264e1214404881306b612b40b586b111fd230e36886a9108122f60588a1e86b70f1c1e286d30ab21f3a0dbc1b7138e0d6c50a8a450e46150413548bb8ba61aa4222864b140a22de1e383c3078a155c22c8819095921061e383c3108122ce3918a4486b722741ad88b18ed228521adc35b11d50e3605885590ac2237c260891286b722c450a891f09e60e342c081690e1628fc518853f06b62812458c89d016253049c68127142a287c4d286cb0ab212d43858741110218a22edc6d30ab2224a121c535087a176c24240b189da158c05882428edb0f041e2853b278a4fca121c1b7138e090c52286ed8e461602121ca3111421db40db86ed116226cc37486d311420f041e383c513c622cc21d87f50f9e158412148b38c622822458c16911b11bb63b688b102d21bb438688ee8ddb0cbc37648b18c9e157436983c3078a1a5c40084588edb1db4477853d13ed22862b193da913b06dc4e34893878e0f0c44e47ed9f82182a165ca79262a0b2a3b1c2ef092506de3b189f10a8606dc52285650af606dc52287ed11d613cc2768a15143e224c26a83c3078a29e499880c1140a049c0bf47ed836e29142b288b90ec627c42a1857f0e1628fc26a83c70b0e0cac0828373131e06342938a14836f22e43b189f1078e06dc26a88a10b0e0cac0828a3f06e61c444c7818d0fd922860db84d50da60f041e383c3078a23ac0b484ed0fda287c29c8559104220343a08485090612bc2568105020e1a4c09386a90d62263c4d282930626524a0dbc8b90ec627c42a192c9123e06dc45047638ec628c2457c4cb0be60b4a454c6d3078e0f1445748a787820f1c43186992549226626c8a1e9127066c48f48418d2e4aba41bc55d13fd1fc68fa84848fdb13cc50a46ed87860f142ae86ed27691d8e51f83c1078a18c438d853b06ba4f1475c46ff8da60f1c1e2855926de18a21adc6d3078e0f142ae889280d301a448f835b0a861fb21adc7ed1172159c174835b146203943f886ff078e0f142958545106e15643b189e311b2282431881690efd20de4bd8a4b13f6282c3adc27f06ba1c6c3ad47f19172159c174835b14621bfc1d188410a861d7c3f847638da60f1c1e2855d0c9e20ec43f8fe30ec51fc6512896d13d2288c13f863127d627fa3afc4eb25b50d6e034891f0aca13dc45c82e914621bfc3f8858127b61c2c50288eb147e25d44f8835b04fe) (q (ReplayFast.packedGroup 6 0x263c40483da835f22b426d88a2829f04440a781ae8623287c26b8a14835f287c18884d70e1e22c4234819f090e04840d78331273e253a0d7d24f030e47f444b81af11f1121e4f28907114a120e0c391fd035f0cdc19a80a1012e06ba234c9b5135e493c09089428623287c26d84d70622110e19888a30ed2061c67791fd1da2227c19a809f0a2e11a40cf802b1fe62242188d3fb015206dc188819f23fa26d20dbc5870152152c0db4311a3fa0c421e1c5310da20f1c1e2886d0f9e05ac48983c3015222b21edc1050d3212221e1c54b10fa22b40dbccef021606da1d9c3c1078e0f1421d87fb10ea0a0c3724331915a135c45543119226135c487414f8e1e154c29886d1078e0f140a78769030e493c8fe8f53066a0d540458693064e1b8c43687cf02d620340548890829f1c3c2a9811109aa28540a78141064e5094099833506f20e7418883b300c6038403f81890a1e0cc497643b38e1e154c26783318d521bc443f91cd10c6226a188c141022e057a0a7c5530a621b441e083c7078a0c440a784510882022c448816b0f9e1fd421e88a48623135417b814f82fe1c3c2a985310da20f1c1e287cf029d0bde08b8295088202e40d9c14502bd05fe0b5891e829f21b409ac863131d04ce09a9425022a042c3f841218c6e1db2088c17f11d604840588a3f143e22e4099811082970dd49ca41118e1e04d40888531078a0f1c2a986d302d61f3c41885748223161c298870f0296060c04580a7022220320a5c58706de0dcc17b88fd096a243a09ac141064e50940d9833f066a034c8d7924b017104ce38785530dd21b4c09981050296297c09a414b80d20f040a787291f7504d64da819f022a042c48787f1284904ce08285530da604440c58a5f0621044629883c1078a4fec08894c50116029c050813282234fec29883c1078a04440458041014e04ce04b8331120e23e431b888b0765044691785490aa6044409a890e8223152428681050e1e0f140a88393097202cc7f980c1019e0444099899f13fa25ac1c3865923d504ce25a814b130a259409988088623285448f816b07b5053e1e383c50a6e47d40a5c3c1078e14dc242412182fe23ac51f8a1f148a02c429886d1024205ac2aa8697106615d4091c71914610486058891f11721b441e09331029e052c53c80b9019e1fc40918a15140a1544188810502420f6c1adc98f0c921a647d843118a6253140c189c706e61c74453898e85ef1524298946b030a022c40642b587860f142a8845884874fcc13d933482ff23ac45c84b300d205fc3b4924f030e47f419b83350142025c0d78243056a27dc2978a2c856b01a4298853b13d5090e045806907820f1c1e28243145a27ac48b89510da205ac2ad86370f9e1fd4221424381160f1c1e2854f048605ac51f86d1033e1f3c3fa85da828704e40a180b88487208449141af9eae1fc41a5819082ff12cc188806902fe14ac27d84ff1c2647b435e8a2c82ff01a41e083c7078605fc0828115021606bc4918a2d14321fc43fc848514f226a44048a4b10261ac4a3741af82fe042c08a810507820f1c1e286d105ee1214404880f1022204c3fd8747035e022c05382b5120e090c47c42b5814e025c04580690fe20d2c49688210bb60d6c4f541af822e042c08a810500d206bc48b898b0ff20cbc25a86991342055438582b5222a26f20d7c10b022a0f0c0d78127123e0cbe3f885ba85ef01a4507890f0fe21fe453c899f05ee286c358832e82ff01a41e383c302fe283c50c890f13ca153c24194c5030606cc4da8375024e1c744a784af10364fca241c0a1012e12b4410417f80d205fc51689eb122e120c050809706b612b44de448380d20f041e384410306262c1ba869912a2120c951882886b701a41e083c50116028404b80a706962544301863712de110c755848682ff0f043a58815124627dc4e6817f0116028404b834b0c064cc44bc8a0914960d6c41b417f87860f140c281830366143419a812723a603040bf8a08902b153c1e383c3104211040c183751082205425781270366240447e871d096921061e083c705e247342418699130625fc49e871d27e52086368854f0116028404b80a7101a0d2c3019331104226bc4fd894912d2278c38e832f041a196413d86b10b52512c4ce4821878220844a1893b129a258c38e8837a50e4dc47c6482187820f1431b84430ff621d49f983b30e3a274a406c3c1078a240447c89070e3a22523a5d4c50142025c48f84ad869606c2188c4b3147e156c0b5806907820f1c1e286d1095a47b422085850a56022c3e7884111261fd443686a9024e04b418885db033e254412189ea8bb70f041e28943048626ba188c31107de26747a1893e895b1b442ad816b0d7a384c2ed8893025a1d2c256898e8e97505c4cf46bd80d2283c256898a896701a42a588b90a4e4fec05491ed0b0e33bc08581b70d7a245c51684b3141e262c0b584ac8d7b041435e8a3f12021c743a541b783120cd43f881910b8204f40db834a8fe3034c3f847f9a85208fc3f8c0cf00551d2e1e3890f031a23f235ec54f0bb6067c4e645db82d6067c4da84ad12fd14e61ce8345032112d629b88a6896701a42ab8a00895b1b441e083c7078a14dc34c86bc87b70f041e383c50a5a1fc21c6c34b266108fe069823e865f153c1e383c328de21043a0832f2855) (ReplayFast.packedGroup 6 0xae63e58215072252841b682b88f0f09f43c342298da208a211dc35904750b0626b82c08f2b1c6c3ca48cb8ed63b720fcc40903f1232606085a8918f0df41bf8bd4918b028c07843d38c6250c21e8c3d307a201a2366c20d0d99230e2a98e4891832ccc41d8b388bff0d642ff424386ba090a417c36704fa20ba45fc2eb23fd1b361b28169051a1b3245dc5bd1f1922e6106827d0f5922de56b8a9b0ca22b72312c6511b9510ae21586249153003445494a08cf319e453848b38bd2132233cc679153d1d2e346874a9163013474541ad806a06b2457ce431a6e196474148ad82aa011c39d48ab8642081a454c6271f99229e177816485730ae412548a58b8a4c22451c5691f3518562cb8614913f17cc84d4837840e3f0441b489da4a6343441bc207106e080244dc2072642080244cc21506da4eb491548978b26421a44ad107112a45f43389184912b19bc33a917e912705d49304891a672093a2e6c2510b9a092a0dec02b037a0222445cac30e3a2ba243ec36306c22daa203c40d080e40ca433c8670e3e1c7474048679bd61c646f744df8be6179c20b430b89be0c2a432c37b06fa33c222dc551083a116a407c80f1841217e298853316d51d4e299852d16c5133626684c9028a1d4a420c1410ad622bc97648378b92182a35cc6d5042a1ae2415c5930b2e165414f928a90530dd48d746218c42021c21648219ff61c1a40dcd531bde1a646eb48159f1a2b62405cabf158a218c5524809955a218c56f42bb95be2ba434c8aac84cf099c20a400180020aea35bc6591a010b765fc82dd0d6e44da3fcc3810716339a3e6d253262a487213bc31f038a09da39dc145101106f604e81bc896b13bc7c1447794e2067452c40199016067452c87f906ea061c25a8215237205c400c856f291e1cec1c893a30f96504c18387250daa0d4c1458a7102d615545748adf159e2ab4368869910c6213c90f887708ee2b6420e87cc902310749a6843a901f303c34c8be2901b067c561480b803229c2404c13b005512d625a87f995d21c64572476d98421c6460e44b58e7612d43b68a9f0e761da456f87f915d61cec1ca866d14f91fe65568ae910c621b442f8ae482f705ec431476d822e0c7414a8441013a00ac0a2815c8e8f13bc3a3474b842e0d4a3a3d43500551cee00c837995860cb60cf8a7084b3154442740ad9f1a2af200cc56b0e760dd400c839d042a474c0ca80d9065a02b4a238182824314040c640198e4229f42fa8aeb0e7617d42b78f67064e0de419f812102a2006418f8729156e19242a986d315862a7c56f8aad15d20d5c14693470d32218c803825880333d9c00c8729156e19245618adf155a2ba41848f0e80330dd400c473b8e421cde56186ff83422962378c64f23d513c62788410837b02b401541bb837606f403446e78ca64b5a35ec65327311a5e42c82708ccb0e5ca004657873a08541ba8549086e14e41a2834b218a474a21bc137021610da2efd2ab1ff5176e2cb880a8bb308541b6922b049617340fb84968b774cdc8f945a58fbe32f22cfc28d25e1164627b93da8b1b3e3471a4571866a3cda21ec3cf087911ae2358d6e8a930dd4a2a44ffa5be20aa27dd20f10c511ae34c8e4e856b155415a406988d601a2267c59f0b4a199476c44b5822a02b4a6244b38dae49aa256c7111ce1121e5ce8f8d170111fe7368f8d1c6501a6034859088d701a439d446980d21cda221d1bb1f190b9e1c8836d042a0b9c3e543c78a6e1a643734233a39a1b44a18929909fe08ca1e2c5511c690f0e32b86ef0bbe11621e0c34510cd0ece2a88b8086b70d9c43243319de21632188c5511c710ad62a88c06845f0dbc1c8822e852f1c6473442838fbe47bc2ec41af8c6e4fcc0ccd3490731065e32c938282ff0e3c18a9304824717cc0bf411181825092058c11103c501a603480b1034206742998169078e0f144e3891f11721c8450f8a050a9e048c52286eb12ea28c451f86530da24c3415a4123824601a4058853302d21bfc45489a50bee25d2091c0b1024628fa0bfd24724e6018c0cc411188d60a5a034c06914520444475414f87da1042057c09f015e00aa09ad4b7089104860c38335064d044651f814f0a621b4408883c7078a15c4090819710da1f3c0b581af026a0a0c26b83c302fe06dc2fa88be835f14c41e283c70da204442b8814f032e21b43e7816b024211c42438a5f0a4e0f0c26d8442832f15cc29881970ed2061c08c83550dc61a4c7a981af13723b8426d89ac835f065c08c85310ae6061c1aa86e30d263d4c2388121033e121c2938ee1035d065e09085730662067c09a84510506218c0cb89948507243c0db88aa832f135c43189890bea23f209ac9fb120e27942fa84d713d104862b88573062214c409086d109aa0f041e383c506b6022c21e87f50ff61f3c14186e30d2648ec52283c102d604d408b91ed1dde143423f894f121e02742c283a1032e3b9a09ac13514290d6e2b88573062214c41d98631088204d48fe8a10862314c409086d107820f1c1e2886d10ea1f3c3fd816b087a022c8fe844108d20d6c188890e86b70f041ad4469943626544b18375280611a2188c3a1064e0c42234c3c1078e1a6443183dba5461222198c311148a17d41988555123d0cc64e385f5142a14c436883c1078e0f1448f89f102d6152c22887cf125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32348fe812f09ae35a22d9cd5b084706dc5a441bd851e108c2d9828f013a06846b281bd1f1a21fc5a48d5b239a052c47641bd837a15445a68d5f1ae235fc0a58c91104a090c26a84d7060e35b408c8164837b04cca128b4d167e03040cb414b8296209c2a4810b0a2206f22d9c09d036e0a3c2d9467f84f622f22d9c1a1169114262a986510c6a4882211c7171af90af6274898c851f0a3c04e83cd05790cce97b86211f650af60d08b348523154c2a88b88851f02744d889a680d30af41e2837d163a2e944738b99170a2d6410686530dce1eb43d587a90f4a141c2848423084a1ff4429833308c246b433f828f052216cc034491384f6244a4d8c9b10e3a0f340d08baa936315b41d089b126623fcc4dac13713670bac07849b18ada0e841e68a791fe6033c45f89af03422eac5c28b1d16f6090c097830727fd26be9988137135b0e842b68ff31357029407843c58a9e0f124d4c35904f648b24d3c3a30ade1ab404e81a1079a2eb41e683a30ade1cac4ac8ba4890f2424243479b8f3639224d2ce4b0ca63a124d0c4870bae2dd21e6d1ed0882028404b83cc931b263408d86ff8282057a04eca9f155a0e8c44586ff1342114422091ed0a920274286834b24aa064c0608ad9159e065c57549a18746222c2288441011626824d1c27b151926865748a91125e2b3a4cfc6b10c524d2c285499d825e2a6a1adc65306b50b169c782c4933712cc237499986be0e2411b416782e61b541d080bf08aa29e40b39330914f13a4453497981a203ba154c53f0da20d7c047897927e621b443b82490e8a0aa24cbc389275d265610e82708ec7151c3b149938b1e261c05249798c6e023c94093f2889f4b84227479d85ae164c91146e186c61b44370444b8f4221d43ef442782724e5a09ac13525050a8e3138f60826b109c225929f026908de10686330da208dc151822912f10a9e2a58826846f1b443ce82a7251e08da4c8c4072089040e19b810282cf02140b34407880e2482009c0131eed2506621894118d1053e277814e931f164c90a8efa931b509414a87f0879b0d2c287850d032a064c19f80d30fe20f34081498b8cb2200a4b2d429027e08fc1898964900f0d7c106880693130344a1f49878532043c9de49858bee34c24c1c0a50895260646a887e92ff0d949f3497d8aae25ee1b28635011e1af491c93f892f309f4a06497592ea3eb469a497789ea3b1a4bac6511a2d25ce06b860312e304f409b896f814a03aa227d407089d25b62ad855f1c61200e37a88030d492106420942492d7107432c895e92d310741d348078cb2201a4b3c2ef02bd25960678963917e0572466c3190b9523261ae8309046640fa197d1e12852153446441bd814e1fc4197813d0379043618f810c84ef0dd42a480a7030603ac08588f0830b04540c241438882045c0a1815c821b09dc08688cc92c3026439d816292bf1b4c232936f0de925761c091de92b70a341848f1a92b303944abc65104fe44824aac6bd24ae4eda4a9d43b24d9254630180d7129f04dc09e82eb01d519ae0f3936108ae0c64335494d8e5e25221d7c5fb286d0eb61d783ac9297252c88e43ad875a43aa4a5c3a9225d25262b683a1264919ae06a80d10cd600aa13bc21504ed251e0cd8c16928b157c234c0c50d790b1e23482c6917f043408d802a84ef09dc45f4943a6fa35da4a0c27f186524fe1b18220927b13647b7493b820a4de249cc3cf21e924de13e9118926b22c482449278a760882364c53d124d17b69ab84450ba61c8c2f692f705da1b22499c4d50af524be31b892f27e516a6106827b0ac216a2498cfe527e524be765887492570da42ac82169253107437843a78aae0e9a493c08f27dd24963288220887b14d420e843c8b53196406285a88d4b155c20e86a492470304077440f82d24d6c232840e923f247c97a4921a28645c4204904685a70b4c077491f8b6e17bc9298272923b10642f48410923705c41ba86b887cb14ec16243e39aba1c746a3406987c60f940344919974a1c645d549179b0a0f846c0491597a60a045e0491384fe2c6a488c56d07423cb453c459d8b3a3bea487c4550bbf177c05f490d921a320240ac815153d0f462ba88312396241c59a40f781ee0f42486d3f31a55242ea458d8a85831ac416049098c522c8c483cf8d170924166e793f31939240e8e58d011be23e346e649018c522faa47fcf8d1b2d23f632c8b848623153c18848fb8c6a37b246dc3991b991c3e38788da91f32f2c31b8c1e840b079c10248f7904a30822e6c375042a029c2e648f5842a0fda478c0d101aa00aa477c3cf277123b66bd93f31919236610a88d891d704bc604411386de516408980b891d3029c15c48e58ca609f41ad48b98706154420e865311711e8e3ea87a327f111e69dc8479252d1f5629788050faa5012471c0c10c79237e26e884e83334fcc31b808f03311bbe2a985bd0ddd237631a937491b73a0c38c8e868e1f1c4c3878e8091b30dbc05383f72756531246bc20d26b923561c586d328c1234e69d93f31909234657693f315291f163e28724919f18c431a8bce87a74b2c94642178e1a51920dec2170379065e1c5819686b71c641ad42838e360a0a09ac54702690b1638d83d280030b1400048cd86e24f72132c27d04c921f64338eda8b7f0d5c43e4457842a115a01ec5bf0079) (ReplayFast.packedGroup 6 0x14cca098b690286504c4b9852b23da09a60cf8ab882870a840a1809d042609a211ecb1f034232a20a1c143064a1474134823d09aa0bdca43423d847a0c9422881431842300c0a188ea864b050c1928ab88c3b2bec0d08bf28b132fdc0d08afe8843058c07480d10e750a4e08d816484d3050c15088d1064a050c2b78293073e10841b9872f14e20c9c1348a78884315bc5268a771e620f5c1cf83271f261cbc38e80bf0d125172149c3250ade1cb414984510c8a0c4e323918a85270c945268421052650a418991b7027e03644b14421864a108453b450794ba06845634421864a29341ce832715c2108457090b909b6520c52a4325a3ee0c9220fc62916a50c960a18c1d0286107c1928bcd0542504c283934309fd10fe1c390c2883f47dc20f4421956e2bac2688852883f050c6104325828629c211ec143179903de09684650da215540b586310aea1f5437e8831106621dc210841f0ef2204c3fb8eb9252e519c28584af1ee610fc19286950b121acc02b80f68287067c0a1823d0a3a062c30e8ac3101a26cc3c58dc1025e3732406c4d513951e2e0cf8143194d18760a1819f1bdd08f6a408143a60208f430e880d0f1614740cf8def1bae050c0c589b3033e329c6c589cd1b82377c6e682f709aa04ba3c5c23d033e37c230ed481047b273c0c5856f0f161874150856f0f1610f42838451063a14741b5823d282e2adc4e686cf15a908f60ce823d15a526f64de8b2093a30304a3349cf86d606740c582a10ade0c743c58507087a296485989cf0d1e27445a9468f854210f424e811f0d1d27460ce8b950d9e2dfa4e7c2a1087a06745d689cd16b11e2e18e878b07792736096899e93970bdc9d841438626050a4e4ccc709ae33424e3c8bd1731271666684d71985265624d873d0bd6105a3c5d2b10e510d1e1a389948eaf0b74626471d8e5e1152338c91d083218342e385c51d8d026e10d80d10852026c044465f81de03c406a80a4856b153c15a43319dd219020e8c1d109310c462a9831084e749743ab4269873a05cc13480be843b079410e827284d31154134865f066117be7d385ef0cde19c48ca45efa33219d48cb421d84de485c90a85ef04390e2610a83710f15048e0338122858b1c74162423d871205ac52e8a95022e1104106808b0479270e0cb8c2291a30274538423d95da234436883670c6e08f24decba9171223945d749058ade400a21ec43d063a15bca58473f8e7e0332284c4ef0a1203c4077888b8b46058a3d1c553117513fe106827d09fe033211ec86d10ea09243d0828b1e7e08f221ec43d013a1e8c0cf8c128f4710f46ef447582d214bc20e8f8d117621fc8e6863b08ea1eca21ec9c3033e270c21e819d16d2222c14a8117088202e40a2815d063e311221ec9c3087a14743d1443d938615544de809d033a2da41b98117030610f46e089c91586329c17b84d5104910f61b981170306022c5628dc31bb20bdc2c284ef034e49fc41987f7239a10f448249c3813a270c4e289bd0ea602740d08c2115fa0dcc08b81831806271c4e4c0a70031271e1b981170306022c4978bcc938b02745fa49bd937a02744d9948093872fd438e8c20937b02744de8bf4938314c42998afe937b06844d98afc937721fc7c649b390de114452649258c660d9c492497197ea1e8e0ce8b6886cb0d9431a808f0f4522e645c827f04f62f2a45ccbf304fa2f123a9c50719c91b9e38c88248a0f02742838bd5033a2cd430e8a9e85a314c4168461d8fa20c7408b861d0d1f057417a80ee8c3b0c7408b94c502ba025c050873a8a1313bc0b24507813a2f540cf8d00857b153c6438d3f0ea634920dec7fd10ed027604e81bd19ca47dc68041bd857a1a3c0de83a10ada4cc47f981370a1226cc53c80c11e6235e46b285071aba351445c8c8e8b7309f437345098d1e26bc0de450791ca32320dec2bd1afa187415e8507037a26ec2dc8d79191a0e2c28488e51ab916e61c58d63191214246ac41bd857a141c34793c3057a1a3c30e81bd1f1a220c3d48d79191a09940608971125906f60de8d6319121c4c2dc887f239a1f7c6b349bb879630ea147c87f11060a3ca2048ed91da356a2ebc5d71f1926de06980ee851f1d0c147468f857a2ab214fc68f053d187615e809d1aa5141e6be87131af10af604e82bd074218748e189b68247048c6258ed8878b329c1e28dcd1bd62da46c5820d06ca194c13e81690706141a4dbc96514d226da4dcca790ada0e84771808523623b624dbd33114f2033c1a594511889187615e861d13630e848e147ad974a2e1458e88e517551d4e26b82d08c3b027456144bb8ada0e8425d861d1db1141e3d68507262d18767e0861c857b02744d891f705790d6e71c8e6d19a20d6c73942bd857a37c234fcddf09b636da15ec56f0e5a1a7c4b280e5057a1b1c48591ab0c4b196431242bd8d3e0f344c682bd09aa1d4c2a988bb1b99142613e8508936302748fb8ac2934f136c2ba47fd900a1ff48e38574917b135c5c848538d621bba211cf8d084519fe3298dd08b671ac455b44238b722e0a1f1c41d28820a3e24f8458813b02741478ce4837b06dc5a0409d813a0a3c0de8a7901820df41d181a1084616cc385871d017e192c1f18b490296359c6478551083a19fa2d9c1a1266204dc1d0856d1fe617d42d98d65169235bc0a580b91af6)) (q (ReplayFast.packedGroup 6 0x371220fcddb0e42394a147c111010206a4a448e611c22084c715841f0a9e10746908f8d0cb20a3a20fc1690426027420f8cb51a260e2c10682a91c59107e2a788bb18fe20946914111810206a4a448b73172a107c0888b8a883f509422980c1165a065c5bf411182222dfa163c27b047b0c244ae4111917a154c45d8575165a20c42fb91cb083d02060d49489010206840888721062208f41638423087e084c73789db190211d465b443f8e42385a212cffd10d9108e390831119a238649ad8771106652142ba42c782861c846b7423d8e420c4411e8213058e103e369810708ca135c0b48575106220cc3e7877105e24d6424284331a2222ec70742c7847a135c3908311058e20cc2ba42c78ee2389c9ad8cde847b084c04e4111847a37c43698553058e0444160d42902a203046de8cfd032e371a088c143058205a42078423193a32840888c7c88471fe4369935b0ede472c39a86b71b0a1b3467c440f9b72360c64d8cf707a326047c642c782860b040b484531b7a32846e3808f26b610743b787730ee21f3c3fd8833250e11cc2ba42c1813a114c6a6423d9be20b040a1823d0da6135c2a782c70aea22ec4198db9193a1dc49ad42c799ee31f42078cf88583050c11e86d30a9e180c2fb8127133e360c6c2840f192508f604e85f71a920b046a040818352050c11e82c7027e0c5c85980f101020572163c1a9291208f41098721058e2e745ba8b2f08fe2e02163c29109ae10945d6423d83525224109823d2852054406082c7173a2dd4597819717010b1e8f0854d058e2eb21adc20d0cb2065c197827b16bd0b1e26b83d0847b06a4a44821306b6050c11e8bad166a108c1638b4f08fe2d42211cb1316222c5c088c111032d0b1e1638423087e11fe4918196887f1a245b0435b828608f426b854f06b610962de890888470d7c5948b5f169e09ec184929a86b72c845ae8b6d16720cf618484250bfd08f604e8b4d08a617dc5a18b4105822cea0d4cbb303522b7c0d4823d067a17d4130cae108ca135c2a7835b02864e3c130433d847a06a419e8adf015b06840b4814309ae2b840a8872108a62ac42838a87154a2a5c46a887f01590cf60d48adf047a06a40a1833d06c31c845708465155a0d6e083818d15d10cf60d081690286141c4058a87154a51f456286d310da041c0c6846515c205442298ab10ff2235c54b43258c9e1bba130caaf15561f7c542423d94b206a64d7823d03520982132ce6f10c621b48e5858c83bb5214738810708ca063474341a98e420c44132816912e606a40ee833d09aa0c9418b813f02c50c960b48973013a1c841928b0310fe47341ad85a51ca10d6e4b9809d06b620e40668d9c86b71c844e2433d8ade0cf418b9002867b07743908311013a129419242bd8e4a4d4a0eeccc71c5e39744728e62835309944b9809d0e42041c0d491e128520c5c09f850d03ba3d1c1c58311057a119419e85bd0de50af6083818d057a3e345818e4483bb1c841ad84d708ca06340ee435b86b633420eec0c10e420c444d28e851c9633843fe827d0f56098c0ee93328353041c072831106c205a40d4838b0846135c19e86f310fe47344318da311aa333a211c31102d212942118d9f1996260423f4423820e11940c68e45058236ba0d4c1a909ae27241adc35b04fa39b20d4c4231d0a06a473644238622213c4d28db519c20e0c146820d04fa15d44188f7b04910c966608e291b32201c72642bd90fe1dc4a2093590836022c2244265935e25cc6908973013a041c390831104ca0af418b813f1e8e0274192809d08ca063469d42bd86220af426b905319da0cf421f8862857b041c15e8d1b0352345215ec2bd064b213c69542bd820e1194160818d19e5099669682bd1a71098611e839304c209942b693311fe604dc4d5426592e61c844de842310fe47341328b8f162a03345c94265937a108c44187a910fe473404e8325285203044318b1f04ca2e9a192c3b3090e21fc8e68863170e0c945cd426192e62cd211ec9af12e6027413081a11a02050c11e851d193e37146ed8dd91f1a21fc8e6881b293d14760a881a1020e14743598dcf08a2371a359cf8d10fe1dc427e451d9be63784228c4d7035108f60d08169013a08f46e28ddb08a226ea11ec09d0b7e06840b486b30a3a08f40bd8c9c8a3b147404e46b39be6363465586d110c60e0c146858284c325cc04e826116c62dac5b08b2510c621b44d791cb1f1a2db2130c973013a09847988b350d662dfc58a8b950cb2083413d832e8d673cc45d6868f047a05ec589468f841a09ec47e832e84c325cc04e89af04c22cd43478f8d16fe2e1c5898b510d2b09ec9a3468f910e1a3c3ee8b150d122d4a347c87f110e47343ee8863047a2d6c344c3090bfd180697b86008cb7135c427451d9b9a05a47c6887f11aa362a27ed34326b1114664f88d51b0d01a659a891300d1109627e85748767153c1d9432589ae22ea163c7d72396241a130c09d06ae33d45c48b2111e62d7459c820d051a0c2413d83b10fae1f643d2879f01de03c406080d31d32022c0528261135203cc0ef8033058e109432d42f7884623045954143828614ac8f694ab028614ac8f6852f0a662dec15082f7013a050c29591ed0a6614c4192845110be0dac18e90b30d1d11460a1852b23da2eca192c19f15fd0bde0a1852b23da) (ReplayFast.packedGroup 6 0x6be0d4823d0102153c0d7822704520d6c1e88423285208fc09f83c1019e0bbc0af84d5104a329a211cc9927e618dc047886d10ea472c3fd88ff073233aa1e8c08101f606a41148d93119a0f04620435b9b660f046f842298342089e11e81af035203ec040848304520f441ad848316d20f0448441af835208f407d85f7035e364c64c93f30c6e023c43a87fb0732365a0d7c5f7035202042418b58835308f407d80810766120c0d481af013a107c21182271a51108e0b48cd11c32108c696441f962e268459741af835208f407d80810766035c074808b199a385c0d78e34835308f429886d101f60204241854f042602741468363083e0e1c314887f110647343a1831102d21cc421b88d327e606a465d44379a220834659441f847a084c04e80fb1a7a08a47138cdf070608340b482a887c70834154435b90fe4734188cb7b27e62c7211ec0fb01020ecc188823d07c6084c6d182c187820b046f0423d862202042a7823d07c60d6c29982131b6250a411f813f0782033c177815f09aa15d441891cb1b9a3e34680435b87c608f418880fb0102120c1098b5b28520f045b080c1161e0d6c59243e3847a0c440d083d18102120c1e88b1d166a1a3c5ac43d18bee2d6211ec311010208f46d983c1862e172a11ec23d1be10c4618880811cde0ecea1280d3019e0bbc0a0836189d2057a188c0fb1d0e0c4410985330c52220c3a1887f0a9e0d846598cbb035232121b0c09d02d2235469d43118102120c5d5423d834208a60408483175906a632c88bb0a9e0f8a07dc081028606dc4b9809d047a03ec0d48d291ce23684113cb991c6a33340b483d0835302040a1823d01f61b1c1148973013a06dc0d4822707160c445ac88ff193205a40408973013a0d8c29886d110fe4734a0d86e50516189c7ab89b713050c461b185310d6218a443f91cd0dca1b8c313869312ee3fac46a8cbb06c232b2113c081036e050c4b9809d047a08a407d81a9062236cc1b185310da20a341c18bad19be05a4106941b0fa620cc43c86e50dc6189c3498977134e38320d4c6c706c634f40d48cf102d20d8c29886d1051a0e1c3588629190a21fc8e687310dca089c887436189b61e8a0d4c54f093a14c40d4887f110a473440286e50dc6189c3498977134e2c9a11ec54723c250a411f813f119a14640678993130e113c01582ef008d08a604082291cde03ee2b5814109d2119c26592ed01f6227c273422992e634ec04e81b71d0e2eac6d8816907161b4c146862910fe506c66e418583422d52088d20918f103ee2338840815f0d5c11e4081810206142fa836115c2153c0578e1301f6397c708811110ee201485c857482234fcc66140fb810206140578f310bea08a44dc836115c24cc40938a7901820e842b686d502e6050c79b811106de53141a980fb05e6133a1b0c081030a0e842b68ff3266204dc19ec0b901e1044626b854f013a14b41b0833d0766044456d8a8b0d2a2ad21d9cad11566481c9a3433d95422a0c4ce8a98845302040c280af0bea1bac1d940afa66204dc1d0856d1fe606dc2a581031e2a02bc22441858452061456f4229830a08a419e817b01390cf619e818508a60ece57084d707660966574825915b10ece0a18a8515522a9c0978aae867b0204081809d045206140bdcad9153e05ec574428f916e19643278a9c820733bc081813707820d2a081c39d0a72065408584370a2e040a114caeb030b02040db818504520a3c6908e111986397c2eb8e2a851f3984114c081030a0274099843f051e09941478081045210fc29681330622135c45d8dcd06de482462d428f810204cca428e49030a117c04e42298102061404e8133062206dc1148d211c260a3c19e89c5117632d219ece4f041a09ec20f8e2b08ea366a147ce63198e38bc70a9485025d08a60408185013a04cc1888443045227141d98cba8453110c0408185013a04cc18881b7028609ec106864904520cf41478e350cb20cbc6d0428fa90a11ca114c3a30ade1ca4106827b06fa14b426b828f08e611fc45d8e470d32090c4978861200e08a223fcd931c1e11d632c832e88e7392422fc2591d0d110e040843f830a02740998d2909ae346412c8d3a883f09ec1ab8309047a398c1218e14876714b445d825919c10cf613d8309268e17fc73984431c6d0a3e26b852d06790616174860301ae143428c813d026e02e43398185005509860a18c8c8353121c4848b2e815b0c245ac4081810202b454681a901760a3c565808f0c8a191c83640ad815a17d404081a92912098414743618a9e2aec0888abc815b020456f8081051e06a4a4483b3015a050c1b043b3815a06840a18507150e2a9455d855300ef01dc9ad428f94b202060d480810dd617d414783b3013a38440b48f311cbe107c4e28d211b36108e10683830551107e715812f19850ece14780810bea06a45b98b1516fe2e4c4e3812e851f0204375809d0bea06a4a44828f0766385c73789db196e271412c43b38dd60274083933114f2049c060854f09ae11940c683b30222391a1d9c09d020e135c232818d1c490a3e04085f5035252241d9828f16ea2c5c5cd89c710490a3e1d99331024e29e40608b7b170a044626b841d0aea20c43ff881308be3e3c28540818352020408881a1051e107c21187211c9d108e6dd8dd3284a114c0608cfb032e))) (q (q (ReplayFast.packedGroup 6 0x1b9c629412b825201a4095812f028a06745c841458aaa213a097cc1d15fa303c083818d0a020b42095c06902860512094c0db00ee0e54094866d18ed04a60348365184101de10780db00ee04a49fd814f025e04ac2aa88251bea237c708414f89de03bc078807f01421cec0a7815e841f04ac2aa80db02524fec709836f1d0e31dca0c8d3b1176391a0ddc061132904be06d812927f6050c6bd81431ab604bc6b2412b81b604a49fd8069184223ac601412981b601dc5d983d10642107c0948147071e4efc19b835505fe1aa41f1839c8253107c0ce841f073a0d945d980ef01820d7c35386e310e61edc43687790da205ac5ac83d711ce2eb41c2828d0d5e1aac31e8249025604a416f820f042206ec159439d873a107e034814317c601a457e8c21181e218c43b874509f90f8e1b2819d07af1a9c5d680790dc50f46034807286c315bc3929353045f01a45de4145828a2f8a112cc231202304a03bc36107a2155403b88251d0101de06d8077044a0e5433683d106c215543738c76844b0f442aa8361104a08bc2b780db00ee0f441b78e851cd6396c4e682251b5908be2b780db00ee08bc1e8855506de0d8429786350dce15d441991cd0e4a4d4c99383e31a460f5c48643e39d2a31ea1ebccf3139a34fa1e8c36100d223dc1e0c54f182501de1b0806902860f0403b8555033a0f443738baa87a320945d3407780ee153c57b8c0b13b6305203bc07715f61b9c57f40778a5e0f4403b8c1087a3276c3738c0c87830f042aa819d16961b9c5a343c197ba153c5f286e717c10d861b083d10286036c1e093fb1c22155406d93fb109e38921e8c0db06c24fec034814317b22fec6028bfd0a9e213a1e0d3fb1ab50e760a1814486c301a40a18361033a050c0348361028a0d942aa884f17210d960ce8baa86c32f8c6078c1315fa3084189c10708a105160ce8b4881b7051465381450626036c0a1856f073a0d9431b836114be192440d83c0878b2744077436180d205141ce836506c24fcc43a87fb0c6e036c1e293b10232193404588da878b1b9c6f5439d828a37ba1b2c145062637021b0c54f0aaa2fba0e8c63711f505160cf81d1033e05140348a708663051c8f34145833e036c1988069028a0d846078331028a01a41ce80fd05822ef49f98877100a21d43fd86370a5e0d9407881a7011613bc1cc91e702c6057c18381050b5e2fa20a2c0db066204ec0a2833c8783191439791a686c304641b043658a5e0f3c93f85030875053e0a785fc8663067c034839d01b60d9408c864d01160cc4610439d80d20c4c0cf8c0286cb067c03483131806521c60980690a9e23da1adc37b294d0cc69f9863710ea1fec1cc8c08840b0c6410243258c521a4c9b9431386262b0c189806906590c4e36280da858301a461042a982c6057427a812484534d8432f41398272261a113c2291cd107460348bcc83334d6c79d897e830b22e448a40fd80d2050c5f140db81b601a44b840db80d209a2040c08117ae067459e40d9824a05d407e4081833e0684579406981b601a406c80810ed2191405d81038c8e29ec83640e1a2163b6206dc06901b215bc322872f062503660c280d90ada0e847f98a791e621c84040806901b61b540b9814301c2066428f810307ae4b54772879d1db246c419841038a3e047424b8e931e4503860c2933101020e842b686d500d205cc0ab80e11e2a3cdc245886a81c3061406c933102ae15b41d08f87010213d4390812314f23cc42a3814301c246c477492d30c820742070ced904da226c309875681b3020403481850ada0e8406d80d901c229e206dd1fd02063cda06cc0d9030a089c0a1837700d24cc41d086d502e60bcc79740d9830a089c0a1837701020e8436a80d9266205cc09f813d05e63ba41a992d304360bbc24b40d9828601a40c28ae1044e52ac2a7808109aa29e42ba80d901b620c4177881326621aa42a38127027e12c4774846325a6126211fc72f02cd08f609f92e6844f061422a856f0e5d06662a3852908521d8a070c19909d2119c2b581410996151c0318efd01c1066627484670ad60504265839d0fc6018c06c8762830b06140cc80690102191c3b4856f0e5606f6322918a833301a4040856f030a1da40818725158244420c2c069030a06845618905064229f20c2c06914b103ee26d86b1064901a6040848301f63cc44d781850102120c1d980fb00d21bac4d78b99013a34a41c181691c2e33341f18e6e830b364c5ac8c991b2e06646d840698102120c07d81851e6201a411381bd047e2d6464c8d931b5a08f404784fe837b2d640d08d8a80d303ec375808109060ecc53c80cf26620d2c0c2854f005a02740608f31044e01a411f87ad055233746598cbb19b632b432993b709b606f2154c1690706083411e82a91c462394707423d9c4a382c74084db06c901a614680690789089e0408483076603ec3758a79019e4cc41a5802d01823cc411e823f044e34ea11fd33114f2033c1d0856d1fe60bbc1d981230dd63cc427a940f082a0c8425d423d80d23402114c4db1c0d089e2a78c851a6e342c0d7c4db05a106a63d68b34830b26bc07d4069834201a207dc0810766120c07d823d035206bc0c28227013a0b046c88da5192a2d54694816907160f8a113c5f71b4106160d781a9047a03ec04083b3090606142fb81a1083d) (ReplayFast.packedGroup 6 0x774730409f84be01a40388249278652bc1b680030a6634f45ea8cf10e420e4c04f828d1a520ed406780d3081e0c1c690822705c909261308069049204845fa42618ade09246f88dcd0e5a03941df8dea84bf1544461422f86da0e541da9245295e4cc42fa84bb0246056420a4227824e083a088c34b026101c6113807100d204441ca9245189901de3808ec300ee300a113c003033a01c40888069072a49141b683b50c262ef499882cb02b20a1a088c11100e108460398be2822301a40018121042101c6088806900e2069c1b69209189904460388003034236da038c06900e215bc9e6806900e203ee4a88211000501c60018069045e01c407d819d184503ee1b6811080e308bc001856f01f61c949a9807081f7154c03494af06da000c2998721241203ec11384a509b6319a113c5531c86089c45d40fb9a6e346467880fb1a5108be001822f034237c2117c0030422000c0d08553000614cc6808deb045e1292124c1a1000508be34f83b328ed08460ce949a841f13d44b3412194f24cc406989b4800701a49cf8069000604841ca924516110486001856f0e4a4d4c584409f929e24b203bc0ab2421000e0018077013e083c1178deb0aaa05ac03480a70b0a09dc92788270a560dd40c18211020a37040908def276e21b43ff84691b9904866818cfb0da218c49db812110da21d43fd881119f108be03b820f17e908466a38bd71aaa35446a587531a9218c42aa816b083a11a440087f7239a11e431d420f813e01dc001819f183a01a413b819f18062f54610875b1811027e04f8b6883af0d749e4409f84d201de034814b16d2027c03b413f87ca21e43ee827f0eb604d45a8409f80d225442b7894c80ef000c034814b12a201cc148807717062ea45998b79083a0bdc32c81970a5e220444180c111761efc3a19429284a11646d68b9709461284411407780d225440a5829100e6000c03b820f07ca075c436887909aa472c3ee82f7013e2c3409f91e6841f01a40a58b7a80ef01a40a580768007000c03491b916d1000e001819f00d246e457e4003885e01a48dc856f12a2253400141df8e1a24920ebc53b058906be2ab862a83531c544ab41a3893a242a09ac35706b504be38c8e7e82571354203410191d2236206dc0a30711033624e843c812b15544b6409382020a7a040c55d0785000e0348951031602ac111856f0e5603940408b6703462d8459287830ca61d6483a80950006024a040cba50ade1cac034895101ca2cd43f38b8480ef01dc0ce81a100d215bc5fb8951129a37b46e7806912a215bc6f9872b01ca0efa03bc07700d202042df8b6b174e067c57f8951170e2cdc2a8865304fe03342fa8f3114f24cc45cd8b5b0182049c1ad87d70fb61e943ff87bd0ffa098c230862b1046135c0ef87ae819b2cdc5d38b6b0ade1cac4ac8bae813f2db41ab8b3916ba09fc1ad408180e6020203bc069054201cc5b5819f0b1101ce4a8809c80d301dc0348073033a2f32039c07701b601cc3b48b1c80ef01dc0ce81af00e6036c3b48ba50256033443b880510ea1fec436863301b601cc04f85310da201dc2aa816b0aea04bc3b487ff09ea2dec5c281a9083a0e643e7808b01d2030406a80d108b60bbc24f940f092e057c5cc832110e222b2097c4f50ce204d4190812e813f01dc0ce809e80df01bc002409f813e06be06d80730ed22962095c21101b5027e03b819d00d2069c06d80730ed22e9406d812b035e0e5419083b5067201dc2aa80730ed2075c10485f9041e18cc066809f05a21cfc43a84d504fa215c0b28b99166a19ec08e810f0842192c1e441d78286036c039876900ee15541ca8321076a0cdc03481d717560b4426a889d050d075e1ca85c90c1e486c94681db05fa075c00a8011023a4af2108c073041f1da45d541af81b615bc15e812b81b601dc039819d0ed22c2203bc06900ee29c204fc54f035d01de0348c1d00ee01a41608bd511ca302203bc069183a08bc06d8077072a0c841da93bb00e601a404f82090bf2308431980cd10ea215c33d864b13120bbc4538165056a135416840fd91e203ba04fc22f01b601dc19080730ed201a44e080fd06be308406688770e8a201404f84f502ca041408e810f11e203ac045817d15f9027e06d9353072a0c841da93fd27760ce4039876900d227040a1809f02ca058c08e810f05de23c40ed8153287e09bc12f84670ad2133204fc4d509d20f042ba407786c2036a039c073198601dc0398a9080ef01cc66d809f01b64fec09580770aaa05ac039820f0a5a337465986d110c618c443688750ff6204465d420f909e3372095c07304c1027e03b819d00e62c7203bc069179a01ce0398adf00e62b9410882b30d3204ac0a180db00e601dc1078555049213bc3248633013e19148c3409f99de48c404f873b274e29f2159c14300e62ab2124cae10cb62ab2108c07315d1083e034807314e1053ea0b8ab682430484427412b80e62b240398069028629c4556855511be2ba2094c19d14e101de039806908ed01ce06d807709aa04a406d807300ee135426b820f01de053c078812b0642319a107c07709ba01a40d3412981de03c4094812a828b03c4097c12b01dd01ce06d807709aa01a407780f102560c84039412b91160592094c32118c501de09480db00ee0e54034812b27f619b45de855518e2)) (q (ReplayFast.packedGroup 6 0x20ec60440f595be2bac1bf855b10c621b48e584d10de5020e2a2811909e61c9c2be8517092501d607b938d14e203dc2b285450afe03dc0418ac30ab62ba4043849d15222b940c38337067201d427980f480eb0dfc404886d0ef201d453e41878c660a042ad816b0aca1b5404383970a8a12740b8932b030e46bc0458adf0216119434c85370efe490c20d820b133614a203ac39703ce0c6414d82fb05fa049c03a8279031d020e07b85650daa021c1cb8545093a05c41ba821504a61f1c8dc924f235e12cc00e81ed08de0604041921c84bf1a6429b817a847b000c635422f800633520c9c003182d021e07b942d010e2ab20bdcfe50dc5053e0018d72810f021c0bd80f7029e08bc08c8d20810f2ba40bd80f7029e4e3424e8087047a218c4368d3d1fb633c20bdc17b04be064c24e814f15d203dc043938d04c608bc08c89a304c1098e38586cb04c505ee12f849d029e2ba407b808702f5097e24e814f01ee021c9c684c103260a84363819704be08bc08c86491036376c6c38c9f1b8a4004403425f829e03dc260849d15d2021c11e8863120621b2117c5450ace21242b891ae832712740a78ae901ee021c2a284c1271a159c150837504a6493c2a491af003604f40c9806100c608bc12f42638e223982130cd9b015e39820bdcaeb0e2205ea12fc49d0d8e192440d819721d242c48b784a3234213dc0ad891705b644ca12cc4f302ca125c19192190405092644186f4810f4cc409b83a114f21b542a2856702e23cdc77391fd010e14a434584cf08dd08f63858704845f2bac388817b15bd053e53880f70a8a053c1d19427029e03dc2a283a315d208bc27b92dc845f0dfc0b58ae515be2a7c564871b04fe119426c83b7031a266408288291521089e0018d30841f000c96041a38a6e1a64219843507b60f1a0d0c5370d320bc48e6863b091210c41e3419f8c6618c464d414f81ee2ba40a78a6714c229bc3b4935114da29cc2ac86dd0e1a13ea0a7ca9f01ee2ba456193510ed2156c0a791b915ca2bac56f8a910a6e077a0a7c36315ca2bac10b8ace8253000c72a40f780062b8a04fc0031bc902760018e4080d3000c6e440199cf6000e04e81a1033e027c03480030cae04a2001c09d013e000c0d08a5901ee027c0018815013e000c0348019249e42e48dc948f15c2153c2de4129813a027c001832c813b02741178129013e01a41e5809f000629f2094c09f000604a204ec19f013e01a492781a30006089c00c8ae10a9e14c485a85751062472c04f806900060064570809d029e1eec57541a3844e2da404f8069249e000c1078657157e0064570809d158e299c0b589cd03462ac2107c09f00d2493c001801915c2153c298809d158e2afc54b84d711762af20d1c09f000601a400c8ae1249e2afc23284d723722aec1ba854f0a621b4411e8575154a20c4419811708821f3c8e682cd01161a4c28284310dbd067e0d18a58828702ac91540f7813e000c575809d833e027c0a186d504920e84107809d1e9e1bac07b8a79068a3fc439b4249813e000c07b8378833f027c001820f01ee027c124819f00d2083c32b809c833f083c07b819e849329440d08aa4833f2a940cf8a62847b153c04f865a845f027c0018ac2841f083c04f8003003208bc1ba81872172096456f422f813e03dc001873681ef068c07b9413155a03dc1ca86d5054208bc0b9856d2662083c1b680190f961ae4173812305e603fc76c882b079605647e38417050e2b22117c09f045e01a400c82b5013e01a400c8ae1091a2b3c5728477249e42d42ba8833239a4edc574422f841e46e423b4211862a4ff49df40f781ee0274150820f06da0e5404f80031e624cc409b856d1fe629e40b986d51222188c1a9874b099e08f207bc20f0422089c04f8003045e29c404f800300321da485c91b91c262b842a78acf116a2b7c4278aad282e110455b808b01ed08be04f800315c9089e04f800315d1084604f800308ed083e04f80688347027c001419d8bd60c0207dc5b315d5027e433809f0e164d4c53e40bf8da61b44743409f90ce1c2c3878395247a246404f87210339027e04f82971cde027e387809f017e1bac0ce409f813e246205fc1a301f61c4c38580bf26a631e20d1c70b1292027c48c819d833a1db207dc70f0e1603ec0ce8949183903ee04f8ba4817f027c2a7870b0ae6068c38f87170342067c30e8ba9013a115405f8a7926623cc4354864b0182049c5c18dad01f6208a0d1c09f034625c20eec4690efa265a0dac4650d4a0f3c3f08800834715bc38589490d59065e0d18df083230fc499480630321064e1a5819281f71f043e18743102e489a04fc70f0e164d3c4334077883a0e9c3fa88ee80e7189433f40718ff234141c18d8c8007027c034807312a2085403880030a6603ec1b694af0f96504c25e93c3060e302460e8beb0422300c20e8c210b7601dc31887b910ea303c27a933d0bb103ee03480fb00e50336a17865d036901ce039809f833a000a039c071000614cc0348249013e01cc3a98211236a30248e1831d019a0e548f28c23290e22ea04fc06900e2092404f8395045e49145de409f813e01a412493c301de03c406080a3013204440cb8c091386300a0cbc0c100d201c49e180030e42034c10781dd032e391c71583131c69065e7c6819710fe38942e78e1083bb) (ReplayFast.packedGroup 6 0x2bc70e8e3d024225cc698412180060d6413d820d0cb20b1c1978da6815f000c73d808f126224bc4c28da6815b02bc062822306ee038405682970242066c6108c1d0a7e1c6c14086330fbe21e43ee813517d604fc43b874510ea1e841408359011e08e40be82ad047504860b483590446231c0cd8bd51842061460e871b034103869c69357266226e409b80e0815b15945a48bab174a048459a935715fa0dfc0bd80ad0f2a2234353417b96922eac5d28121166a0a043198223031a1c6c188887510ae2c24a2285f90d050486319871b06fa09ec10688c904662d643ec938d0bfe2bf40b58998815f03140578e71173235bc0b4819b18264e349ab8da11a52235413d87d9026a12b473740af82424d5c9c680c506b202fc012817b02d202bc6be8e871a7a36cc730820d06120a349f28230815f0314090938d26ae05ec01281a326ae02bc385862d036902be9ab8567271a0d6411493db09aa08d416380af1a7508d66d8883f1b3508a69ab81b48347159c9c6844d1af6350c6b489310c52356c44085910e8235949b28d5682f70d645d68b4917562d6459a8711058d04fe6018229177904860628121027e0a5c05f835903363084611853f0ab21c4411a880f034605ec32f8beb26c22ef211ac53f09e615044468517046a300c32f8139021e2fac1928494846b14fc04793f310ee1d14996817c834308dc141413f918e0a5c05f813f033630846118bd5101e14fc388827b041a0ee49a18234827f13cc2a0888d0b02145c385819b1842097c6114121817e03145d68afd16922eac388826f02422cd45c2813f031b197c9b08b08827f05ac2ac822316f60c4420e853b10da1de48e587cf0d6a12a447180ee82431c442d48b8481c329e41d086d502e60382062c003018a04847388ccd173239940cd813f1825048600180c5031a2e7c66a8e7d0006066c0908c16831b06841ab80c504c606349c6856726ae095c7438db11a76252453c830904fe391c38580c12536155c32987d70ffe1af40d78e250b22382a12bd357271a05cc12b86d507424cc453c8137027e0ddc4dc80e18c02038212bc71b271a21943938db31a7a1b2c184827f076e39820c6c0c50342098c1328257018a0684131826505221594446871b0da2066c6048c0f0aae041c23281a3031a150c4994265963a2eb45d585650e36099457e938d26ae2d6459a827f268e22345c842658aca099459a8bab0e3622345c88863161221b433580ef0ef227445ac426584fe2eac44686490d4e4432131c1a1018a2e9414f826319ba048474342639d064d5c2b3938d111a25246d68e590e161a8a118c7b50fe50896375894c8343000c0628b49191a35f46b9819b17c604fe2cd89b52661031600186e904c61c5439382b5018a2e64732819b18264d5c3658d2904ca393a062c00304c60ad437487270e2a031409f8e7b04ae4d5c31686cb034104fe00186e90e4e04fc1128cd512a20a6c69842258ab20d5c38a938d26ae18b436580af19e2085c6c9413f80061ba439389470ab20d5c38a86e9027e0a8c0cd8bcd046221b48e582250cd62ef2118c863276e3b0c6078c030c4e08c49aa42a383362f5209fc7150dba085c43f819b239a2f346018ec30b3202ac15140c580061c5458e8bab173e03149c693570c5a2cd409f8b7a818b2c2438a8afd018a09bc3358b34818b000c57e8b9f0e2a09543f280c5034d0ad600186e904c61c9c5a48d7b1ae6066c5f193570c5a33946ad82b38eb6359214dc0e50351098e0018e751af20a6c6668b1d19ba098c388938d0ace4d5c64c888d015d097e29f835718122f547c6887f0ee247343d98693092a24ec07841a38a7e05a46078c03020e1194431886d10ee1f3c3a281a326b1095e0cd8c20836b159c446938d036a06869c6835703422e445ac825f175506d638587110fca0aca0d0c1690ab24e340da92c90a560ad40578cf11b26366c6cb8f8d020e11940d0887e815f05a41ab83810da60c2414686b1015e18a4978887f1102348439887bf04ad0ad62ac8e251b6234ec723896b1cbd06d626a84f7056614fc15a8cf11b26363c6cd8d970cb2041c0da42b586120a349788d211bfe38ac4c58e10856738946d88d3b1c8e262c705429b8dd21c9c07a8ba505360a7e0cd8c1c85371ba49c689510d8e36b469b80e51c864dfc7fb429783362f8a148c19b184509e61f0915e84df2d6405687e8818b2cd45c2939b0ca203144418743035d09ae606819b171d09a632793b507c2220c8b687430d621a946c9426383362f32130c0031916335c4318cbe8257264409591671241094e00186490bf644d20f6c0031c0906ae27d86b4830f01d4570888f01ed021e00183ae8107000c6d3407580ea50b407b4075955a021c03a870b035601d40418ae915861c4457540f581ea061c38d87111d05061e6f5870d1be103d67408e870e2a37ba041c0750e1603dc2a2826a80eb03dc043807506de1da4a0c9351010631dc63c8363187a097c6314083a82e01d607b807501061c9c561870514e22adc4ad8aea810703dc2a2942701ee159403a8545010e2ba456180f515be1a6455b8a7106f6195c04140f595be0dfc2ad816b0da21b540b884650d3214dc431886d0f9e106c29480931236020e55b8ae515220c243ca407581ee4e3403a808315d22b0c07a8c1d1846303c431886d2396)))) (q (q (q (ReplayFast.packedGroup 6 0x1141258cba830b0394328827f1b2e1b1c71a86b1223d04862768d970d8e0fc471a86b1035e4182069c59b26ae0394025865301a604842768e7107e209e2090c0d30096194c13f859b26ae03943bb8e2702420ecc49c8e60824339c41f883e1208610348b540d38096194c2cd85f926ae039406984ed07e2457c202904a81a720ec4418743009609fc2ae86530b364d5c07280d307e20a1a069d425018211841a891168187155c4aa40bf8e4217b440e80c10096159c06181850b2202fc004839303624e4c38580d31d0e39c43cd8e49175a389c730853b0aae05a409040d38716085c0698fa3125221fc7128e11239a218c8e18d5a842f38d44948e168363085c7388e350aba06c2134c635126d030e40e80c10012012c061862d2726085c7378e710e1a0a6a10bc0d30aae06c60d88bad1c4e25ec66f41b1871606c47128b7b19661c343c341b1871624a438681b112f62eaa069ce471c922e144958e0e81872074060800900961c2c14d80c31c8e39245c285591f460da443f8217239a383c3ef8ec31976189c8f440c38096002440e80c10e160a6c01283932982049c329938d026e030c0698e0d02ce3982069c04b00122074060829b072606449ab80e501a626ac134429b9cde2e647388e3506d215741c582170e921bc43c38e170c4e106c6668543278109a61c58269125237d2133c44507b2174a0d7c40522d900a67e08028830b159c350416f879e06120b3c167103206ba025c04b0536012c9ab80e50b364e342b3816f0a861644a1083f11a321b1c3278d2904f233a4124c6b1231905be133935702de4e34678416f80964d5c0728d19070e4d5c327855d02de0b5c40e8721018224a49cc870d0e860924695416f883a15743278387054e14d40c58715107624a443f8883018247343a1942507ca116402b833b12be05a40b781a50ec2031a19dd3571a550b5e3278387054e4d5c16b8cfd284a0304494870d1bdd0b5e20e855d0a6a3f8c4af42a7a6ae0094690404b8b3617d415393570096342a153c4f72871012e2fa9357009634a41f08d1880970a9c53c9357019e4cc408885f5024604dc2cd93571a2233bc3bb80a502ae41a40259092854f4d5c69d82a7085e4cc49ab85f502464e342b3863105ae45744468d1d07c2344a16bc3a1112e0b5c76c91b11dd218fa153d3570bea29e40609331024e0a9c1e789490e463404318853507ca21d43fd93b91a310a9e695893d1a350a6e9ab8d3c84cf4d5c68841b199be1c3466e41958326002409f414d8b2605320c4cc1d184218c46014177962218cc5be4175919e2f1c3198c0480fb23e46004053963623745bc402b864208f2006c00d069a05cc1c881a700fa00ac98a8270805700ac190800d0c2605cc029407d80560c840068613062e126c03e41718c66473c3ef402b87220cec1da400d86760e441da8321001a03540158189287100ae28a884504790036190800d0c4e05d40bb834d067605c476a802b00c6065412692d514ea3b041ea8ec4832b0c8418e8267031313dc11e40098e42002403ac07515c100260048189125a06c406985fc8313002404b80a1069500261c9836f0306062428691f9032a033c08a8008843f513c10f802a84bf0e7c10a82a7014e0dd40d18efa839b0a5c14d828104bd02c60e680b086af08a416f819b06ad073e05181ce84a721f4397836504a50ede04f813f075f066c0c94237846e18c411d43a780060d749e3400380063c821cec00312850a9600182a48733000c4ba4389800625021c0c0030bf50dfe0018af886f7000c6694379800636aa1b2c00327010d8e0018ce286c3000c641435f80062f421adc0031a650d660018e1e86af000c5d0434580063872197c00316ad0cb60018d88864b000c6d443138006347a188c0031cad0c260018cc88603000c71842fb8006377217bc0031cc90bc60018e66834b000c0d242e780062f7a172c00317e10b7e0018de685b7000c6df42d18006353a166c0031ae90b1e0018c96858b000c66b42c180062f2215ec00319710ad60018cb08547000c651429f800630ca14dc00318550a660018bb8852f000c6214291800631b2141c00316c909ee0018ba284df000c5a2426580062e32131c00318dd097e0018c6884af000c71f424580063652121c00318b108ee0018d0e8473000c5984237800634ba11ac00319fd08ce0018e748463000c6b0422b800638f2114c003183108160018de883c7000c60d41dd800638820e4c0031a69071e0018cd8836b51ec3344029914a182a00bc01727c2068c0da88a51d6e093c0ff839703ce0cdc01441b5840a072400b93e103460cdc0f38397063200a601492d105fa485c0a39388835b1c9c9b18724802f005c0538186802f079c00b82450632080200bd3e108ae079c10a8397035a035400b82eb05321ae41a9921507e61daa0d6c643279e4b1c11581c707e6171410141a3842a4fdc90241a18abe07720c6c4eb1141061631a8645228905f636b86d903c505ee2e487ea82cf155c23284d907c212ba09fc003173d00de01a83ff29761d3491b80370aae06b447085350243119420e930d27310316056809e80ef05a429e8076815f109c32f40ad8006031411180ad173e0ddc0018e65015e39ec111819b182e1bac7988167135e34c49c0870b04863872057c0031cfa1ab46b9819b182e) (ReplayFast.packedGroup 6 0x2ce059802509de263205ac23505b6081417d892b050502ce00a809d806e0652042c015044900de01b8951045d00de00a86eb0d5a035c00c80b30c0600dc10282fb285204f409b832d126225bc16d403785d2146437580190c660d9c00a86ad01ae0a0401b808504f6027437288790fba50a41e68379073a0ec204ec5370a760c440ee80a92505021601b82810c0600643198367002a1bac356872b01ae09540c5813d026e06943c084e3010a20ec43f91cd01d61b9405280b91e150216065907a806f02cc00a86eb0d5a035c00c87df10da472c01b883b060250a43148244806f1bac30180150d5a035c00c809d018604f409b896f03b9005600c8015016a03941528085025e00dc392900322420c5413e829e816b021400a83930169021600a8213010a074a061c53f011e06a205ac0d7016a180a01bc0150b4e08ba00ac6eb002a3cc45344015847a00dc00a80e107264914117401594f2033c9988015029100de004813f072608f406181cf0dd6054401b822b0ca6044201bc17307261b5453c9331039e08f40618ed9238a0bcc0a883690da205a42b687c90e1603041b693bf06a6082c1a2870110da00dc12293e5046100de32986d102d218c4380841d10da078437c87ff0bf21174101824120b600dc871415184ae194c92283590c8a09a416240c3839e29e406086eb0012192c061813f0222095c162835901c225ec0a8855705e1044608881ed06890446088808483db20bc11740c380324e4c385823d0e420e4c8e281cf14f20304115814f05ee030c1a241e183c23b0a00ac0151359073e375822681c31bac113801914f203040e780e1045618cc1b3800903da0e0c19787df10ea1e849a193f883db18cc1b3820d04fa1e1c2dc826f0f4e473473b86e083a71c9407282a5231d0216385812f010a243a0e7c393238a08f20dec5610db906de306891d0c2506c628790c8835f019ca1c41a98c62181c38041999a32193c69e4197854a468a0cac87d0e5e259411286c7054a039410791aa832314fc11041858a22181209ac3ad1295046e2b286be805300a4151827f06c1044638582ed10f903863858455010a1bac2ef40858da215b41d0870b0e0e192c36a818b02e61e4c43e819501061bac9c984b902d20da4113822f0182021413e820d07064c5c145828d06a60dac0a740b58e4a400c05a83ba81b30b7c13f835a808f44840148361038e06a4151402984fa0a0411a40258052011c012821301c90096014802501b2084c1cc40d98052009439586ad231d011e012802901a60e4c390819101de035c1cc80e522be412c1ff9146805300a406980250ada0e843758a7926620b2c79885f514d23fcc7c380cf026e055c1c680d9067a03141da84f906da03840528047106e074a070c37b0c8a457482483ff22890366375802513622532014c02501a600a41658a79019e0e343758f3114d217d406c8165008a0a1c10084ba81b30b2c11285f51e621bac19084bb050d02fe53c80cf071a17d408d8115018900a6069802500521c84229887d0e560e64072919f20c610248ab4029804a00a4038c72500974d4c11e4029804a1ab43958029018a052c0db837b037900a601286ad0e5600a406994bf2652058a014c31f0479009606c84ed01a602fc014804b04fe00942cd935701ca01c41f8807301c21c540888e351f46220c42b868082231c5441d887b235903862768e7104f2392206cc0d3017e00a4025827f004a01cc012935701ca445c2cd802501b20fc49ab80e52202100c81540738ca21e6a012c07314f2033c2fa82cb0b364d5c2b38949004a04d42a28579015a22fc0b2831f0c26409c07090fb081a43f2070c403080a444a039d331026e166c4d540298b3601cc9988137135601cc53c80cf0bea4d5c2b3802909e604d42bc8948805302fc01480731bde067c32280d30bea0b2c9c6915d01c23b64774921b0bde1004201905881c3192c9ab807312921c2c05f8def0052012c0708c25105e3102070ca79019e4cc409b935702224e34534859b113651440aa80e1030a0dda014d3c30051059e32981668053034c01280730b364cc409b82eb14f2033c9ab85f505960e842b38949005204d42bc8286826b4cc409b8a7907421b540b9813506663b6209ac17323621a2c9a04073a6ae039405f804b00e64e3406c86c7231a04ce48581971bc10366276813281a707b405f8db703da034c2b383a11fe64cc409a813701b2061605c8848826b07b40c2813501a6012c53c80c11bf6382c1be8b6f0f0e4f0c65641859bf607b406985f5017e02b453c80cf26624d5c08880c10096073c0c28b711c0632bc4be8df6830b1d6c6fa41358e36382a069c1ed00963834626865126ae03940698dfa82671e5c4204121884a1f7a06cc59b0ace15142fe81150fe21702069c55d0da64e3405f804b1b6e363c13f8715107621fc44387dd026a355ca16831f16de05a40698777131a478c6fa8e011bfe107429a944c81a7363c2768e010d8e0922038c59b271a4d5c07280bf0096034c6f8807300e2373406c84ed07e2377c48586c726d503669c680bf1b16159c3bb8dc11006377ca1288410182143c494870b0af9034e0698e490b364e349ab80e50096159c38a8651005e04843bb8185064e0ecc099898d10821bfc19a83411c562e146b2850f0a3e036470781990082)) (q (ReplayFast.packedGroup 6 0x105c06d8e0681c30e7c9f440db8f320a1a06bc53f047214dc29d83130a4e08ea038c0712385026607880ef01323daa06ac02b0197482c038c39500e101de104823c804b14fc0d44009804a0e0440d8009101e0aec03b80d50a8a209c64685451ab635e46b492dd09ee05bc6ab40778702206c004880f057605ac6bc8d7b1ad214dc2a19421015a02a4413846b191a11942ad86330efe106c22440259aca002440783811af635a429b86d101962d241b480d708d600949d485650dda1c8c64684f70b32355c6ad863700ed035e2b184ed0b024f6c376870b1ab635f46bc864f0c620882065caad0012203c2af816b070235ec6b485370da24cbc2a293fb104e022ca108d5b191a11ac20e863724f900966be8381101e35ec556802519ca032c01780791a86323438581211af100966bd8d690a6e1b3c6a194af191a077c0684009870200249ab8aac80130e042b38d691af63394012881d0e425304060846b024e00246ad85911af2355c0b38d64801300940048b4902d20e046bd872108d620740608d651ad211946bd85370da210742ab881f0e861af406840258702159c6bc80d71ab616440128aac81af35e440d82b31af503560cd8b4881a335e474086991cb10326276815e8167036c36a839f1e9e03f2050c12d05e1025e08b837308820b24064815d012e028419f806509c9024e1cf8346805f1f2c190802f072201b410a80790e46263c1b6941309ee03c405180ef11e207640dd8411053a093428d8270805f01e4385802f28260e4403682150e46263c3e5836d01664d5c077800d01aa1f341a9809301a2035c0af80ff05e614840a940d7912607dc182824a81a3034410a85770af203c429480ab0c42167421640b389e602cc3e5821506da150406b856308ce4f6c249849105860c842dd40d780f202cc10a87230722035c07083f9072202cc9228613050d0386059821506da01e43918391248a504c27980e101ae10440e140e189e6158c9ed85bb05b1035e139821c816702cc2a084f3219502fe741937f1b5902ce05980ef01aa026c17740b38166043c08e80b591e203aa059c0410166044c4bc80bc81671da4a4e40af816a31da03cc3bd06424d5c2c084ed09ee247c309807880db01b438592b2810b1a9c5d5407985ba069a036c0bf00da1c8c959406d80f20214859806d1d01023e2cb94ca810b01e404290b300db023c036839106720db434b81ef0d86165c2ed860d10b22252047c06d0722079c9df83390d2d0216065806d017e4d5c35480e1017e4d5c03686a9010a21b48e58e830d6a3072042c447027202cc66d407980f2032c05f806d0d5202bc0428bab175a1ad443f91cd10c61fbc5c84085815e040403686a9010a3a1c35a887f0fee52bc66e808f1c4a035c63b408f8c6a023c29e93ef1c8d0216057810100da1aa4042887f0d6a0c5c8598147066e1a1463c4085817e47343ef8ec30c4e1fbc0658863010a050c66140af820201e405f935700da1aa457e8c23015e02fc9ab8c210fbe3b0c5e6862702860622057d35710da472c0574101817e032c9ab806d0d521fbc070ce811d0630740d58e5881af02fc2a1806d0722079c18a93bf0672500442c9215040e211494640afa41a302203cc17f18e205fc05f93fb01964d5c03686a918ee2ef463c8079015d032e05f935700da1aa43e880cb01ae2d245f193fb02fe04049a888ed00f231e206bc0cb07221f44385923d1691032e18b80bf26ae01b435487d10f960ef438587231af2032c6468d7d1af21aa435a88511af5033e27b814481972f945e18be70fbe21b48e5920d17b502fe11e933b04221c9205acc630d3230ea057d3b718a502169db88631c2101b618b8397260a01b41de92bf066e0ce417f84d326ce049c06080af027e1c2c3918ba5175a2bf40428b84815f02bc74080af077a02d411987231d0502d6057806d257e0ce49b380c1072e0cdc17f812709a60ef438587cb072e336c60e863d0ef6473421380b3a7e6197c71140af80da4afc19c936701820e5c19b82ff024e134c1de870b0f9617540598bbd015e021431e877b239a1f7c65d40af877a02bc11587231c9102be03685d50f964afc1cb833705fe0ce42699367077a049c06080b30e1602d43918cdf018602bc62b40b580da175411e40b38e16391c0598085184102ce00c87231d0d021617193d880db0ef41cb92bf066e0bf417f826d00da163c074406da57e0cdc1b683550e16192c0368723072e0bf40f38085013b027405994b318a902ce3198631184d02767118c2d0c6e31ca042d357072e0bf40f380851c4631d46398927177502169ab839705fa079c9828085163a30bc6188191176102169ab839705fa079c9828085013a2efc5778bb501862eda04ed2fd10fe1fdc8e6809d1d863ae4582409d98aa2c2c3648c5c810b2c3462b8c7b0186317a036d2bf072e0cdc17e805d83ce08f201bd125224e0ffc8174015802a00dc065809c806f032c01b8015010a01b4362805c806f005401b8085008d01b61bb823e80bb0214322837b002a00dc014818b004a03141fc902902f206943c2874f008e0e842b68f31017e4cc40918ff3105a423487f90d70062017403640478e561ab415280e5008d021601b8019002a4f0c042814b0166032c05680b4819702cc00a8085006e1ab439583b3054a03941c086492351) (ReplayFast.packedGroup 6 0x7dc0c141ab83da0c8a0b3c0f101de057c2fe80630821056632386452311046e1b5831b238a0714a4a81f526f502462f2807b8c26006c3054043809e4b64767403f8cde046200dc01b0b9217142e38609000a00fc08d92530232083c0bb8037055e010c42a80550cde35e4a4a91c50e4d010e2e480050b8e182408d9253041e006c01b82af0b8a05dc08c822d007e010c0e986f700aa19bc11987230752059a02ac2132095010e2e480050b8e182408d9253041e006c01b82af01221e3c42d85c502ee04641168231007e16c4354868700861a6c238800900f652542bb80550e11010e34382af0d3611c400483490085047e112901c8237006c2e48200807f172400d82010b92001400d85c50b8e18242d89253007e02441078177022204643c686db0cee08b442687b105120a1431c83ab04aa186430b912c823307bc878411183be4532048c005007e083c932803680f71cbc08f838080ab09b430b403d80660244932403b8722046c1da88552405007e0198110803706ac0fe85c90b8a1824002803f007605dc23687890cce056430481fd03561724002801f02b600ec2e3820f007e17140bb846d0f12199c02a879124d20624849801b0079015681990db226e3b3c4448217228d00ee00f815b0b9200142e3848f007640cc8a490911162429201dc01f07be056c26a85c9000a17142e386090b2601548c3820b0076425202ac1fd003e123c02a807b0b9200fc00281ab02230244236407b809e013484f4055803e056c2e480050b8e4134808803b2025007e2e4803f000a06ac0fe85c50b8e18242cb85b10472044400f9049208a11b423d879124d20f7400dc119003603da00fc2390462034c86f917308da1e243338ecf22ea4c548408055003e01ec16a85e10cee45e49668202847308c48a2903321b611b43c487910cce0c0c7679147262a4bfc83f423184624504819818b226d08c611880d303124562118d03d02f641120bbc1772289089686d818921b9084e109914682b340cc81e901d02b2222410bc2550c2d06ae2e485c70c120014878910d035644140f7848f214200ec0ad908a8077120401d41dd80960a94890412183ba43ea088d04d01a645da00dc119085e07f42e485c50c12001408882230ed622a4452800f0f12199c10b82250036056442a8617073e211c1ba81b50c860484962401b8b2a164ca52925f0ac6006c21684b70af508962ca859303564414811818921f2529492f9411096d085e30481190222229421785930a8a1504321925f03de182421781190b8e164c452864324be083c2e480050446003c3c4866703fa17140ac8617108e0dc415d415982b240f480e90c7209505660c482131d9e4372088c5c9085e04442e285c70b260564217864683df408c0c490f882b305dca52925f05b24adc0378a8c82330c7c30485c503de0464112823102ed04662e48005023207bc30481110b8a171c2b182d9047205dc10784390c6218d40ac8d6b042e010466280a7024a13b40aa91f0842f085c1588189202108e630482258b260b4a0bbd15d031241220acd00f031241a208cc1ef064208e4304811103fa17242e285c7063252940ac86310c6a37bc05693b3198a046412c415982ee05640ad8225212a001449a820e82ef05dc820817b20a908e62e2804b0e5e462c118c6310031089680a8189215107be18c82310466182408885c703de18540e98225017d07be11885c70c12083c1198565111a0c7c068407b83de411486f822d050a01ec12d9175262a4202118c609022208cc2e386090b264bd4112c2d91cb1087627b86630821085e84982b122c1084e0c4915e84230624853420fa2c241340c49148841b454c89f818b207507460e8904120aa05ec81c41d182ee45440c5913c82ef034c0c49168807f0014948803f2065001e0038c6680a7014c58e863502ed067e6f7819f194a18cc0e88e22841745cc8ae94992159080e8bd914d01a641420f7c1ab2209079e02581e7046507b679883b683cf0dec32280292239078616f870110da1ffc4a28068821b043405641dfa0a206248b241dda04a062487941d9831605ec80f41b5866a131208fd1c306d60cfca4a82c9023e06d20e1c1c31155074e8a591630312413a0e7c1fd03fe148a0e1c75d023906de2769228800300040924007800e30f20d5d02301a643c20a8c15114d506a6025872f216d069e2db80ee834b0fe494a419987f20faa069c40901a5065620580d283231014069418b8806034a0c4c3ff01a505fe1fe80d282f70fec06940ad874602b20bcc5eb02f5028e051896082eb0044a1c4173a94a04aa0b7c5370a7e09920b5c3690da2160c3ef41679af20d246524151957a066c52b414b842a0db41c88352827304e457241498486193c131407d82ea01f20a1c0ef01ed04f6225834e82730a3c45b8653154502d617580b480e722bc0398198826f06dc0954037806e034a011c023003a039a095c12b0832034a097c0d30c2604aa025c04b10f9048e09682fa80971c2c02540fb81f62b82090c5671f0e4b2208ec41305ba034a089c28701a504461e780d282031594391859881a7069c56480d31c0d036e3cc80db0832050409581a6811317c404440ff94e23e7c0cd8a5a81fb2ac455f8ac514a6167c55240eb937e29c206dc1e501d61e6420b80db034e034c56440eb8f32))) (q (q (ReplayFast.packedGroup 6 0x1241cf8003010e006c02581e50042405c8558051003e016c857404d84660054026828105ca048c196404d802a0b04163812d061100860259051000600f4023804903ca00141cf808703fa006c012804b004244a4028801f00b644ba010c0150006021c02481e9007a054c07c8047000a0e7c00d8025009601340288021003e426402dd45f03321902026c003007a0794025916480430ab401982331e661d343a8926710ba05b4140830e800b000c043804903d2011c01e81fb03fa009436a804b002a03dc002802102a603e439790ed211e07941569103205a0134166809700690136025800303f6001411980331e661d34026926700b64472026c06500050086001808703f600140238049007a009402582330e5e40b4851804d006601ac010874d24ce016c88e8065a8be176c41a405b8c5e18cc0e04049807a000c04381fb004a17ac2fc823301ee4944014804900ca01840028069027e0314150872f046600a4025902d214600cc03580210e9a499c0b881be807b000c04381fb03fa006c01280470bd6012c119856900b6182c397877524a200a427784b5205a43b40248065000a4e842f1803d2245021e0018ef5028501a602580f701d202a41bd86450e5e447201ac01506ad009602380030bd603dc01281fd03e2097c0d5402581ee00d413b802501ad016e39780cc804b03dc9e1805b000600d40f4804701ee02cc07b8277027e012c11980f1118a02d4045813b015a37bc034802505b5016e001815d006a07a402380f70166231405a810f04a500d607b80030057005404c4027871e4722010c015045202841924003806a00ac0014017846609f41174003802e00d4183804b04660054397800303ce00a4013805b027e008429f8633074e027a02dc6c501ed009e183804b002a03dc14883570a4e021a001c0350e5e005c183804b0466005407b8003052203641ab946b010d000e01a872f002e0c1c0258233002a000c3138027027e3b0c43691cb01ae016c11a82e5037a081400a82e5046a04fc2e2804b046603dca3c80c503c2058418582ab05b5016e29f804b046600541d3827f03dd009e2e280f706ea029c01380ca800703dc0018375014e093c013d2790305000e183801501ee000ca5a81ff00b5000e09f8233002a02ac001802703de09fc0eb40ab827e012c1198015046a0b940f082da802f00d40258233002a03dc055823d003607fc09a94b5049e23d474d8017011604fc1b680470e5e03341ab8027021a00940344135803204d411740cd873e033209ac035015608cc31981350096462a09ac23d006a0c8439740ab860e17e40258233002a03dc31385c501560a4414c813504c6052433e92fd10fe4734761813f03be14940d1945f0c3e50720a4c149046504d62e280ab026a40642d640ab8b8a03dc05581350b5a4f0c1f94135829a176c04940ab8b8a02aca2f86410c3e50740ed40ab81564f3402340ab90964f8201ac0350b8a02ac1008135033a07240a681dc839303dc0558201039200d20eed23524f6176c30f809303b71994023419d81ee02ac1008035033a072612380f0833b04d411980350c8a03dc05582010372012c00a80f1015204fc1ab8021027a07ba09ac0f70156080401a819d065203c2055c03501ee02ac1f480f0815700d42e2801501ee02ac09a86450d8a016a09ac01500b6032e07b852504320fda055c0cb24c600d601a8201047900d607b8035278603dc01a813510de012c1198015015606743978357004218cc8c5419d8f8a0ef209ac5c9026a03da01ac5c901ee067401a83bd0e4a0e541da836b026b4c3c0ed4035833a17e41bd804b0e5e439c88e905f026a37bc16d82a30a764fcc43a87fb10ae01a40258233277200d4270867a833b012c11980cb0e5e0d140ce8297052218c44a5419d81960d1407b872f009608cc00a93d103920774129836528d6067489741dd81ee07b41cd801706ea029c41382510a1a4b9410c882083930d14397804b046600540238019002e14ec318822721ce447413f825d05ca0b4449f8204838f04840ec80d3204106763188356815703c40558ef683334aac3814197827e00541d740d7802a016a063c0c70f65011e00c809f06ba005407b823300961cac0e3804701ca06641cc819d04fe07241af80d70442189c33a8237296a065c0e281ff06c644c20e3c72b0032027c00a81dd0326012c07b8233033604fc13b81c70c664474322814d19de0cac2c39259066a0ce408588f104e9071e0e3820705790776119809f002a03dc14081dd0406078a0eec0150326027c11982810096006407b820703ba0af2103c35d01ee16ac43f91cd1d72066c09f8277040e11048fe8260821b09dc086420781ee09dc05482b48407071c0eec19b04ee04fa0cec72b0339073698c80ee834703dc39581cd06ea029c8dc81df034644c20ebc53b0466012c0eb4087a1da0c7c043401581ee005411940458402081c0229432833b0e240ccc0e503b905fe1738107181d0236309831900360232063d2130bb90236040819d0c150206309801b2435015e5678ad906d21c3475c887510ae1fec43687ff239618c4368853d02d210742d5864f0aba009490680811f1a4e649dc87cf0cf61164046817f094e015c0638655033107de3f6801b0c2506ae05981aa83df08d40cd835e83bf029c1ba88f50b9a) (ReplayFast.packedGroup 6 0x12c00c40ada14a08448094023a63649b418e80ac8027225c795400d81de037c03f800d01c6004c01181311ed64e7c07080e901e60574092804d02c503ce19080e081d30c6c9e840e1801a037c03f80e700c6184c00dc0470821003606f836d005e0e4400682152572006c0709019263d038610a839125624064465401ba19e0034017839101be085495c85e5003605f40a592a70f960c54a2b868d013e485a06fc36d1d4e00bc915821501be092c15c88990e7207fc2da883d0bca186c0198660802f005c8c04019a94a4e1c00c40d7897e0472003c6c7000d034e02380ef0096184c08e8063262a0fd402d88970be600fc05f8018800f001c00c403f808e00fc44a80ef262a047201fc047012201ec2f4803e80b312ac02c4017802e458a01cc091010200e407a81108163035c0954009901e066c004401f803e03340e8866f016102de2f4807a816302c4106817b016d00fe02a803f02ed00ee03a803b01f50336066811d01a6225c97a40d38096034c06bc07b0bd208c2069c113004205ca066c89700f502de0c49056816345ac10680d3208502b68f1947a803b00f400e40a3809600c2049c18701d5022639085f5014d00ee03580ea8003024c01d83ed0bd20a5402e8021018a012c04280310a2a02b4044947302f21724263860d063e4fb40e581c50e8e3a34058842b043e1bec000408980ae012c05687330076029401880b301260fb42f482950042031405187750e7a475c18f8f4b01860a4c3a384c7238202ec10d80892509028e02580ad0bea031475985a08077024c2f4804b0076184418f80a28077012c00d80c5016a00ea051d27102c5024e025809300361044097409380ae012c05a84c90bce024c9f684110c21024e062804b00ae02d4265814102aa0514075408b80ae01ec04088b28043012c0428031004a022c06c889700f6008406b80928043012c042802501b20174045889700f610442e28137066207d43228eb70a2602d405980c502c603340939273004204ec02580570b46028c0208181048e02dc1009495287e1dd2010c03101e22b3c5728a7114b22b6400881a1006600840cd8d0081b3012c095408b80960594183815f028e050409d81b300621c2c04280250a56017431380c50256171475b8645112e183430580d908220c8418f81ff098e4a1419a889101160bac56780fd057603fc43a87fb27de0542049c057009602940aa80c109be04ac06c80930c8903667958321014d024e02581550182137c1d2805d018a00cc45193310d76024c46280ea81270c8c092812b0b8a07f4049802301de03aa06bc15b016a0c7c0aa805709960fb445f81cd14f903561358dd4807721042d040038076000a064c0c90005033e10e8002819b06dc00140cb831a000a063c101000500be0178002818b223c00140c3819e000a03cc07900050306a0a8002816b06c400140b3830a000a056d2db000502ae133800281531bb400140398072000a053c75f000502969ed800281431d54001409f8ba6000a04dd3a9000502669b18002812f53040014095903a000a043d42d00050216a108002810750240014077a65e000a038d2dd000501ae9c6800280d34ddc001406590d2000a02ec7ef0005016e222800280af158c00140518aee000a026c4f30005012e276800280931504001404789ee000a01ec565000500d62b3800280671c8c00140318b02000a015c57b000500a62a28002804b150c001402181c2000a00ec39f03ed00668a5904f032a460200bc191209d00565728a4f14fe015c540401195ca2964574805715d5003e07d815880130214004400589e2000e00180f70d8a000c07b939f0c8a0dec002804b0e5e462a002c003000a470c08b8395035a0fba002c00301ee4fec06a864506f61da402586490702469c39283950cda08f2001c13f002a0dfc00780d50006012c11980f7003208bc002831700da089c09e81b900ed001603880150326020c1c2804b01aa08bc1198019029e0a340b58227010600540c9804b01aa08bc11980190fbe21b43bc80f70456030c1a28005078a0bda002c083029e0a3402580d5045e08cc00c87df10e61edc1b480f70006026c11e8321000a08240f481b9114e04a41c08107056d003e0cb809e800b22ac001c005000617ac03d805d000a000c2f5800f0fa2505c18b801703e63cd400e80110551005e002800f00060c5c0f5801701aa0e8c16a802106f61914875902928a60c343a84021802a03dc07880ef0046029200bc22701aa005a007c0030466003c014802b01ed003e001872f02f2012c0d4902d0066514c3a6923724ce43dc2e181a5001e10bc11181e6803f04840e381d921dd001607b80f1004a000c2f580870036182c07b8005003e1c941ca91c303fa19b4010940f0b4603ba010c0f70a120e040458127027e012c00a80f701de030400c87b3004221b40bf8779012a063c1c28082804b000c2f580870036182c00280f7003e1c941ca866d03fa470c0ae8163020a13d4078838101160064010c13f009605bc063401f81ee001400193531dea03ba002c003009608cc00a80f7008e1b540128087003607f40fd803d009207a4002804d0e5e007c0f2901b213a42ec860815301e603e484480311e661d343b283650542025c1678109006a08bc23886330d3a176c869401f804a00f4002804d008e)) (q (ReplayFast.packedGroup 5 0x69c002c0930007002c0018047001a00140358095015603942db801e800b003c04280070016039407181390009003e00b831706420c740038013001a210c9558ee90106026c32081d5004a02ec0074017862e001c006809f01f6000c02383210c26006400b40078006011c006801b06420c5c0698613018e001a00dc003008e002c00683bd0066006c0e180ef0d220f4c00fc07300a9006e00d8003008e184c06b815c8037002c0018047001a055c07880ef012e01fc00d86131ed60ef401984c3000d006e00180ef02ae011c00683a303861a4403d8037015a17442f58059023d004e001800d005201d4043809900ee0dbc413810b27f6056c05c90b301a603bc03080448017000c005809902b60d0a005c01b001651140098a7c80370e44001804700f6184c04885eb24065062005c003009a002ca0986488017002c0128083001a1b1c0099413003603ec8c8401b8006013415d80138016000c023804d001a031c0369413005e247c009803f029a01ec08e40138c921b1c009400b8006011c026800d001601b403c94130066033432486c7007e004e05f80d12321002e001804707220134008803d00664c040fb93a30c92191405d8a7b20de41ac836800b20e1000e001812a800b19e48414003801a004c0118003071e0c5c213814502ca01d43e880270bd6001403d400f80de2a42002c00502ea0492001c013004600340168321028a058c001801f001e12f400d401f828a024400f8ae48007003419081450046027c012804300f602442f5800300e603ec8b6906103164672021c32102ca058c07c800d028a01d400281750036433c092402d802610443094023801a008c3638ee900664d4c2c540238bce003418b90b302ca058c1de836d05f200cc016808f0c19004e05b8023002500b63e880448047003403a8015819e03ba009c5e9001a004c3b38162802702dc00681af0642008c05085e9063a00340af9469248d003606c800d009602d4045400d80ba0364065804b0e42004c06181cd01de02a4010831d06420c5c0dd906507ce254c060800d0e7600b4057809d234a446c872804320b9004e0c380d900ce0c7419083170192028c065801312a61c8402b80af0166005402d839500d23f1c0da8616816703cc963809d016503262f587990e7a51a406440a380ce0c8406580a30066005408a8098816703b4839408580660ef2033c0cb009605940b1813b00ce015c05a80b3018a008453e808501be040a042c11b030242fa033c5130109006e02380c30036037401a8393014a0ed41b6800f813e003a00dc047012a059407c815300ce006a06fc0bb0082073405e4019808e) (q (ReplayFast.packedGroup 4 0x240038ade8013000400580090bea0042003c00115c20004572800b159e0f94436853b0da2002456c800100162b3c4b4816914b10016002800700550036000818700022964000819b14e1002e0028007014900260008186800b0014000c0070256001c0018001009201c2000c00b000e02c4078800902be01040b381cd006203bc0a280030112032c01080c1014e104400080bd0d821bdc03180e7039e0c8a004c00701620734077814501e2000c2d180db00be002c37f80cb004204ec06280010e760bac98786490012206c0cf905d21a2466c8aa90e5212e013c2e181f8801319240048007000600340cd8053163a466c8aa909708fa0354140911a801b001c607807d2336455423e90968017001c00a80b0800b00d40024007800e011c025800300161c9c007800d01de035c0488081003a3b6417a400d808e002c0018727030e003404880811db203aa007c003000e011c005872700a20e6c0fb80d68017002c02380030072003608e800b800e011c25f40078006002c025800d0076011c00380b70102074a006c00b000e011c03d85eb016e184c0408091011a012c0018119015a074c08f8055017e04cc17080730502043464c400b800e011c03d85eb016e0204048808d003a046405681d3023e0afc02a4007823a011c02585b700ca) (ReplayFast.packedGroup 0 0x60004561800115d2000400680050092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30464 : (runProg 6 (evenMask 217) (s30464,get4 s30464 0) p30464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h68 h76 h80 h88 h98 h103 h104 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,Z6701,(R u1 Z3 1)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4631 u103 103),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1826,(R Z5281 u120 120),Z1826,Z1826⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z5776 u60 60) u124 124),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,(R (R Z7145 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1216,(R (R Z4798 u8 8) u20 20),Z1216,Z1216⟩,⟨Z2156,Z5425,Z2156,Z2156⟩,⟨(R Z2865 u40 40),(R (R (R (R Z5869 u60 60) u120 120) u124 124) u126 126),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z4211,(R Z7656 u88 88),(R u65 Z452 65)⟩,⟨Z1410,(R Z5077 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R (R Z5539 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,Z6232,Z3258,Z3258⟩⟩,⟨⟨Z715,Z4428,(R (R Z7806 u40 40) u104 104),Z715⟩,⟨(R u29 Z1557 29),(R Z5166 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5653,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3469,(R Z6488 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R (R Z6820 u68 68) u88 88),(R u65 Z27 65)⟩,⟨Z1091,(R (R Z4684 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u45 Z1880 45),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z5810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,(R Z4008 u8 8),(R (R (R Z7335 u40 40) u88 88) u104 104),Z284⟩,⟨Z1307,(R (R Z4824 u8 8) u126 126),Z1307,Z1307⟩,⟨Z2197,Z5458,Z2197,Z2197⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z5988 u68 68),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z502,(R (R Z4244 u60 60) u124 124),(R Z7684 u88 88),Z502⟩,⟨(R u76 Z1456 76),Z5101,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2323 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3289 u60 60),Z6358,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4495,Z7830,(R u16 Z793 16)⟩,⟨(R u93 Z1595 93),(R Z5185 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),(R (R Z5695 u60 60) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R (R (R Z6540 u40 40) u98 98) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R Z6851 u68 68),(R u65 Z66 65)⟩,⟨Z1128,(R (R (R Z4724 u60 60) u124 124) u126 126),Z1128,Z1128⟩,⟨(R Z1948 u40 40),(R Z5364 u20 20),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z5831 u103 103),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z300,Z4123,Z7538,Z300⟩,⟨Z1348,(R (R Z4855 u8 8) u120 120),Z1348,Z1348⟩,⟨Z2225,(R Z5490 u120 120),Z2225,Z2225⟩,⟨Z3044,Z6046,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z545 76),Z4326,(R (R (R Z7741 u40 40) u98 98) u104 104),(R u76 Z545 76)⟩,⟨(R u93 Z1490 93),(R Z5119 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5587,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,Z6408,Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),(R Z4538 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5208,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z5722 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3577,(R (R Z6570 u40 40) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z6879 u68 68),(R u65 Z126 65)⟩,⟨Z1169,(R Z4770 u8 8),Z1169,Z1169⟩,⟨(R Z2002 u40 40),(R (R Z5399 u20 20) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z5851 u60 60) u124 124),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4172,(R (R Z7607 u40 40) u104 104),(R Z349 u103 103)⟩,⟨Z1380,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5508 u126 126),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3180,Z6146,Z3180,Z3180⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4364 u126 126),(R (R Z7773 u40 40) u104 104),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u29 Z1506 29),(R Z5140 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2398 45),(R Z5627 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3386,Z6446,Z3386,Z3386⟩⟩,⟨⟨(R Z957 u20 20),Z4588,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1770,(R Z5243 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z5742,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3632,(R (R Z6612 u40 40) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3707,Z6706,(R u1 Z8 1)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z4643 u103 103) u126 126),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1833,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1833,Z1833⟩,⟨Z2670,(R Z5785 u120 120),Z2670,Z2670⟩⟩,⟨⟨Z244,Z3892,Z7214,Z244⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4804 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2161,(R Z5435 u103 103),Z2161,Z2161⟩,⟨(R u113 Z2921 113),(R (R Z5922 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4220,(R (R (R Z7662 u40 40) u88 88) u104 104),(R Z483 u12 12)⟩,⟨Z1414,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2310 45),(R Z5547 u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,Z6252,Z3263,Z3263⟩⟩,⟨⟨(R Z721 u80 80),Z4447,(R (R Z7810 u40 40) u104 104),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5171 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z5658,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,Z6500,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R (R Z6824 u68 68) u88 88),(R u65 Z32 65)⟩,⟨Z1101,(R (R Z4699 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 Z1906 109),(R Z5320 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2738,(R (R Z5819 u103 103) u120 120),Z2738,Z2738⟩⟩,⟨⟨Z288,(R (R Z4019 u8 8) u103 103),Z7365,Z288⟩,⟨Z1315,(R (R Z4830 u8 8) u103 103),Z1315,Z1315⟩,⟨Z2205,(R Z5462 u126 126),Z2205,Z2205⟩,⟨Z2999,(R Z5996 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z524,(R Z4253 u20 20),Z7704,Z524⟩,⟨(R u29 Z1471 29),Z5106,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6370 u40 40) u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4507 u126 126),Z7850,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1623 16),(R Z5189 u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2517 113),(R Z5700 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z6548 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R (R (R Z6858 u40 40) u68 68) u104 104),Z88⟩,⟨Z1141,(R Z4730 u126 126),Z1141,Z1141⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5375 u20 20),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),Z4132,(R (R Z7542 u40 40) u104 104),(R Z323 u8 8)⟩,⟨Z1354,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1354,Z1354⟩,⟨Z2236,Z5494,Z2236,Z2236⟩,⟨(R Z3049 u124 124),(R Z6064 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z550,Z4335,(R (R (R Z7745 u40 40) u98 98) u104 104),Z550⟩,⟨(R u93 Z1494 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2362 109),(R Z5600 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3341,Z6416,Z3341,Z3341⟩⟩,⟨⟨Z922,(R (R Z4544 u60 60) u124 124),Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5217,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5727 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3586,Z6580,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R (R Z7001 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z1190,(R Z4774 u8 8),Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R (R Z5408 u20 20) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z5857 u60 60) u120 120) u124 124),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4178 u60 60) u124 124),Z7630,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1394,(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),Z1394,Z1394⟩,⟨(R u76 Z2272 76),Z5522,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3211,Z6182,Z3211,Z3211⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4387,Z7777,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5145 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2420 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3422,(R (R Z6456 u88 88) u98 98),Z3422,Z3422⟩⟩,⟨⟨Z968,Z4599,Z968,Z968⟩,⟨Z1788,(R Z5250 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2604 113),Z5746,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3641,(R (R Z6620 u40 40) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R (R (R Z6756 u40 40) u68 68) u104 104),(R u65 Z19 65)⟩,⟨(R u29 Z1051 29),(R Z4659 u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5296 u126 126),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R Z2678 u124 124),(R (R Z5799 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z269 u8 8),(R Z3983 u8 8),(R (R (R Z7249 u40 40) u98 98) u104 104),(R Z269 u8 8)⟩,⟨(R u29 Z1267 29),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2183 u98 98),Z5442,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2942,(R Z5968 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z491,Z4228,(R (R (R Z7666 u40 40) u88 88) u104 104),Z491⟩,⟨Z1440,Z5093,Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3268,(R (R Z6262 u40 40) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4460 u60 60) u124 124),(R (R Z7815 u40 40) u104 104),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z5674,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z6512,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z6839 u68 68) u98 98),(R u1 Z37 1)⟩,⟨Z1111,(R (R (R Z4711 u60 60) u120 120) u124 124),Z1111,Z1111⟩,⟨Z1930,(R Z5326 u20 20),Z1930,Z1930⟩,⟨Z2748,(R Z5823 u103 103),Z2748,Z2748⟩⟩,⟨⟨Z292,(R (R Z4034 u8 8) u120 120),Z7395,Z292⟩,⟨Z1327,(R Z4838 u8 8),Z1327,Z1327⟩,⟨Z2212,Z5476,Z2212,Z2212⟩,⟨Z3018,(R Z6008 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z534 u12 12),(R Z4277 u20 20),Z7729,(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),Z5110,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3317,Z6378,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4520,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,(R Z5193 u20 20),Z1628,Z1628⟩,⟨Z2522,(R (R (R Z5705 u60 60) u124 124) u126 126),Z2522,Z2522⟩,⟨Z3547,(R Z6557 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R (R (R Z6862 u40 40) u68 68) u104 104),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),(R Z4755 u8 8),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5383 u20 20),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2796,(R Z5841 u126 126),Z2796,Z2796⟩⟩,⟨⟨Z329,Z4148,Z7558,Z329⟩,⟨Z1358,(R (R Z4874 u8 8) u126 126),Z1358,Z1358⟩,⟨Z2240,Z5498,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6086,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z557,Z4351,(R Z7749 u98 98),Z557⟩,⟨(R u93 Z1498 93),(R Z5130 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2384 45),(R Z5604 u120 120),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3355,Z6424,Z3355,Z3355⟩⟩,⟨⟨Z927,Z4550,Z927,Z927⟩,⟨Z1729,Z5230,Z1729,Z1729⟩,⟨Z2575,(R Z5731 u103 103),Z2575,Z2575⟩,⟨Z3595,Z6596,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3875,(R (R Z7015 u40 40) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1196 u88 88),(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),Z2136,Z2136⟩,⟨Z2847,(R (R Z5861 u60 60) u124 124),Z2847,Z2847⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R Z4184 u126 126),(R (R (R (R Z7644 u40 40) u88 88) u98 98) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1401,Z5058,Z1401,Z1401⟩,⟨Z2279,(R (R Z5529 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3234,(R Z6194 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4406 u120 120),(R (R Z7797 u40 40) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5155 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2442 16),Z5642,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3452,(R (R (R Z6464 u40 40) u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z984,(R (R Z4611 u60 60) u124 124),Z984,Z984⟩,⟨(R Z1813 u103 103),Z5263,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3649,Z6630,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R (R (R Z6798 u40 40) u68 68) u104 104),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R Z4667 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R Z5305 u126 126),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2682 49),Z5806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z3992 u8 8),Z7286,Z276⟩,⟨(R u93 Z1292 93),(R Z4817 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u98 98),(R (R Z5451 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2965,(R (R Z5981 u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z498 76),Z4236,(R Z7678 u88 88),(R u76 Z498 76)⟩,⟨(R u76 Z1447 76),Z5097,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2319 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3278,Z6288,Z3278,Z3278⟩⟩,⟨⟨Z776,Z4475,Z7823,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z5689 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,Z6532,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R (R Z6843 u68 68) u98 98),(R u1 Z42 1)⟩,⟨Z1118,(R Z4718 u120 120),Z1118,Z1118⟩,⟨Z1943,(R (R Z5348 u20 20) u120 120),Z1943,Z1943⟩,⟨Z2756,(R Z5827 u103 103),Z2756,Z2756⟩⟩,⟨⟨Z296,(R (R (R Z4039 u8 8) u60 60) u124 124),(R (R Z7514 u40 40) u104 104),Z296⟩,⟨Z1335,(R Z4849 u8 8),Z1335,Z1335⟩,⟨Z2220,(R Z5483 u103 103),Z2220,Z2220⟩,⟨(R Z3023 u60 60),(R Z6022 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z541 76),Z4314,(R Z7734 u98 98),(R u76 Z541 76)⟩,⟨(R u93 Z1486 93),Z5114,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2336 45),(R Z5583 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z6400,Z3324,Z3324⟩⟩,⟨⟨Z883,Z4531,Z883,Z883⟩,⟨(R Z1655 u80 80),(R Z5203 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z5717 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3569,(R Z6564 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R Z6869 u68 68),(R u1 Z102 1)⟩,⟨Z1152,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1152,Z1152⟩,⟨(R Z1998 u40 40),(R (R Z5392 u20 20) u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2807,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2807,Z2807⟩⟩,⟨⟨Z340,(R Z4159 u103 103),(R Z7577 u88 88),Z340⟩,⟨Z1367,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1367,Z1367⟩,⟨Z2244,Z5502,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6126,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4358 u60 60) u124 124),(R (R Z7769 u40 40) u104 104),(R u76 Z601 76)⟩,⟨(R u29 Z1502 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2394 45),(R Z5617 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,Z6436,Z3373,Z3373⟩⟩,⟨⟨Z933,Z4568,Z933,Z933⟩,⟨Z1735,Z5238,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z5736 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3615,(R (R Z6604 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3879,Z7103,(R u1 Z195 1)⟩,⟨Z1200,(R (R Z4789 u8 8) u20 20),Z1200,Z1200⟩,⟨Z2144,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2144,Z2144⟩,⟨Z2858,(R Z5865 u120 120),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z434 65),Z4195,(R (R (R Z7652 u40 40) u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨(R Z2289 u124 124),(R Z5534 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3245,(R (R Z6204 u40 40) u104 104),Z3245,Z3245⟩⟩,⟨⟨Z671,(R Z4415 u126 126),(R (R Z7801 u40 40) u104 104),Z671⟩,⟨Z1553,(R Z5161 u120 120),Z1553,Z1553⟩,⟨Z2473,(R (R (R Z5647 u60 60) u120 120) u124 124),Z2473,Z2473⟩,⟨Z3460,(R Z6476 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z1017,(R Z4616 u126 126),Z1017,Z1017⟩,⟨Z1818,(R (R Z5274 u60 60) u124 124),Z1818,Z1818⟩,⟨Z2628,(R (R Z5764 u103 103) u120 120),Z2628,Z2628⟩,⟨Z3674,Z6662,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,Z6702,(R u1 Z4 1)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R Z4635 u103 103) u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1827,(R (R Z5282 u60 60) u124 124),Z1827,Z1827⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z5777 u126 126),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R (R Z7148 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4799 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2157,Z5426,Z2157,Z2157⟩,⟨(R Z2866 u40 40),(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z455,Z4212,(R Z7659 u88 88),Z455⟩,⟨Z1411,(R Z5078 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z5540 u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,Z6242,Z3259,Z3259⟩⟩,⟨⟨(R Z718 u80 80),Z4435,(R (R Z7807 u40 40) u104 104),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5654,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3470,(R Z6494 u98 98),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R (R (R (R Z6821 u40 40) u68 68) u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z1095,(R Z4687 u126 126),Z1095,Z1095⟩,⟨(R u45 Z1885 45),(R (R Z5311 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2720 113),(R (R (R Z5811 u60 60) u120 120) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,(R Z4011 u8 8),(R Z7342 u88 88),Z285⟩,⟨Z1309,(R Z4825 u8 8),Z1309,Z1309⟩,⟨Z2198,Z5459,Z2198,Z2198⟩,⟨(R Z2996 u124 124),(R (R Z5990 u68 68) u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z503,(R Z4247 u126 126),(R Z7686 u88 88),Z503⟩,⟨(R Z1461 u124 124),Z5103,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),(R Z5570 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,(R Z6362 u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4502 u60 60) u124 124),Z7839,(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z5696 u126 126),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R Z6542 u98 98),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R Z6852 u68 68),(R u65 Z67 65)⟩,⟨Z1131,(R (R Z4726 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1949,(R Z5368 u20 20),Z1949,Z1949⟩,⟨(R Z2783 u120 120),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z315,Z4124,(R (R Z7539 u40 40) u104 104),Z315⟩,⟨Z1349,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1349,Z1349⟩,⟨Z2229,(R (R Z5491 u60 60) u124 124),Z2229,Z2229⟩,⟨(R Z3046 u124 124),Z6050,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4327,(R (R (R Z7742 u40 40) u98 98) u104 104),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),Z5121,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),(R (R Z5595 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,(R Z6410 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),(R Z4539 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5209,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5723 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3578,(R (R Z6572 u40 40) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3856,(R Z6880 u68 68),(R u65 Z127 65)⟩,⟨Z1171,(R Z4771 u8 8),Z1171,Z1171⟩,⟨Z2083,(R (R (R Z5400 u20 20) u60 60) u124 124),Z2083,Z2083⟩,⟨(R Z2835 u120 120),(R Z5852 u126 126),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4175 u120 120),Z7623,(R Z350 u103 103)⟩,⟨Z1382,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1382,Z1382⟩,⟨(R (R Z2268 u12 12) u60 60),Z5516,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3181,Z6154,Z3181,Z3181⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z4367,(R (R Z7774 u40 40) u104 104),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u29 Z1507 29),Z5141,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2409 109),(R (R Z5628 u103 103) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3403,Z6448,Z3403,Z3403⟩⟩,⟨⟨(R Z959 u20 20),(R Z4591 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1782,(R (R Z5244 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R Z5743 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,(R (R Z6613 u40 40) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3708,Z6708,(R u1 Z11 1)⟩,⟨Z1042,(R Z4647 u103 103),Z1042,Z1042⟩,⟨Z1834,Z5292,Z1834,Z1834⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z5786 u60 60) u124 124) u126 126),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z3979 u8 8),(R (R (R Z7230 u40 40) u88 88) u104 104),Z247⟩,⟨Z1254,(R (R Z4805 u8 8) u103 103),Z1254,Z1254⟩,⟨Z2165,Z5438,Z2165,Z2165⟩,⟨(R u113 Z2933 113),(R (R Z5923 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4223 u103 103),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u76 Z486 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5086 u20 20) u126 126),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2312 45),(R (R Z5548 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3264,(R Z6254 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z724,Z4451,(R (R Z7811 u40 40) u104 104),Z724⟩,⟨(R u29 Z1568 29),Z5172,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2494 49),(R (R Z5660 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,(R (R Z6504 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R (R Z6825 u68 68) u88 88),(R u65 Z34 65)⟩,⟨Z1107,(R (R Z4700 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R Z5322 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2742,Z2742⟩⟩,⟨⟨Z289,(R Z4023 u8 8),Z7369,Z289⟩,⟨Z1316,(R (R Z4834 u8 8) u120 120),Z1316,Z1316⟩,⟨Z2209,Z5463,Z2209,Z2209⟩,⟨Z3012,(R (R (R Z5998 u40 40) u68 68) u104 104),Z3012,Z3012⟩⟩,⟨⟨Z529,(R Z4273 u20 20),(R (R Z7707 u40 40) u104 104),Z529⟩,⟨(R u29 Z1472 29),(R Z5107 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z5575 u126 126),Z2329,Z2329⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z6371 u40 40) u104 104),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4511,Z7851,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1624,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2518 113),Z5701,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3542,(R Z6552 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R (R (R Z6859 u40 40) u68 68) u104 104),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R Z4731 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5376 u20 20),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2787,(R (R Z5837 u103 103) u126 126),Z2787,Z2787⟩⟩,⟨⟨(R Z324 u8 8),Z4135,(R (R Z7543 u40 40) u104 104),(R Z324 u8 8)⟩,⟨Z1355,(R Z4869 u8 8),Z1355,Z1355⟩,⟨Z2237,(R Z5495 u120 120),Z2237,Z2237⟩,⟨(R Z3050 u124 124),(R (R Z6070 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z551,Z4336,(R (R (R Z7746 u40 40) u98 98) u104 104),Z551⟩,⟨(R u93 Z1495 93),(R Z5125 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z5601,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,(R (R Z6418 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z923,(R Z4546 u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5218 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),(R (R Z5728 u103 103) u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z6588,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3868,(R (R Z7010 u40 40) u104 104),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1192,(R (R Z4776 u8 8) u103 103),Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2839 u103 103),(R (R Z5858 u120 120) u126 126),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R (R Z4179 u60 60) u124 124),(R Z7638 u88 88),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1395,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1395,Z1395⟩,⟨Z2273,(R Z5524 u103 103),Z2273,Z2273⟩,⟨Z3228,Z6184,Z3228,Z3228⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4395,Z7778,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5146 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),(R Z5636 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3427,(R Z6458 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z970,Z4603,Z970,Z970⟩,⟨Z1789,(R (R Z5255 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3642,(R (R Z6621 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R (R (R Z6771 u40 40) u68 68) u104 104),(R u65 Z20 65)⟩,⟨Z1065,(R (R Z4662 u60 60) u124 124),Z1065,Z1065⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z5300 u60 60) u124 124),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z5800 u126 126),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z271 u8 8),(R Z3984 u8 8),(R (R Z7257 u40 40) u104 104),(R Z271 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4811 u8 8) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u98 98),Z5443,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2946,(R Z5974 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4231,(R Z7667 u88 88),Z492⟩,⟨(R u76 Z1442 76),(R Z5094 u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2316 109),(R Z5559 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3272,(R (R Z6264 u40 40) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R Z772 u80 80),(R Z4463 u126 126),(R (R Z7817 u40 40) u104 104),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5176 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R (R Z5677 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,Z6518,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R (R (R (R Z6840 u40 40) u68 68) u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z4712 u60 60) u120 120) u124 124),Z1114,Z1114⟩,⟨Z1931,(R Z5335 u20 20),Z1931,Z1931⟩,⟨Z2749,(R (R Z5824 u103 103) u120 120),Z2749,Z2749⟩⟩,⟨⟨Z293,(R (R Z4035 u8 8) u120 120),(R (R Z7493 u40 40) u104 104),Z293⟩,⟨Z1329,(R Z4840 u8 8),Z1329,Z1329⟩,⟨Z2213,(R (R Z5478 u60 60) u124 124),Z2213,Z2213⟩,⟨Z3019,(R Z6014 u68 68),Z3019,Z3019⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4297 u20 20) u120 120),Z7730,(R Z536 u12 12)⟩,⟨(R u29 Z1483 29),(R Z5111 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z5579 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z5197 u20 20),Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3550,(R Z6558 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R Z6863 u68 68),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R Z4757 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1989,(R (R (R Z5387 u20 20) u60 60) u124 124),Z1989,Z1989⟩,⟨Z2797,Z5842,Z2797,Z2797⟩⟩,⟨⟨Z331,Z4151,Z7560,Z331⟩,⟨Z1359,(R Z4875 u8 8),Z1359,Z1359⟩,⟨Z2241,(R Z5499 u120 120),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6102,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z564,(R Z4354 u120 120),(R Z7750 u98 98),Z564⟩,⟨(R u93 Z1499 93),Z5131,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,Z6426,Z3357,Z3357⟩⟩,⟨⟨Z930,Z4551,Z930,Z930⟩,⟨Z1730,(R Z5231 u120 120),Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z5732,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3596,Z6598,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3876,Z7028,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1197 u88 88),(R Z4783 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2138,(R (R (R Z5413 u20 20) u120 120) u126 126),Z2138,Z2138⟩,⟨Z2851,(R Z5862 u126 126),Z2851,Z2851⟩⟩,⟨⟨Z406,Z4185,(R (R Z7645 u88 88) u98 98),Z406⟩,⟨Z1402,Z5060,Z1402,Z1402⟩,⟨(R u76 Z2281 76),(R Z5530 u126 126),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3235,(R Z6196 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4410 u60 60) u124 124),(R (R Z7798 u40 40) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z5158,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u16 Z2454 16),(R (R Z5644 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3455,(R Z6470 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z985,(R (R Z4612 u60 60) u124 124),Z985,Z985⟩,⟨(R Z1814 u103 103),(R Z5264 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z5752 u126 126),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,Z6638,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z6805 u68 68),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4671,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z5807 u120 120),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,(R Z3999 u8 8),(R (R Z7312 u40 40) u104 104),Z277⟩,⟨(R u93 Z1293 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u98 98),Z5455,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2970 u60 60),(R (R Z5982 u68 68) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4240 u120 120),(R Z7679 u88 88),(R u76 Z499 76)⟩,⟨Z1450,(R Z5098 u120 120),Z1450,Z1450⟩,⟨(R u109 Z2320 109),(R (R Z5564 u103 103) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3279,Z6350,Z3279,Z3279⟩⟩,⟨⟨(R u16 Z780 16),Z4476,Z7824,(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),(R Z5181 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R Z5690 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3519,(R Z6534 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R (R Z6844 u68 68) u98 98),(R u1 Z43 1)⟩,⟨Z1119,(R (R (R Z4721 u60 60) u124 124) u126 126),Z1119,Z1119⟩,⟨(R Z1945 u40 40),(R (R (R Z5349 u20 20) u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2757,(R (R Z5828 u103 103) u120 120),Z2757,Z2757⟩⟩,⟨⟨Z297,(R (R (R Z4040 u8 8) u60 60) u124 124),Z7521,Z297⟩,⟨Z1341,(R Z4850 u8 8),Z1341,Z1341⟩,⟨Z2221,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2221,Z2221⟩,⟨Z3037,(R Z6024 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z542 76),Z4315,(R Z7735 u98 98),(R u76 Z542 76)⟩,⟨(R u93 Z1487 93),Z5115,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z6402 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z900,Z4534,Z900,Z900⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5204 u20 20) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z5718,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3570,(R Z6565 u98 98),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R Z6874 u68 68),(R u1 Z103 1)⟩,⟨Z1154,(R (R Z4766 u8 8) u126 126),Z1154,Z1154⟩,⟨(R Z1999 u40 40),(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2809,(R (R Z5848 u120 120) u126 126),Z2809,Z2809⟩⟩,⟨⟨Z343,Z4163,(R (R (R Z7589 u40 40) u98 98) u104 104),Z343⟩,⟨Z1368,(R (R (R Z4881 u8 8) u103 103) u126 126),Z1368,Z1368⟩,⟨Z2247,(R (R (R Z5503 u60 60) u120 120) u124 124),Z2247,Z2247⟩,⟨Z3169,(R Z6130 u98 98),Z3169,Z3169⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4359 u60 60) u124 124),(R (R Z7770 u40 40) u104 104),(R u76 Z607 76)⟩,⟨(R u29 Z1503 29),(R Z5136 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z6440,Z3375,Z3375⟩⟩,⟨⟨Z934,(R (R Z4578 u60 60) u124 124),Z934,Z934⟩,⟨Z1736,(R Z5239 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2587 49),Z5737,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3618,(R (R Z6606 u40 40) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R Z7117 u88 88),(R u1 Z200 1)⟩,⟨Z1203,(R (R Z4790 u8 8) u20 20),Z1203,Z1203⟩,⟨Z2150,(R (R Z5417 u20 20) u126 126),Z2150,Z2150⟩,⟨(R Z2861 u40 40),(R (R (R Z5866 u60 60) u124 124) u126 126),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4196,(R Z7653 u88 88),(R u65 Z440 65)⟩,⟨Z1407,(R Z5069 u120 120),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z5535,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3246,Z6210,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z682 16),Z4419,(R (R Z7802 u40 40) u104 104),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z5650 u60 60) u124 124) u126 126),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3462,(R Z6479 u88 88),Z3462,Z3462⟩⟩,⟨⟨Z1019,Z4619,Z1019,Z1019⟩,⟨Z1820,Z5278,Z1820,Z1820⟩,⟨(R Z2649 u60 60),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3675,Z6690,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,Z6704,(R u1 Z5 1)⟩,⟨(R Z1039 u68 68),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1828,(R Z5283 u126 126),Z1828,Z1828⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z5780 u60 60) u124 124),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,Z7168,(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4800 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2158,(R (R Z5428 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2893,(R (R Z5871 u120 120) u126 126),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4215,(R (R (R Z7660 u40 40) u88 88) u104 104),Z459⟩,⟨Z1412,(R Z5079 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z5541,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3260,Z6244,Z3260,Z3260⟩⟩,⟨⟨(R Z719 u80 80),(R Z4439 u103 103),(R (R Z7808 u40 40) u104 104),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R Z5655 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3471,(R Z6496 u98 98),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z6822 u68 68) u88 88),(R u65 Z29 65)⟩,⟨Z1098,Z4691,Z1098,Z1098⟩,⟨(R u45 Z1886 45),(R Z5316 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2731,(R (R (R Z5814 u60 60) u124 124) u126 126),Z2731,Z2731⟩⟩,⟨⟨Z286,(R Z4015 u8 8),(R (R (R Z7354 u40 40) u98 98) u104 104),Z286⟩,⟨Z1310,(R Z4827 u8 8),Z1310,Z1310⟩,⟨Z2199,(R Z5460 u120 120),Z2199,Z2199⟩,⟨(R Z2997 u126 126),(R (R Z5992 u68 68) u98 98),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z510,(R Z4248 u126 126),(R (R (R Z7689 u40 40) u98 98) u104 104),Z510⟩,⟨(R u29 Z1469 29),Z5104,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z5571,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),Z6366,(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4503 u60 60) u124 124),Z7843,(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1617,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z5697,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z6544 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R (R (R Z6856 u40 40) u68 68) u104 104),(R u65 Z69 65)⟩,⟨Z1138,(R (R Z4727 u60 60) u124 124),Z1138,Z1138⟩,⟨(R Z1950 u40 40),(R (R (R Z5370 u20 20) u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (R Z5833 u103 103) u120 120) u126 126),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z320,(R Z4128 u20 20),(R (R Z7540 u40 40) u104 104),Z320⟩,⟨Z1350,(R (R Z4857 u8 8) u126 126),Z1350,Z1350⟩,⟨Z2232,(R Z5492 u126 126),Z2232,Z2232⟩,⟨(R Z3047 u124 124),(R Z6054 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4328,(R (R (R Z7743 u40 40) u98 98) u104 104),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),Z5122,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z5596 u126 126),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R Z6412 u98 98),Z3337,Z3337⟩⟩,⟨⟨Z920,(R (R Z4542 u60 60) u124 124),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5211,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5725 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3581,Z6576,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3857,(R (R Z6951 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1172,(R Z4772 u8 8),Z1172,Z1172⟩,⟨(R u45 Z2084 45),(R (R Z5401 u20 20) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z5854 u60 60) u124 124),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4176 u120 120),Z7624,(R Z351 u103 103)⟩,⟨Z1383,(R (R (R (R Z4898 u8 8) u60 60) u120 120) u124 124),Z1383,Z1383⟩,⟨Z2269,(R (R Z5518 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3182,Z6156,Z3182,Z3182⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z4371,(R (R Z7775 u40 40) u104 104),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u29 Z1508 29),Z5143,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2411 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3413,(R Z6452 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z960 u20 20),Z4595,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1783,(R Z5245 u126 126),Z1783,Z1783⟩,⟨(R u113 Z2602 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,(R (R Z6614 u40 40) u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,Z6712,(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),(R Z4648 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R Z5294 u120 120),Z1838,Z1838⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z5787 u60 60) u124 124),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z256,(R Z3980 u8 8),(R Z7233 u88 88),Z256⟩,⟨(R u29 Z1255 29),(R Z4806 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2174,(R (R Z5440 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R Z5954 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4224 u103 103),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u76 Z488 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5087 u20 20),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z5550,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3266,(R Z6256 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4458 u60 60) u124 124),(R (R Z7813 u40 40) u104 104),(R u16 Z729 16)⟩,⟨(R u29 Z1569 29),Z5173,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z5662,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3491,Z6506,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z6828 u68 68) u88 88),Z35⟩,⟨Z1108,(R Z4703 u126 126),Z1108,Z1108⟩,⟨(R Z1920 u103 103),(R (R Z5323 u20 20) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R (R Z5821 u103 103) u126 126),Z2743,Z2743⟩⟩,⟨⟨Z290,(R Z4027 u8 8),(R (R Z7372 u40 40) u104 104),Z290⟩,⟨Z1321,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1321,Z1321⟩,⟨Z2210,(R (R Z5470 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3015,(R (R (R Z6000 u40 40) u68 68) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z531,(R Z4274 u20 20),(R (R Z7708 u40 40) u104 104),Z531⟩,⟨(R u29 Z1474 29),Z5108,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z5576,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z6372 u40 40) u104 104),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4515,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u16 Z1625 16),(R (R Z5191 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2519 113),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3543,(R Z6554 u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R (R (R Z6860 u40 40) u68 68) u104 104),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),(R Z4751 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z5379 u20 20) u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2790,(R Z5839 u120 120),Z2790,Z2790⟩⟩,⟨⟨(R Z325 u8 8),Z4139,(R (R Z7544 u40 40) u104 104),(R Z325 u8 8)⟩,⟨Z1356,(R (R Z4872 u8 8) u120 120),Z1356,Z1356⟩,⟨Z2238,(R (R Z5496 u60 60) u124 124),Z2238,Z2238⟩,⟨Z3051,(R (R Z6072 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z555,(R Z4339 u103 103),(R (R (R Z7747 u40 40) u98 98) u104 104),Z555⟩,⟨(R u93 Z1496 93),Z5126,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z5602,Z2382,Z2382⟩,⟨Z3352,(R (R Z6420 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4547 u126 126),Z924,Z924⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z6590,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3873,(R (R Z7011 u40 40) u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨Z1193,(R Z4777 u8 8),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z5410 u20 20) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R Z5859 u120 120),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z4180 u60 60) u124 124),(R Z7642 u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1396,(R (R Z4903 u8 8) u126 126),Z1396,Z1396⟩,⟨(R u76 Z2275 76),Z5526,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3229,(R Z6186 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4399,Z7792,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),Z5147,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z5637,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3430,(R Z6460 u88 88),Z3430,Z3430⟩⟩,⟨⟨Z979,(R Z4606 u120 120),Z979,Z979⟩,⟨Z1800,Z5259,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R (R Z5748 u120 120) u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3645,(R (R Z6624 u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z6774 u68 68),(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5301 u126 126),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2680 u120 120) u124 124),Z5801,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z273 u8 8),(R Z3990 u8 8),(R (R Z7267 u40 40) u104 104),(R Z273 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4812 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z5448,Z2185,Z2185⟩,⟨Z2952,(R Z5978 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z496 76),Z4232,(R Z7668 u88 88),(R u76 Z496 76)⟩,⟨Z1444,Z5095,Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R Z5560 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3273,Z6270,Z3273,Z3273⟩⟩,⟨⟨(R Z773 u80 80),Z4467,Z7818,(R Z773 u80 80)⟩,⟨(R u93 Z1583 93),Z5177,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R Z5682 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3503,Z6520,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R (R Z6841 u68 68) u98 98),(R u1 Z39 1)⟩,⟨Z1116,(R (R Z4714 u120 120) u126 126),Z1116,Z1116⟩,⟨Z1934,(R (R Z5338 u20 20) u126 126),Z1934,Z1934⟩,⟨Z2750,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z294,(R (R (R Z4037 u8 8) u60 60) u124 124),(R (R (R Z7504 u40 40) u88 88) u104 104),Z294⟩,⟨Z1330,(R (R Z4841 u8 8) u103 103),Z1330,Z1330⟩,⟨Z2215,(R Z5481 u103 103),Z2215,Z2215⟩,⟨(R Z3020 u60 60),(R Z6016 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4302 u20 20) u60 60) u124 124),Z7731,(R Z537 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2334 45),Z5580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4527,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5199 u20 20),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z5707 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3563,(R Z6560 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3827,(R Z6864 u68 68),(R u1 Z100 1)⟩,⟨Z1148,(R Z4758 u8 8),Z1148,Z1148⟩,⟨Z1994,(R (R Z5388 u20 20) u126 126),Z1994,Z1994⟩,⟨Z2803,(R (R Z5844 u60 60) u124 124),Z2803,Z2803⟩⟩,⟨⟨Z332,Z4155,Z7565,Z332⟩,⟨Z1360,(R (R Z4876 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2242,(R (R Z5500 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6114,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4355 u120 120),(R Z7760 u98 98),(R u76 Z594 76)⟩,⟨Z1500,Z5132,Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z5606 u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,Z6432,Z3359,Z3359⟩⟩,⟨⟨Z931,Z4555,Z931,Z931⟩,⟨Z1733,(R (R Z5232 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R Z5734 u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3613,Z6600,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3877,Z7033,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z4784 u8 8) u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2139,(R (R Z5414 u20 20) u120 120),Z2139,Z2139⟩,⟨Z2853,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),Z4187,(R (R Z7648 u88 88) u98 98),(R u1 Z408 1)⟩,⟨Z1403,Z5064,Z1403,Z1403⟩,⟨(R u76 Z2283 76),Z5531,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3237,Z6198,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4411 u60 60) u124 124),(R (R Z7799 u40 40) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5159,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2456 u40 40),(R Z5645 u126 126),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3456,(R Z6472 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z986,(R Z4614 u126 126),Z986,Z986⟩,⟨Z1815,(R (R Z5265 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,Z6652,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R (R (R Z6810 u40 40) u68 68) u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R (R Z4682 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,(R Z4006 u8 8),Z7319,Z281⟩,⟨(R u93 Z1299 93),(R (R Z4822 u8 8) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,(R Z5456 u103 103),Z2189,Z2189⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z5983 u68 68) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4242 u60 60) u124 124),(R Z7681 u88 88),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),(R (R Z5099 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2321 109),Z5566,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3280,(R Z6354 u88 88),Z3280,Z3280⟩⟩,⟨⟨(R u16 Z781 16),Z4479,Z7828,(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5182,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z5691 u126 126),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,(R Z6536 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R (R Z6848 u40 40) u68 68) u104 104),(R u1 Z44 1)⟩,⟨Z1120,(R (R (R Z4722 u60 60) u124 124) u126 126),Z1120,Z1120⟩,⟨(R Z1946 u40 40),(R (R (R Z5360 u20 20) u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2770,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2770,Z2770⟩⟩,⟨⟨Z298,(R (R Z4044 u8 8) u126 126),(R (R (R Z7523 u40 40) u98 98) u104 104),Z298⟩,⟨Z1344,(R (R Z4851 u8 8) u103 103),Z1344,Z1344⟩,⟨Z2223,Z5488,Z2223,Z2223⟩,⟨Z3038,(R Z6026 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z543 76),Z4319,(R Z7736 u98 98),(R u76 Z543 76)⟩,⟨(R u93 Z1488 93),Z5116,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,(R Z6404 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z901,Z4535,Z901,Z901⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5205 u20 20) u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),Z5719,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3572,(R Z6566 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z6875 u68 68),(R u1 Z104 1)⟩,⟨Z1155,(R Z4767 u8 8),Z1155,Z1155⟩,⟨(R Z2000 u40 40),(R (R (R Z5395 u20 20) u103 103) u126 126),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2828,(R Z5849 u120 120),Z2828,Z2828⟩⟩,⟨⟨Z347,Z4164,(R (R Z7597 u40 40) u104 104),Z347⟩,⟨Z1369,(R (R Z4882 u8 8) u103 103),Z1369,Z1369⟩,⟨Z2253,(R (R (R Z5506 u60 60) u124 124) u126 126),Z2253,Z2253⟩,⟨Z3176,(R (R Z6138 u40 40) u104 104),Z3176,Z3176⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R Z4360 u60 60) u124 124),(R (R Z7771 u40 40) u104 104),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u29 Z1504 29),Z5137,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2396 45),(R Z5623 u126 126),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3382,Z6442,Z3382,Z3382⟩⟩,⟨⟨Z936,(R (R Z4579 u60 60) u124 124),Z936,Z936⟩,⟨Z1737,Z5241,Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z5738,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3619,(R (R Z6608 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z218,Z3881,Z7124,Z218⟩,⟨Z1205,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1205,Z1205⟩,⟨Z2151,Z5420,Z2151,Z2151⟩,⟨Z2862,(R (R Z5867 u60 60) u124 124),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R Z7654 u88 88),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5070 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z5536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3254,Z6218,Z3254,Z3254⟩⟩,⟨⟨Z696,Z4420,(R (R Z7803 u40 40) u104 104),Z696⟩,⟨(R u29 Z1555 29),(R Z5163 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),(R (R Z5651 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3464,(R Z6480 u88 88),Z3464,Z3464⟩⟩,⟨⟨Z1024,(R Z4623 u103 103),Z1024,Z1024⟩,⟨Z1821,Z5279,Z1821,Z1821⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5767 u103 103),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3677,Z6694,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3688,Z6705,(R u1 Z6 1)⟩,⟨(R (R Z1040 u68 68) u88 88),(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1832,(R Z5286 u103 103),Z1832,Z1832⟩,⟨Z2664,(R (R (R Z5783 u60 60) u120 120) u124 124),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R (R Z7207 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4802 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2159,Z5430,Z2159,Z2159⟩,⟨(R u49 Z2895 49),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4219,(R (R (R Z7661 u40 40) u88 88) u104 104),Z478⟩,⟨Z1413,(R Z5083 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2309 45),(R Z5543 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3261,(R Z6248 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z720 u80 80),Z4444,(R (R Z7809 u40 40) u104 104),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5170 u103 103) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z5656,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3472,Z6498,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z6823 u68 68) u88 88),(R u65 Z30 65)⟩,⟨Z1099,(R (R Z4698 u60 60) u124 124),Z1099,Z1099⟩,⟨(R u109 Z1905 109),(R Z5318 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R (R Z5815 u60 60) u124 124),Z2734,Z2734⟩⟩,⟨⟨Z287,(R Z4016 u8 8),(R (R Z7362 u40 40) u104 104),Z287⟩,⟨Z1311,(R Z4829 u8 8),Z1311,Z1311⟩,⟨Z2203,(R (R Z5461 u60 60) u124 124),Z2203,Z2203⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z5994 u68 68),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4251,(R (R Z7697 u40 40) u104 104),Z512⟩,⟨(R u29 Z1470 29),Z5105,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z5573 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R Z6369 u40 40) u104 104),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R Z4504 u60 60) u124 124),Z7847,(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u16 Z1618 16),(R (R Z5188 u120 120) u126 126),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2516 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,(R Z6546 u98 98),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3799,(R (R (R Z6857 u40 40) u68 68) u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1140,(R (R Z4728 u60 60) u124 124),Z1140,Z1140⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5373 u20 20),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2785 u126 126),(R (R (R (R Z5835 u60 60) u103 103) u124 124) u126 126),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z321 u8 8),Z4131,(R (R Z7541 u40 40) u104 104),(R Z321 u8 8)⟩,⟨Z1353,(R Z4858 u8 8),Z1353,Z1353⟩,⟨Z2235,Z5493,Z2235,Z2235⟩,⟨(R Z3048 u124 124),(R Z6062 u98 98),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4334,(R (R (R Z7744 u40 40) u98 98) u104 104),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),(R Z5123 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,Z6414,Z3339,Z3339⟩⟩,⟨⟨Z921,(R (R Z4543 u60 60) u124 124),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5213,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5726 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3585,Z6578,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R (R (R Z6974 u40 40) u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z1173,(R Z4773 u8 8),Z1173,Z1173⟩,⟨(R u109 Z2110 109),(R (R (R Z5405 u20 20) u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z5855 u126 126),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4177 u60 60) u124 124),Z7626,(R Z352 u103 103)⟩,⟨Z1389,(R (R (R Z4899 u8 8) u120 120) u126 126),Z1389,Z1389⟩,⟨Z2270,Z5521,Z2270,Z2270⟩,⟨Z3183,Z6178,Z3183,Z3183⟩⟩,⟨⟨Z618,Z4378,Z7776,Z618⟩,⟨(R u29 Z1509 29),(R Z5144 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2412 109),(R (R Z5630 u103 103) u126 126),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,(R (R Z6454 u88 88) u98 98),Z3417,Z3417⟩⟩,⟨⟨Z967,Z4596,Z967,Z967⟩,⟨Z1787,Z5246,Z1787,Z1787⟩,⟨(R u113 Z2603 113),(R Z5745 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R (R Z6616 u40 40) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R (R (R Z6723 u40 40) u68 68) u104 104),(R u1 Z18 1)⟩,⟨(R u29 Z1050 29),Z4655,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1852,(R (R Z5295 u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2677 u120 120),(R (R (R Z5793 u60 60) u103 103) u124 124),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z267,(R Z3982 u8 8),(R Z7237 u88 88),Z267⟩,⟨(R u29 Z1266 29),(R (R Z4809 u8 8) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2178,(R Z5441 u126 126),Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R Z5962 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4227,(R (R (R Z7665 u40 40) u88 88) u104 104),(R u76 Z489 76)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5091,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z5554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,Z6258,Z3267,Z3267⟩⟩,⟨⟨Z750,(R (R Z4459 u60 60) u124 124),(R (R Z7814 u40 40) u104 104),Z750⟩,⟨(R u93 Z1580 93),(R Z5174 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),(R (R Z5669 u60 60) u124 124),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3493,Z6510,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R (R (R Z6831 u40 40) u68 68) u104 104),(R u1 Z36 1)⟩,⟨Z1109,(R (R (R Z4710 u60 60) u120 120) u124 124),Z1109,Z1109⟩,⟨Z1924,(R (R Z5325 u20 20) u126 126),Z1924,Z1924⟩,⟨Z2745,(R Z5822 u103 103),Z2745,Z2745⟩⟩,⟨⟨Z291,(R Z4030 u8 8),Z7391,Z291⟩,⟨Z1322,(R (R Z4836 u8 8) u126 126),Z1322,Z1322⟩,⟨Z2211,(R Z5471 u126 126),Z2211,Z2211⟩,⟨Z3017,(R Z6004 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R Z533 u12 12),(R Z4276 u20 20),Z7726,(R Z533 u12 12)⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z5577 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z6374,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4519,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1626 16),(R Z5192 u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2521 113),(R (R Z5703 u120 120) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3545,(R Z6556 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R (R (R Z6861 u40 40) u68 68) u104 104),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),(R (R Z4752 u8 8) u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1975 u98 98),(R (R Z5380 u20 20) u126 126),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2795,(R (R Z5840 u60 60) u124 124),Z2795,Z2795⟩⟩,⟨⟨Z328,Z4147,(R (R Z7545 u40 40) u104 104),Z328⟩,⟨Z1357,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1357,Z1357⟩,⟨Z2239,(R Z5497 u126 126),Z2239,Z2239⟩,⟨Z3105,Z6082,Z3105,Z3105⟩⟩,⟨⟨Z556,Z4343,(R Z7748 u98 98),Z556⟩,⟨(R u93 Z1497 93),Z5129,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z5603,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,Z6422,Z3353,Z3353⟩⟩,⟨⟨Z926,(R Z4548 u126 126),Z926,Z926⟩,⟨Z1723,(R Z5220 u126 126),Z1723,Z1723⟩,⟨(R u113 Z2557 113),(R (R Z5730 u103 103) u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3594,Z6594,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3874,(R (R Z7013 u40 40) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1195 u88 88),(R (R Z4780 u8 8) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R Z5411 u20 20),Z2133,Z2133⟩,⟨Z2844,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2844,Z2844⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R Z4183 u126 126),(R (R Z7643 u88 88) u98 98),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1400,(R Z5057 u20 20),Z1400,Z1400⟩,⟨(R u76 Z2277 76),Z5527,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3232,(R Z6193 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4403,Z7794,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R (R Z5640 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3451,(R (R (R Z6462 u40 40) u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z980,(R Z4608 u120 120),Z980,Z980⟩,⟨(R Z1812 u103 103),Z5262,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3647,(R (R Z6628 u40 40) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R Z6778 u68 68),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5304 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2681,(R (R Z5804 u60 60) u124 124),Z2681,Z2681⟩⟩,⟨⟨Z275,(R Z3991 u8 8),Z7284,Z275⟩,⟨(R u93 Z1287 93),(R Z4815 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u98 98),Z5449,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2953,(R Z5980 u68 68),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z497 76),Z4235,(R Z7669 u88 88),(R u76 Z497 76)⟩,⟨(R u76 Z1445 76),Z5096,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2318 109),(R Z5561 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3274,Z6280,Z3274,Z3274⟩⟩,⟨⟨(R Z774 u80 80),Z4472,Z7819,(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5179 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,Z6528,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R (R Z6842 u68 68) u98 98),(R u1 Z41 1)⟩,⟨Z1117,(R (R Z4716 u120 120) u126 126),Z1117,Z1117⟩,⟨Z1941,(R Z5345 u20 20),Z1941,Z1941⟩,⟨Z2754,(R (R Z5826 u103 103) u126 126),Z2754,Z2754⟩⟩,⟨⟨Z295,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7511 u88 88),Z295⟩,⟨Z1332,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1332,Z1332⟩,⟨Z2217,(R Z5482 u103 103),Z2217,Z2217⟩,⟨(R Z3021 u60 60),(R Z6018 u68 68),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4308 u20 20) u126 126),(R (R (R Z7733 u40 40) u98 98) u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1485 93),(R Z5113 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3320,Z6390,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4528,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z5200 u20 20) u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R (R Z5714 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,(R Z6562 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3829,(R Z6865 u68 68),(R u1 Z101 1)⟩,⟨Z1149,(R (R Z4760 u8 8) u103 103),Z1149,Z1149⟩,⟨Z1996,(R Z5389 u20 20),Z1996,Z1996⟩,⟨Z2804,Z5846,Z2804,Z2804⟩⟩,⟨⟨Z334,Z4156,(R Z7573 u88 88),Z334⟩,⟨Z1364,(R (R (R Z4879 u8 8) u103 103) u120 120),Z1364,Z1364⟩,⟨Z2243,(R Z5501 u126 126),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6118,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4356 u120 120),(R Z7765 u98 98),(R u76 Z595 76)⟩,⟨(R u29 Z1501 29),Z5133,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3363,Z6434,Z3363,Z3363⟩⟩,⟨⟨Z932,Z4567,Z932,Z932⟩,⟨Z1734,Z5236,Z1734,Z1734⟩,⟨(R u49 Z2578 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3614,(R (R Z6602 u40 40) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z194,Z3878,(R (R Z7087 u40 40) u104 104),Z194⟩,⟨(R Z1199 u88 88),(R (R Z4788 u8 8) u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2140,(R (R (R (R Z5415 u20 20) u60 60) u124 124) u126 126),Z2140,Z2140⟩,⟨Z2855,(R (R Z5864 u120 120) u126 126),Z2855,Z2855⟩⟩,⟨⟨Z429,(R Z4192 u20 20),(R (R Z7651 u88 88) u98 98),Z429⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨(R u76 Z2286 76),Z5533,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3242,(R (R Z6202 u40 40) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4412 u60 60) u124 124),(R (R Z7800 u40 40) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u126 126),Z5160,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2467,Z5646,Z2467,Z2467⟩,⟨Z3458,(R Z6474 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z988,(R Z4615 u126 126),Z988,Z988⟩,⟨(R Z1817 u103 103),(R Z5266 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R Z5759 u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z6658,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R (R (R Z6819 u68 68) u88 88) u98 98),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),(R (R Z4683 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1879 45),(R (R Z5308 u120 120) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),(R Z5809 u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,(R Z4007 u8 8),(R (R Z7324 u40 40) u104 104),Z282⟩,⟨Z1304,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1304,Z1304⟩,⟨Z2191,Z5457,Z2191,Z2191⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z5984 u68 68) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4243 u60 60) u124 124),(R Z7683 u88 88),(R u76 Z501 76)⟩,⟨(R u76 Z1453 76),(R Z5100 u126 126),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2322 109),Z5567,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3284,(R Z6356 u88 88),Z3284,Z3284⟩⟩,⟨⟨(R u16 Z787 16),Z4487,Z7829,(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R Z5694 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R (R (R Z6538 u40 40) u98 98) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R Z6849 u68 68),(R u1 Z45 1)⟩,⟨Z1121,(R (R (R Z4723 u60 60) u124 124) u126 126),Z1121,Z1121⟩,⟨(R Z1947 u40 40),(R (R Z5361 u20 20) u126 126),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z5830 u103 103) u126 126),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z299,(R Z4047 u8 8),(R (R Z7531 u40 40) u104 104),Z299⟩,⟨Z1347,(R Z4852 u8 8),Z1347,Z1347⟩,⟨Z2224,Z5489,Z2224,Z2224⟩,⟨Z3042,(R Z6028 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z544 76),Z4323,(R Z7737 u98 98),(R u76 Z544 76)⟩,⟨(R u93 Z1489 93),Z5118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),(R Z5586 u126 126),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,Z6406,Z3331,Z3331⟩⟩,⟨⟨(R Z904 u20 20),Z4536,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5206 u20 20) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z5720,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R Z6568 u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3850,(R Z6877 u68 68),(R u65 Z125 65)⟩,⟨Z1158,(R (R Z4768 u8 8) u20 20),Z1158,Z1158⟩,⟨(R Z2001 u40 40),(R (R Z5396 u20 20) u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2831,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2831,Z2831⟩⟩,⟨⟨(R Z348 u103 103),Z4167,(R (R Z7605 u40 40) u104 104),(R Z348 u103 103)⟩,⟨Z1370,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1370,Z1370⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5507 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3179,(R (R Z6140 u40 40) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(R Z4362 u126 126),(R (R Z7772 u40 40) u104 104),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u29 Z1505 29),Z5139,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2397 45),Z5624,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3385,Z6444,Z3385,Z3385⟩⟩,⟨⟨Z953,(R (R Z4580 u60 60) u124 124),Z953,Z953⟩,⟨Z1765,Z5242,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3620,(R (R Z6610 u40 40) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3882,(R (R (R Z7129 u40 40) u98 98) u104 104),(R u65 Z221 65)⟩,⟨Z1210,(R (R (R Z4797 u8 8) u20 20) u126 126),Z1210,Z1210⟩,⟨Z2152,Z5424,Z2152,Z2152⟩,⟨(R Z2864 u40 40),(R Z5868 u126 126),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z4207,(R Z7655 u88 88),(R u65 Z446 65)⟩,⟨Z1409,(R Z5071 u126 126),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z5537,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3255,Z6230,Z3255,Z3255⟩⟩,⟨⟨Z714,Z4427,(R (R Z7804 u40 40) u104 104),Z714⟩,⟨(R u29 Z1556 29),(R Z5165 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z5652 u126 126),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3465,(R Z6484 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1030,(R Z4627 u103 103),Z1030,Z1030⟩,⟨Z1822,Z5280,Z1822,Z1822⟩,⟨(R Z2651 u20 20),(R (R Z5771 u60 60) u124 124),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3680,Z6696,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30464 ok30464)
