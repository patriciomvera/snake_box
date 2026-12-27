import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7969885242734605287460) (lf 57349)) (node (lf 810742502000967812) (lf 105562780467216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575921) (lf 131954281152576) (lf 4362575921) (lf 4362575921)) (node (lf 7047258181) (lf 9002839845076273135624) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899151881) (lf 3260783) (lf 9003056034351061729318) (lf 4899151881)) (node (lf 1062952877763674276) (lf 7527136356769936703512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933703852041) (lf 1130512367248523272) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 972854491232206860) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5435957263) (lf 1080971123154092056) (lf 1153030368606601272) (lf 5435957263)) (node (lf 64324987297813) (lf 900814491796176940) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 140754334040102) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443654372) (lf 1071938082557001748) (lf 16443654372) (lf 16443654372))) (node (node (lf 13745439023113) (lf 13423108168) (lf 140751984590928) (lf 13745439023113)) (node (lf 3825639449) (lf 819754096549871668) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844770111562) (lf 639585919246123016) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304358904033) (lf 882787995705966614) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335435) (lf 3227973) (lf 1153040262869221412) (lf 1335435)) (node (lf 3825524773) (lf 123154966773776) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9002902895471056437256) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3375485) (lf 107757508788272) (lf 1006739467)) (node (lf 96218744414351) (lf 918817895189413912) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 1130522263121756172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194347) (lf 7305649321597894688782) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731948684) (lf 963864889196724268) (lf 9003083065844430651448) (lf 9731948684)) (node (lf 6936804533563976614036) (lf 1008900882853265452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 1130531062167699512) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323383) (lf 1044916484390387732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5973155865) (lf 16107044931) (lf 1153049062452035672) (lf 5973155865)) (node (lf 499755) (lf 8855355988668131672116) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 7231799291609604079624) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 8707908120375079010326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 1044926379994775590) (lf 13221568645)) (node (lf 7046897713) (lf 7527046284777389129752) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504451858498) (lf 139651667968076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988683) (lf 783715955024183312) (lf 135247849717808) (lf 11610988683)) (node (lf 3288719377) (lf 7379481350381815316524) (lf 3288719377) (lf 3288719377)) (node (lf 59928820162573) (lf 1130537656821645332) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946257) (lf 7969822180245194080270) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1243006692703223812) (lf 819754099167117364) (lf 8560262135479863541828) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 8265006131814288850990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1130534361642156102) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 7969732112650693017622) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850667656) (lf 7379382255796850196496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1126004373065187498) (lf 7527136373262611120182) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8781397866791225835556) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 891803991053746214) (lf 4764917767)) (node (lf 26941055082509) (lf 7527082313574408159256) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 139654083887216) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957033582792) (lf 738667310071709708) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9731956875) (lf 774708756306296856) (lf 1108019656671526960) (lf 9731956875)) (node (lf 1466419) (lf 7527091331768779194412) (lf 1466419) (lf 1466419)) (node (lf 1062970472097464460) (lf 1130533259848810532) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 9003074035555431710734) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84023517546404981246148614) (lf 1008906383028650038) (lf 1098987168514834502) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 131953073193006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 1130533264412213352) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852565098911132447113276) (lf 1044917583901753366) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 794689) (lf 7084333429808762830864) (lf 794689) (lf 794689)) (node (lf 532543) (lf 123157516910646) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 882780298319101960) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 1153030367264423972) (lf 286739)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8855401031261475225664) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 7969876220142187741192) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3375473) (lf 9076897053841562697766) (lf 110511187370119)) (node (lf 1433647) (lf 8855301930079440338968) (lf 1433647) (lf 1433647)) (node (lf 99135754491495030974873608) (lf 1130533257969762312) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132507057823917) (lf 8707908114877520871436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 1144021517937393688) (lf 1107986671322398776) (lf 44531361882121)) (node (lf 93091568025198314593222676) (lf 8265060173910305767468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 16844980272) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443539636) (lf 8707691946493453205524) (lf 16443539636) (lf 16443539636))) (node (node (lf 5972893719) (lf 1008916280780783688) (lf 1108013059601662032) (lf 5972893719)) (node (lf 466969) (lf 7896071253637961613364) (lf 466969) (lf 466969)) (node (lf 2056413) (lf 9076437670186895654920) (lf 2056413) (lf 2056413)) (node (lf 141304291786976) (lf 891795194960723990) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 9076843009546522525732) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 8265105194513416765456) (lf 3288653833) (lf 3288653833)) (node (lf 11953940561512800755778) (lf 139651399532616) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047274535) (lf 1044909887320621064) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3473789) (lf 1098986069003108400) (lf 11476787339)) (node (lf 131403384938639) (lf 131951596797976) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296258696) (lf 1130538755796418572) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507192058031) (lf 8707601871202370748430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 94568939749420) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7379508373079091216430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 138001863278660) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280365750) (lf 1153040261795479572) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715094462613) (lf 17046683715) (lf 1153055659521900632) (lf 101715094462613)) (node (lf 417835) (lf 123157382692916) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 8559964864919107715080) (lf 6510338135) (lf 6510338135)) (node (lf 3260681) (lf 9076861016248450646038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 140748628820006) (lf 11074183301)) (node (lf 10920940896786848202760) (lf 8855211858086892765208) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 12027736550504384708614) (lf 1008918475039309900) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9003074032256896827400) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 1098997064119550000) (lf 112709673787525)) (node (lf 62125695688721) (lf 8855220876281263800364) (lf 62125695688721) (lf 62125695688721)) (node (lf 100344827885064449117683724) (lf 1130533258909286422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856716849) (lf 8560172033800502018062) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 13087703092) (lf 8707908145663846449220) (lf 99516071190675)) (node (lf 105015777091751) (lf 109962840309806) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 138003205521488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693418338862694456) (lf 9002749780780306956310) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12617678988) (lf 8855121781696298680336) (lf 12617678988) (lf 12617678988)) (node (lf 8389140541) (lf 864791192335286326) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490649) (lf 1153011673687425032) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 828752495148138532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 972868784883367974) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 8855247886883911794712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874311) (lf 1080981566635507798) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 1062926485121531916) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222795) (lf 878297595049787416) (lf 882806687403638840) (lf 11745222795)) (node (lf 12148170899) (lf 7527136367765052981292) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 140754334023716) (lf 16040681615) (lf 16040681615)) (node (lf 140753663541484) (lf 8707538824106122330132) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118207768879239) (lf 918841539252813888) (lf 9002983994349209714758) (lf 118207768879239)) (node (lf 3825655861) (lf 8855401021365870575662) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 140754334580840) (lf 123709622509769) (lf 123709622509769)) (node (lf 14093884496544902398014) (lf 1107967979624464406) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 8264925050528321617936) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 8265105215404137693238) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1044909887320358920) (lf 1925351) (lf 1925351)) (node (lf 3522857) (lf 8707691955289546227748) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1071946878650286116) (lf 1204357)) (node (lf 100617059360903) (lf 900799098633388048) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922748) (lf 9371954901322555981888) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241477) (lf 9002893888271801679880) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3252619) (lf 972878680487821360) (lf 110511187435657)) (node (lf 61026049810471) (lf 7896107267041817853976) (lf 61026049810471) (lf 61026049810471)) (node (lf 110514274869385) (lf 140754333794312) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218401956012) (lf 1153052355886694412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3288473609) (lf 810742495423397932) (lf 9002983986652628320312) (lf 3288473609)) (node (lf 99517816152213) (lf 131952938975276) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632368042000) (lf 138004682096688) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800631) (lf 882786896194338836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677893641) (lf 963882481382768716) (lf 1108015258624950352) (lf 1677893641)) (node (lf 106115288703129) (lf 7896107282434980642868) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728715) (lf 7969660047360073564168) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 1044917583902015510) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1153051257985663012) (lf 4630585349)) (node (lf 7046750217) (lf 9371954874934276915216) (lf 7046750217) (lf 7046750217)) (node (lf 125907840344261) (lf 1008916276016054344) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1107960283043332104) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217707533) (lf 3383707) (lf 1044943972181000240) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 8855401009271242670104) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15772262603) (lf 1130531059349127182) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 1153011674090078222) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 1144021519279570988) (lf 1153030369411907652) (lf 12013707411)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1130534361507938372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 9076861015148939018260) (lf 7986913385) (lf 7986913385))) (node (node (lf 119309428007063) (lf 123156242071648) (lf 1153051262549065832) (lf 119309428007063)) (node (lf 1548459) (lf 8265105214304626065460) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 1153003977105915912) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 747687701318516772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 8560118003799113007142) (lf 1006706695)) (node (lf 11745468587) (lf 7084333434206809341976) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 123159664394326) (lf 127008023060679) (lf 127008023060679)) (node (lf 925801) (lf 6051171644292049518604) (lf 925801) (lf 925801))) (node (node (lf 11610988677) (lf 1008895936393117712) (lf 1099005860212703280) (lf 11610988677)) (node (lf 35737416605713) (lf 98967589650476) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886871693) (lf 1130494776941264932) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454063665) (lf 1044913185855504398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 1144021519816441908) (lf 9003074065242245660740) (lf 99516071190661)) (node (lf 135802102669463) (lf 900815591307804718) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 138005084799056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 120958896734348) (lf 7084324422609508073488) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559221) (lf 8265042165009354391606) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 7305658325498614562824) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 972867685371478052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 1098969576328790054) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 7379517368183718068248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 9372026976508780085344) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 828739302619283468) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 864780748853870616) (lf 9076680890955053170744) (lf 9346855575561)) (node (lf 16308920467) (lf 8855301941074556616748) (lf 16308920467) (lf 16308920467)) (node (lf 130856783528134) (lf 1130512369261789222) (lf 130856783528134) (lf 130856783528134)) (node (lf 16577896691) (lf 7231871355800711905300) (lf 16577896691) (lf 16577896691))) (node (node (lf 819738705199775878) (lf 963875884313002048) (lf 9003074066341757288518) (lf 819738705199775878)) (node (lf 4362543159) (lf 1008901982364893230) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 140754334679156) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304358953151) (lf 828744800177422358) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1466531) (lf 98965710602256) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9371954895824997842998) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 140746615554056) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 1153022670682914852) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8560262117887677497380) (lf 1204359)) (node (lf 1035923583015338118) (lf 8855355968876922372112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 8265060189303468556360) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 7969885227341442498568) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 3473785) (lf 1098979471933243440) (lf 900803497552822404)) (node (lf 91277957880799342247591950) (lf 9371846792941266337816) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128107668906181) (lf 1130494775330652172) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 6125057700878335901710) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724190736521) (lf 878307491996762156) (lf 9003056044246666379320) (lf 79724190736521)) (node (lf 101716973625493) (lf 8855401020266358947884) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 1130511270958104632) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140204310421719) (lf 891794095449096212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 48929945329673) (lf 1144026468625399884) (lf 140753863868496) (lf 48929945329673)) (node (lf 101717040857240) (lf 9371846808334429126708) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810525) (lf 1153002877594271752) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 8707836062781040951318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3490121) (lf 828753594659766310) (lf 4630814725)) (node (lf 3825508361) (lf 6641602569237720039448) (lf 3825508361) (lf 3825508361)) (node (lf 8412634141899923931268) (lf 117661435084876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 8781623031379431981064) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797121270329483268) (lf 3506559) (lf 127550328799280) (lf 9887797121270329483268)) (node (lf 35737416622125) (lf 9371954879332323426328) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 78070694674446) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161436819) (lf 918841538044854318) (lf 1071964470836330564) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 138001997496390) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 6789140491931134230550) (lf 7986815033) (lf 7986815033))) (node (node (lf 119309428007049) (lf 6420151563962208682000) (lf 1153055660864077932) (lf 119309428007049)) (node (lf 2056383) (lf 1008905280899776564) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 7231862342004387381256) (lf 17114603743) (lf 17114603743)) (node (lf 3260687) (lf 747687703466000420) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1543626759) (lf 3473755) (lf 882796791798988838) (lf 1543626759)) (node (lf 15772016811) (lf 783709906368053272) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 131956428636256) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 6051207673089068548108) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 107212048400400) (lf 1108015258624950320) (lf 1171471)) (node (lf 7583834161) (lf 810742499248603180) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629901) (lf 1130512369127571492) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488242360368) (lf 9002983963562884136974) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3691192343) (lf 918841538581725238) (lf 972886377069412422) (lf 3691192343)) (node (lf 135801968320663) (lf 8265060175009817395246) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 1130533263338471512) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347548) (lf 828744798566744086) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 532505) (lf 8264916043329066860560) (lf 532505) (lf 532505)) (node (lf 1548469) (lf 7896125297933001785398) (lf 1548469) (lf 1548469)) (node (lf 843877) (lf 8707610875103090622472) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 1098968476816900132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 9002983976757023670310) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 8855256894083166552088) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745221) (lf 1130494775062216712) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 7969876222341210996748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 13087473688) (lf 8560181064089500958776) (lf 1140973577)) (node (lf 31339638464533) (lf 109962706092076) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783495310) (lf 1130533259983028262) (lf 130856783495310) (lf 130856783495310)) (node (lf 16309182643) (lf 81369229557780) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386017198214) (lf 105564056027200) (lf 1153056757825585222) (lf 963870386017198214)) (node (lf 4362543157) (lf 7527091336166825705524) (lf 4362543157) (lf 4362543157)) (node (lf 123159866572952) (lf 6789032397843495747592) (lf 123159866572952) (lf 123159866572952)) (node (lf 9445881521099734106302) (lf 9002839852772854530070) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 100065222246416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 112163071557696) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 7969822176946659196936) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 8560172045895129923620) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8560181053094384680996) (lf 90117)) (node (lf 1026919682631049378) (lf 8265006115321614434320) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362543153) (lf 12885917760) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 1153022668803866632) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 1153049059096592422) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 105563317338136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729796874249) (lf 137997836746760) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 1062926485121794060) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398543) (lf 83571205759000) (lf 1044936275599687736) (lf 44533509398543)) (node (lf 93091568025198314593337380) (lf 9371846803936382615596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 138001057775664) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 7231952420594004721684) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 48929945346069) (lf 13422362691) (lf 1062977062656868432) (lf 48929945346069)) (node (lf 4362543129) (lf 7379562419573154644020) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 8559928836122088685576) (lf 1827037) (lf 1827037)) (node (lf 141304358904001) (lf 8560172038198548529174) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597579) (lf 3260741) (lf 8707908128071660404772) (lf 1597579)) (node (lf 2617548809) (lf 131951059927056) (lf 2617548809) (lf 2617548809)) (node (lf 1663171) (lf 123158724870216) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 9076689871766028861448) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3391869) (lf 972885277557686320) (lf 9597722763)) (node (lf 131403384971431) (lf 9371864807339775852568) (lf 131403384971431) (lf 131403384971431)) (node (lf 972888033719779464) (lf 1130531059214909452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192090799) (lf 738668409583337486) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731948680) (lf 1008900885470511148) (lf 1153055657374416952) (lf 9731948680)) (node (lf 9002857885867424759972) (lf 9371954890327439704108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771729391762) (lf 1130537659237564472) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140204310192311) (lf 1062930883168305172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 48932092846089) (lf 1335420) (lf 9003074076237361938520) (lf 48932092846089)) (node (lf 1007677) (lf 918833288352202804) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 7305586267904576503816) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 1153049058022850582) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 1062940778772693030) (lf 10000375941)) (node (lf 7046832137) (lf 94568200896536) (lf 7046832137) (lf 7046832137)) (node (lf 12027664485213765386246) (lf 963882478765523020) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 9076842994153359736840) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758472331) (lf 819744752043212816) (lf 17180524592) (lf 13758472331)) (node (lf 7583703087) (lf 95669054717996) (lf 7583703087) (lf 7583703087)) (node (lf 59928551661581) (lf 140754333892628) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946225) (lf 8560117990604973473806) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182836929063844724740) (lf 864790095440904244) (lf 8707836088069808390212) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 8855301942174068244526) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1130537660177088582) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 8560027923010472411158) (lf 7047159865) (lf 7047159865))) (node (node (lf 972878684850651272) (lf 7526956208386795044880) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 105565330604086) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 8707601867903835865096) (lf 6510338137) (lf 6510338137)) (node (lf 3227927) (lf 9002758795676143108132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 8560181054193896308774) (lf 4765048839)) (node (lf 59926672416805) (lf 98966247473176) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 17046683772) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033566408) (lf 9002749775282748817420) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 96216999387271) (lf 774702703288090648) (lf 140753863868464) (lf 96216999387271)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097415308) (lf 1130534359360454692) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303419347177) (lf 9076861011850404134926) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 100615582834835) (lf 1144014371850010678) (lf 1107994367903793222) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 11677958190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288921) (lf 1130534363923857512) (lf 6510288921) (lf 6510288921)) (node (lf 2089087) (lf 1062931982679670806) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536000016) (lf 7379481334988652527632) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 891787497708060680) (lf 1990885) (lf 1990885)) (node (lf 3375401) (lf 828752496758816804) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 972867685371740196) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 109960827043856) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 9371909865326282195008) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 8560172030501967134728) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3408241) (lf 1153055656166457382) (lf 84122371432581)) (node (lf 26941189316623) (lf 864774699660869656) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 1130534357481406472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057627309) (lf 9003074034455920082956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288473613) (lf 783720904101576748) (lf 140749837041720) (lf 3288473613)) (node (lf 101716973740197) (lf 8855355984270085161004) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843385361) (lf 138003205521456) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 9002839851673342902292) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1144024269602144328) (lf 140753058463824) (lf 31337759301641)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 666607514862911496) (lf 1827027) (lf 1827027)) (node (lf 141304291786944) (lf 8560181045397803286550) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1153049058962374692) (lf 1089541)) (node (lf 7046832167) (lf 8855401004873196158992) (lf 7046832167) (lf 7046832167)) (node (lf 97926681079912863791333380) (lf 8265105225299742343240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1062924286098538504) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3506557) (lf 1107993268392067120) (lf 13624270987)) (node (lf 855780147877691534) (lf 10201563160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044953874296242312) (lf 1130493675953225742) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114734831) (lf 8781388847497343172622) (lf 17114734831) (lf 17114734831))) (node (node (lf 3422740499) (lf 94566322036780) (lf 8707755023276515573828) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130522266879852612) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280234678) (lf 8707908119275567382548) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119307280507029) (lf 117658683932758) (lf 8781713156148537688168) (lf 119307280507029)) (node (lf 11585104751533025017898) (lf 131953475846196) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523620447) (lf 8707538817509052563464) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 1153051257046138902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 7231952430489609371686) (lf 13221666949)) (node (lf 10920940896786848186376) (lf 774702707113295896) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14430052551) (lf 9371954907919625748556) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 9076861008551869251592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11611021453) (lf 10939924496) (lf 140751984590896) (lf 11611021453)) (node (lf 4362477613) (lf 7084360466799689891884) (lf 4362477613) (lf 4362477613)) (node (lf 100344827939109294114947084) (lf 1130537656955863062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 8707745986390446866446) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147925139) (lf 1008905279020367907) (lf 9003056050843736145988) (lf 12147925139)) (node (lf 135802505339063) (lf 7896107279136445759534) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 138004279394384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338057388088) (lf 9076536757075279380502) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14765162636) (lf 684626316519211024) (lf 14765162636) (lf 14765162636)) (node (lf 4094074925) (lf 9371810780636921724982) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474265) (lf 747672308155727880) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408159) (lf 882795691481890852) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1044926379995037734) (lf 13355786375)) (node (lf 90673421184014633310388236) (lf 810731504132325400) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453641) (lf 9372026971011221946454) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1098955282677366796) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 810737553325326360) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 16308936883) (lf 105564659515436) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 137999849750566) (lf 14966907023) (lf 14966907023)) (node (lf 140753663541480) (lf 738671705970737172) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782161559) (lf 12886237248) (lf 8707908146763358076998) (lf 118209782161559)) (node (lf 31339772813337) (lf 963865986091106350) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 1130537662727225452) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544365527102) (lf 140747555078166) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 8855220860888101011472) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 8855401025763917086774) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 1062924286098276360) (lf 1990887) (lf 1990887)) (node (lf 3375405) (lf 8781478931584518651940) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 1098968476817162276) (lf 1335429)) (node (lf 127005875364007) (lf 9371846788543219826704) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922744) (lf 1080969472007602240) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241445) (lf 9076680864566774104072) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 3408249) (lf 1044936275599491120) (lf 684626317392527492)) (node (lf 61026049777679) (lf 8265042148516679974936) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1130481581190922252) (lf 128107668906183) (lf 128107668906183)) (node (lf 1067481769849749676) (lf 6051198666989325418510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957257) (lf 878300894926897196) (lf 9076770962947600744504) (lf 5435957257)) (node (lf 103916265447589) (lf 11543740460) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 138005084799024) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986798679) (lf 8560172037099036901396) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1008918477656555596) (lf 140753326932048) (lf 3825410069)) (node (lf 864792845495992472) (lf 8265042163909842763828) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056403) (lf 8559955857719852957704) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 1062931982679932950) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 9076897052742051069988) (lf 1409392645)) (node (lf 3825606693) (lf 1080943083728535568) (lf 3825606693) (lf 3825606693)) (node (lf 112713432342661) (lf 9371954905720602493000) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 140746615816200) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 1062958370958917680) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 963853891463200792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758980235) (lf 1130533258372415502) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 747675606690611214) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 972885277557784644) (lf 14161191059)) (node (lf 65424767508503) (lf 7379517380278345973806) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1130537660042870852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 1153051256911921172) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094446217) (lf 131954482577520) (lf 1153052362060709992) (lf 101715094446217)) (node (lf 2056381) (lf 963869284625989684) (lf 2056381) (lf 2056381)) (node (lf 1040479) (lf 6125057697579801018376) (lf 1040479) (lf 1040479)) (node (lf 3162383) (lf 6789149506826970382372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 8707691956389057855526) (lf 1543577607)) (node (lf 11611234443) (lf 95667712540696) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 131955757547606) (lf 118210990497927) (lf 118210990497927)) (node (lf 860233) (lf 639588116121894924) (lf 860233) (lf 860233))) (node (node (lf 13758472325) (lf 1080971122617221136) (lf 140753058463792) (lf 13758472325)) (node (lf 62126769446957) (lf 7896017206044386557996) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960629957) (lf 137999715532836) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992464) (lf 1062927584633421838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 864791194952532022) (lf 9076861041537218084932) (lf 12147925125)) (node (lf 135801968418983) (lf 9371846805035894243374) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 138005219033168) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 7969741119849947774998) (lf 2089211) (lf 2089211))) (node (node (lf 188431) (lf 7379472327789397770256) (lf 188431) (lf 188431)) (node (lf 12953559213) (lf 8855337975369133785142) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 747672310303211528) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178785) (lf 1044925280483147812) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 140748629082150) (lf 11208417415)) (node (lf 95119232770189) (lf 7527091320773662916632) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852101) (lf 1144037459111149664) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 8707691942095406694412) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 878307490654584856) (lf 1153029269094957112) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 864785694777147436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122059348295822) (lf 137999850012710) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443662547) (lf 8707610881700160389140) (lf 16443662547) (lf 16443662547))) (node (node (lf 963853893275631750) (lf 1008911880586788928) (lf 9076861042636729712710) (lf 963853893275631750)) (node (lf 3825655833) (lf 9371954891426951331886) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687640) (lf 140754334695542) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358887647) (lf 7969822184643240591382) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351717) (lf 8264952072126085890064) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 9372026953419035902006) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 7231952413996934955016) (lf 1925315) (lf 1925315)) (node (lf 3408175) (lf 7305793448880598712356) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 8707836070477622345764) (lf 1335431)) (node (lf 1035927981061849222) (lf 918813497142902800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 8855355999663247949896) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609030) (lf 3539321) (lf 1107986671322202160) (lf 900803498022609030)) (node (lf 91277957943850287122169870) (lf 112160387203096) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119310502109321) (lf 137998104920076) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324271) (lf 738668407435853838) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 79724123619464) (lf 918841537910636588) (lf 1153049060304551992) (lf 79724123619464)) (node (lf 134702591025317) (lf 963864886579478572) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1130512370469748792) (lf 1728595) (lf 1728595)) (node (lf 140204310421687) (lf 8560181044298291658772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48932092846101) (lf 14362001475) (lf 140753998102608) (lf 48932092846101)) (node (lf 105565532897432) (lf 112162266251316) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 6124994647185017716744) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 9002983967960930648086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3539273) (lf 882796790993518630) (lf 9463472261)) (node (lf 7046897701) (lf 6715389545532692463640) (lf 7046897701) (lf 7046897701)) (node (lf 1026930679425286276) (lf 123158993305676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 1153040260990173192) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940491) (lf 3539327) (lf 129749620490288) (lf 9731940491)) (node (lf 26941189365777) (lf 1080947481775046680) (lf 26941189365777) (lf 26941189365777)) (node (lf 44535388921869) (lf 137998641790996) (lf 44535388921869) (lf 44535388921869)) (node (lf 9372026984762366017710) (lf 1044913185855242254) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 945853788350218387) (lf 11678277678) (lf 1098986069003206724) (lf 945853788350218387)) (node (lf 93696104730989123407855654) (lf 7527136368864564609070) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1130522267014070342) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 7231862349700968775702) (lf 7986683961) (lf 7986683961))) (node (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 1153056760375722092) (lf 828746454143238280)) (node (lf 1466539) (lf 9371954894725486215220) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 7305649318299359805448) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 7969741127546529169444) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 8560172046994641551398) (lf 2617368583)) (node (lf 15771984011) (lf 6715425574329711493144) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 15033401440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 1153003977374351372) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3154255887) (lf 1144003925214478352) (lf 140753326932016) (lf 3154255887)) (node (lf 7583703057) (lf 9371756731943835041836) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472097464516) (lf 137999715794980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312604388730732592) (lf 9076770939857856561166) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5838675991) (lf 12214362166) (lf 1044943972181082182) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 8855355985369596788782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1130537661385048152) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 891795194289455126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 794649) (lf 8855211853688846254096) (lf 794649) (lf 794649)) (node (lf 1548461) (lf 8265060179407863906358) (lf 1548461) (lf 1548461)) (node (lf 876647) (lf 9002758780282980319240) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 1107975676205858852) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3309933) (lf 9076770953051996094502) (lf 1122313)) (node (lf 130304812884133) (lf 819738703387082776) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 137997836484616) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722466349) (lf 1153029266142167052) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 26939175854089) (lf 963859940656201752) (lf 8707755016679445807160) (lf 26939175854089)) (node (lf 64325255864357) (lf 7896107278036934131756) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978770662473870) (lf 1130534359494672422) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 972858889278455828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 107215269625920) (lf 1044953867785797712) (lf 963870385950048390)) (node (lf 4362543157) (lf 100067638165556) (lf 4362543157) (lf 4362543157)) (node (lf 778333) (lf 630578719991365640) (lf 778333) (lf 778333)) (node (lf 9445881521099733975230) (lf 9076626829067826954262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 8264961079325340647440) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 8265060184905422045248) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 9002893903664964468772) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 9002902910864219226148) (lf 155653)) (node (lf 1026915284114751620) (lf 8855301925681393827856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11806208975238779568176) (lf 139650862661696) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 7305793433487435923464) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432583) (lf 3309935) (lf 9076861025044543668262) (lf 84122371432583)) (node (lf 1062952877763674252) (lf 7896071238244798824472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745161) (lf 1130522262853320712) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 140746884251660) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140957193) (lf 107212585271320) (lf 1062950674377605176) (lf 1140957193)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 138001863180336) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443654324) (lf 828743700665794580) (lf 16443654324) (lf 16443654324))) (node (node (lf 1677910025) (lf 13423370312) (lf 1071984262045827152) (lf 1677910025)) (node (lf 532537) (lf 7527136372163099492404) (lf 532537) (lf 532537)) (node (lf 1810643) (lf 8707502788712033533960) (lf 1810643) (lf 1810643)) (node (lf 141304358772929) (lf 8707745990788493377558) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335443) (lf 3293509) (lf 8781695104366632828964) (lf 1335443)) (node (lf 7046750245) (lf 9664692240) (lf 7046750245) (lf 7046750245)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 1153030365385375752) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3416479) (lf 1044942872669356080) (lf 11476770955)) (node (lf 131403384971407) (lf 117657945423896) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 1130533258238197772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735783) (lf 7969732108252646506510) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731932296) (lf 1080958479508570156) (lf 891820483728162884) (lf 9731932296)) (node (lf 9002857885867424759956) (lf 9372026947921477763116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 140754334187576) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1098959680724140052) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252196339615170568) (lf 1015875) (lf 9076861052532334362712) (lf 84628054252196339615170568)) (node (lf 516147) (lf 9371864822732938641460) (lf 516147) (lf 516147)) (node (lf 1810637) (lf 675614716265152520) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 8781713111068560949270) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 1098969576328527910) (lf 11074117765)) (node (lf 7046897673) (lf 7895981166252251250712) (lf 7046897673) (lf 7046897673)) (node (lf 12027736542807803314182) (lf 9371909871923351961676) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 1153049057083326472) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 1044953867785797680) (lf 9731940485)) (node (lf 35737416622097) (lf 7895990184446622285868) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 1130493676490096662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913489) (lf 9002839848374808018958) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243022086067363844) (lf 12080930868) (lf 9002983993249698086980) (lf 1243022086067363844)) (node (lf 101717107957911) (lf 864786794288775214) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825560) (lf 8707601875600417259542) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12684796045) (lf 83572547584016) (lf 12684796045) (lf 12684796045)) (node (lf 4362575925) (lf 7896071254737473241142) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 9002749773083725561864) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 9076545771971115532324) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 9076689888258703278118) (lf 9597689991)) (node (lf 59926672416781) (lf 7896017195049270280216) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 1008923972597448790) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 828739301008605196) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 878296495538143256) (lf 140753998102576) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7896026213243641315372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681671) (lf 1130537657895387172) (lf 16040681671) (lf 16040681671)) (node (lf 1153054011731837160) (lf 6051207677487115059220) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118207768879251) (lf 1144021519950659638) (lf 140750776565830) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 1130537662458789992) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 1071939182068629526) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 7527055287578597376016) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 12214829110) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 74772159791112) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 7969822192339821985828) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 1044925280483409956) (lf 1106053)) (node (lf 3691372583) (lf 8265042144118633463824) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151800) (lf 8855446067257749012544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 8707745983091911983112) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 3457393) (lf 882806686598234160) (lf 110510650499205)) (node (lf 61026184060967) (lf 7527172385566955733016) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 1130537656016338952) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080994218402152652) (lf 9076861010750892507148) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5435957261) (lf 783720897659125804) (lf 8560262128882793775160) (lf 5435957261)) (node (lf 101716973740181) (lf 9371864818334892130348) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192721) (lf 138004279394352) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800691) (lf 1153022669609173012) (lf 8523800691) (lf 8523800691))) (node (node (lf 48929945346057) (lf 13690830915) (lf 1071986461069115472) (lf 48929945346057)) (node (lf 101717107974297) (lf 8855301945472603127860) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 6789068426640514777096) (lf 1827019) (lf 1827019)) (node (lf 141304291655872) (lf 8707754997987748134934) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 872488965) (lf 3227975) (lf 9003074047650059616292) (lf 872488965)) (node (lf 3825524745) (lf 8855446040869469945872) (lf 3825524745) (lf 3825524745)) (node (lf 11953940559313576148996) (lf 9371909869724328706120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 1071931485487497224) (lf 7449927751) (lf 7449927751))) (node (node (lf 909820592747806859) (lf 3539325) (lf 140750642249776) (lf 909820592747806859)) (node (lf 1071961176664260774) (lf 139648178307096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1663051) (lf 1130494775464869902) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 9002749776382260445198) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570453523) (lf 107213927448620) (lf 9002902928456405270596) (lf 5570453523)) (node (lf 1499191) (lf 7896017207143898185774) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 1153049057888632852) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 117660831416406) (lf 9003074085033454960744) (lf 101715094462601)) (node (lf 1564861) (lf 12080611380) (lf 1564861) (lf 1564861)) (node (lf 794719) (lf 8781325793804024987656) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 1153052356557783062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 7305739406784581795878) (lf 13221798021)) (node (lf 1400875) (lf 9371720692151699734552) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 9372026965513663807564) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 1153051256106614792) (lf 1908841) (lf 1908841))) (node (node (lf 13758505101) (lf 9664225296) (lf 1062977062656868400) (lf 13758505101)) (node (lf 3288702993) (lf 7379508371979579588652) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114897932) (lf 1130538756467507222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695729) (lf 8707754993589701623822) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 98964368547892) (lf 9076843027138708570180) (lf 10268876933)) (node (lf 101717107859607) (lf 8265042160611307880494) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 138004547862608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693417238545760312) (lf 1153011674626949142) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14765490324) (lf 9371630615761105649680) (lf 14765490324) (lf 14765490324)) (node (lf 8389107765) (lf 7527172402059630149686) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 6789149491433807593480) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440927) (lf 891802890870849572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3228003) (lf 1062940778772955174) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 9371756720948718764056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745223) (lf 1144031961553010774) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943787) (lf 140746883989516) (lf 16040943787) (lf 16040943787))) (node (node (lf 783705509597364358) (lf 878300893584719896) (lf 8707746009480191049784) (lf 783705509597364358)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 1130504672680280102) (lf 16040648847) (lf 16040648847)) (node (lf 140753663525096) (lf 7305649324896429572116) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118209782145171) (lf 12885450816) (lf 9003056051943247773766) (lf 118209782145171)) (node (lf 3825655861) (lf 9371909855430677545006) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 1130538762238869612) (lf 119311441666201) (lf 119311441666201)) (node (lf 115457101795695841518534718) (lf 7231952421693516349462) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 8855446061760190873654) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 1071931485487235080) (lf 1892547) (lf 1892547)) (node (lf 3391789) (lf 9002839860469435924516) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1107975676206120996) (lf 1597573)) (node (lf 819750800901554310) (lf 112159850332176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 140750441906360) (lf 112163608428616) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1153029265873731592) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 1062950674377408560) (lf 7379382255801213173892)) (node (lf 91276186993368266130636814) (lf 8855337958876459368472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 1130484879725854732) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994217999302828) (lf 6051207674188580175886) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 1153040264211398712) (lf 44533509398537)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755344) (lf 138005219033136) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986667575) (lf 9002893894868871446548) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 1080976073842098252) (lf 1108016358136594512) (lf 5972893717)) (node (lf 105565532897460) (lf 8855337974269622157364) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 8707529810309797806088) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1098960780235767830) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 1153055656032239652) (lf 4630618117)) (node (lf 3288637449) (lf 1143993478646038544) (lf 3288637449) (lf 3288637449)) (node (lf 1026932878649893058) (lf 1080973870054113352) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 140750776483888) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 8855446045267516456984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925323) (lf 140754333843470) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 8560036925811680657422) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 1044942872669454404) (lf 12013723795)) (node (lf 65424633258007) (lf 7896026214343152943150) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 1130538759554515012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913337) (lf 6125057705276382412822) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280490633) (lf 139651063988348) (lf 9076870070726705397868) (lf 119307280490633)) (node (lf 1564851) (lf 9371909858729212428340) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 738665108900970504) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 7231871364596804927524) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 9076626837863919976486) (lf 2617319431)) (node (lf 15772000427) (lf 8264925054926368129048) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 14362312790) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 639588118269378572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13758734477) (lf 89619862355984) (lf 1071986461069115440) (lf 13758734477)) (node (lf 62125695672337) (lf 8264952087519248678956) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793800333) (lf 1130504672546062372) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 1107963581578215438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 810731505810817156) (lf 900819991971561526) (lf 1153051260133146692) (lf 810731505810817156)) (node (lf 135801968418967) (lf 112161863598126) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 17181925456) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8707610882799672016918) (lf 2056435) (lf 2056435))) (node (node (lf 1288081174635397134) (lf 7527046280379342618640) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1581245) (lf 900819989354315830) (lf 1581245) (lf 1581245)) (node (lf 140752589668568) (lf 7969741112153366380552) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 1062939679261065252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 8560262118987189125158) (lf 13355901063)) (node (lf 130303739125925) (lf 100065759117336) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874309) (lf 1144046255204171888) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930667) (lf 9002839847275296391180) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175854093) (lf 918841536568459288) (lf 891813886658396216) (lf 26939175854093)) (node (lf 1482805) (lf 9371810775139363586092) (lf 1482805) (lf 1482805)) (node (lf 130855441318030) (lf 1130522264866586662) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880275) (lf 828743699055116308) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386017198226) (lf 1008913531800387648) (lf 1153051260267364422) (lf 963870386017198226)) (node (lf 466999) (lf 7084369478396991160372) (lf 466999) (lf 466999)) (node (lf 119311374549144) (lf 5239505895649074839560) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 8707691947592964833302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3557138469) (lf 7379517363785671557136) (lf 3557138469) (lf 3557138469)) (node (lf 17114341567) (lf 109964048269376) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 7305739390291907379208) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 882795692287361060) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 9002983975657512042532) (lf 1597575)) (node (lf 8486322024707295297670) (lf 9371864802941729341456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 918844283468480584) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803498022609028) (lf 3187075) (lf 140749836845104) (lf 900803498022609028)) (node (lf 91277957943850287122137102) (lf 8265060162915189489688) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 1130511268005314572) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503521126143666995246) (lf 6789140487533087719438) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724123619464) (lf 11543273516) (lf 9076861034940148318264) (lf 79724123619464)) (node (lf 134702591025301) (lf 9371909854331165917228) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 138001057972280) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 8707754996888236507156) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3825410057) (lf 15033172035) (lf 8707908156658962727000) (lf 3825410057)) (node (lf 105565532881048) (lf 7896125296833490157620) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389402717) (lf 675614714117668872) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 9076770944255903072278) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 91264834207782) (lf 10000343173)) (node (lf 7046733833) (lf 7084324427007554584600) (lf 7046733833) (lf 7046733833)) (node (lf 1026932878448541828) (lf 131955086458956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 734170311808974864) (lf 130849266335792) (lf 95117487743115)) (node (lf 62125695688749) (lf 1143997876692549656) (lf 62125695688749) (lf 62125695688749)) (node (lf 59928820162629) (lf 1130504671472320532) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 1062927584633159694) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 1144009973803499566) (lf 1107993268392165444) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 105564793733166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1130531063107223622) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597337) (lf 7305649325995941199894) (lf 7852597337) (lf 7852597337))) (node (node (lf 972861642219094152) (lf 6715299469142098378768) (lf 1153056760912593012) (lf 972861642219094152)) (node (lf 2056371) (lf 1080962874937835572) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 738665111048454152) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 8560036937906308562980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9002893904764476096550) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 7084360455804573614104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 738667307924226060) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448974183116652550) (lf 1143993478645571600) (lf 1108016358136594480) (lf 9961448974183116652550)) (node (lf 62126769446929) (lf 7084369473998944649260) (lf 62126769446929) (lf 62126769446929)) (node (lf 990904631520952460) (lf 1130522264732368932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 8707908115977032499214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 963870386754863158) (lf 1062958370958999622) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 117659421818926) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 1130538760896692312) (lf 5973401625) (lf 5973401625)) (node (lf 14020088513050675216444) (lf 82468741185558) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 532497) (lf 774698309066784784) (lf 532497) (lf 532497)) (node (lf 1564735) (lf 9371864823832450269238) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1153012773199069192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 140748494602276) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3211631) (lf 1153040263003439142) (lf 1677860873)) (node (lf 130303739076749) (lf 9371765728147973521432) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1130504670667014152) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 8707754992490189996044) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361898505) (lf 963877532842246168) (lf 9002902921859335503928) (lf 44531361898505)) (node (lf 64325255864341) (lf 8265042159511796252716) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 1130537658029604902) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 1044916484390125588) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 1062968266563715152) (lf 1253401)) (node (lf 3825639449) (lf 7896026217641687826484) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 6124958618387998687240) (lf 761931) (lf 761931)) (node (lf 9445881521099197104318) (lf 1153022669743390742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 819734305340571664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656622) (lf 117660629778496) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 8707691939896383438856) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1153029267752779812) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 286731) (lf 3359035) (lf 9076689887159191650340) (lf 286731)) (node (lf 1026919682161262724) (lf 864770301614358544) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197744825) (lf 8265105220901695832128) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315693605) (lf 882780299124572168) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 3342703) (lf 1153051258119880742) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 8265006119719660945432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135754527527676485877828) (lf 1130531058946473992) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507057823949) (lf 8707836057283482812428) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 26939175837705) (lf 1144003925751349272) (lf 1098979471933440056) (lf 26939175837705)) (node (lf 93091568007182266614972436) (lf 7896125292435443646508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843418129) (lf 138001997414448) (lf 62127843418129) (lf 62127843418129)) (node (lf 134706416615604) (lf 7969822183543728963604) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3825410071) (lf 963880282359513160) (lf 1099005860212703312) (lf 3825410071)) (node (lf 4362543129) (lf 105565196386356) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 9002650693891923230728) (lf 1810635) (lf 1810635)) (node (lf 141303419248833) (lf 1153029266813255702) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597587) (lf 3342661) (lf 9003056033251550101540) (lf 1597587)) (node (lf 3825606695) (lf 139647641436176) (lf 3825606695) (lf 3825606695)) (node (lf 1613893) (lf 13422788680) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 972852292208951304) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3441021) (lf 1062957271447273520) (lf 13624254603)) (node (lf 131404458746023) (lf 123155503644696) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560262138234951729288) (lf 1130537656284774412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194343) (lf 8560027918612425900046) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1080971124496269356) (lf 7969885260326791331908) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1144008871808827436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130512371275055172) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365782) (lf 140747421122580) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84122774184073) (lf 1597564) (lf 1153051261475323992) (lf 84122774184073)) (node (lf 516139) (lf 117659824472116) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 7969669054559328321544) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 9003074039953478221846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 1107976775717486630) (lf 13221601413)) (node (lf 10920940896786177097736) (lf 8264916047727113371672) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 98531217821732469624815622) (lf 8855446073854818779212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 8781713103371979554824) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 900799095143424016) (lf 1062968266563715120) (lf 95117487743109)) (node (lf 62126769446959) (lf 8264925065921484406828) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344237589254090412032012) (lf 1130531059885998102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913457) (lf 9076626824669780443150) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 12080144436) (lf 1153040265016705092) (lf 10268876947)) (node (lf 135802102669491) (lf 7527172397661583638574) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 140754334302278) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 8781388851895389683734) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 14832279693) (lf 7895891089861657165840) (lf 14832279693) (lf 14832279693)) (node (lf 4362575917) (lf 8265006136212335362102) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 9076536749378697986056) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 1153012775078117412) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1153030367398641702) (lf 10134560903)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 9371954913417183887446) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 76971183046668) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 783715955561054232) (lf 7305793459875714990136) (lf 11745239183)) (node (lf 12282405043) (lf 8264961094718503436332) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 1130538757407031332) (lf 13624729743) (lf 13624729743)) (node (lf 132507124990184) (lf 6789077440436839301140) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 8560262136579375169606) (lf 100615582834823)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1130538761970434152) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529086) (lf 1098960780235505686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 319523) (lf 95667175669776) (lf 319523) (lf 319523)) (node (lf 516151) (lf 139650191573046) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 972852292208689160) (lf 1876131) (lf 1876131)) (node (lf 3506473) (lf 8560118002699601379364) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1062939679261327396) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8855337954478412857360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151800) (lf 1008911877969543232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 8781532959386884407304) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3482023) (lf 101160438923312) (lf 110511187370117)) (node (lf 61026184060943) (lf 109961363914776) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1130538755527983112) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218402152620) (lf 1153051256375050252) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44533509398541) (lf 810742501865848876) (lf 8781623057767711047736) (lf 44533509398541)) (node (lf 134702591025331) (lf 123156845821996) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716473473078755400) (lf 138004547862576) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523800663) (lf 7305793440084505690132) (lf 8523800663) (lf 8523800663))) (node (node (lf 48932092846103) (lf 13691805772) (lf 1099008059235991632) (lf 48932092846103)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 7305577260705321746440) (lf 2056415) (lf 2056415)) (node (lf 1157564758318907584) (lf 1153030366324899862) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 9076861023945032040484) (lf 1409359877)) (node (lf 7046897703) (lf 1008885489690476560) (lf 7046897703) (lf 7046897703)) (node (lf 11953940561512599404548) (lf 8855446071655795523656) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927719) (lf 1098953083654373384) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3359103) (lf 108857020432432) (lf 1155085)) (node (lf 1071952929991475342) (lf 8265105198911463276568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679563) (lf 137998239137806) (lf 1679563) (lf 1679563)) (node (lf 16175194287) (lf 9076536752677232869390) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 1144008874291871788) (lf 9076689904751377694788) (lf 10134659219)) (node (lf 31339772698647) (lf 8264952088618760306734) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1130533261996294212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050110474928310) (lf 9003074038853966594068) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119307280507017) (lf 1144031966183538774) (lf 9076861061328427384936) (lf 119307280507017)) (node (lf 1548467) (lf 139650057355316) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 9002686722688942260232) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 1153056754604359702) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3424599) (lf 7969822193439333613606) (lf 1105927)) (node (lf 3154485291) (lf 6715398552731947221016) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 1144026463994871884) (lf 13490512007) (lf 13490512007)) (node (lf 7584161865) (lf 1153055654153191432) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552868493) (lf 13087408144) (lf 1071984262045827120) (lf 112711552868493)) (node (lf 7583703085) (lf 7527082324569524437036) (lf 7583703085) (lf 7583703085)) (node (lf 112713566560397) (lf 140754333909014) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722499121) (lf 1153030365788028942) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12147957909) (lf 1144013272338382900) (lf 1153049061109858372) (lf 12147957909)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 138004682096720) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 747680004737122326) (lf 1024123) (lf 1024123))) (node (node (lf 14765490316) (lf 6420241635954756255760) (lf 14765490316) (lf 14765490316)) (node (lf 8389107757) (lf 7896107283534492270646) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 7231871349203642138632) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473695) (lf 90165322580004) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3260771) (lf 1071947978161913894) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 7084369463003828371480) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964745) (lf 1080987064193646688) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 7231952416195958210572) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 819744752580083736) (lf 9002893914660080746552) (lf 1187857)) (node (lf 16308953267) (lf 8265006130714777223212) (lf 16308953267) (lf 16308953267)) (node (lf 16040845455) (lf 1130511269750145062) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 738671708118220820) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145159) (lf 13087801408) (lf 1153049061244076102) (lf 118209782145159)) (node (lf 4362543159) (lf 8855446057362144362542) (lf 4362543159) (lf 4362543159)) (node (lf 123709622395033) (lf 1130538762775740532) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304358953199) (lf 7305739397988488773654) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 1040447) (lf 1008906380411404342) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 1098953083654111240) (lf 1892515) (lf 1892515)) (node (lf 3457325) (lf 9076626836764408348708) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 140748494864420) (lf 1138823)) (node (lf 1035927981531652258) (lf 7896125277042280857616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 7896125307828606435400) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 891787498379329544) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 3449251) (lf 1071957873766367280) (lf 900799099506311300)) (node (lf 91277957943850287122169894) (lf 900803496679899160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 1130493675819008012) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 1153003977508569102) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 864785697394393132) (lf 8707908139066776682552) (lf 5436219409)) (node (lf 134702859493557) (lf 8265105209906579554348) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078722576) (lf 17181925424) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826975031351) (lf 1153029266679037972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759285257) (lf 112163273277516) (lf 1108019656671526992) (lf 31337759285257)) (node (lf 864792845495992472) (lf 900818889842688052) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1126021967398977738) (lf 9002677715489687502856) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3195139) (lf 140747555340310) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1153056755543883812) (lf 4630683653)) (node (lf 7046832165) (lf 6420241640352802766872) (lf 7046832165) (lf 7046832165)) (node (lf 918844288368394372) (lf 1144024264971616328) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 8707836055084459556872) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270329483274) (lf 3473791) (lf 118753162035248) (lf 9887797121270329483274)) (node (lf 3288719405) (lf 1008889887736987672) (lf 3288719405) (lf 3288719405)) (node (lf 1663115) (lf 1130493676355878932) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 828740400520232974) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 1062957271447371844) (lf 14161207443)) (node (lf 65424633159703) (lf 8264961095818015064110) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 140754334285892) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 738672805482364950) (lf 7986815065) (lf 7986815065))) (node (node (lf 119309428007061) (lf 6346364587667236257808) (lf 9076897092324469669996) (lf 119309428007061)) (node (lf 1564843) (lf 8855446060660679245876) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 6789140484234552836104) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 1153022670817132582) (lf 4764803079)) (node (lf 11745452171) (lf 8855220865286147522584) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 139652339056726) (lf 14430036103) (lf 14430036103)) (node (lf 132506789388489) (lf 1153002877862707212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046280383705464964) (lf 79173159247888) (lf 1099008059235991600) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 8855247897879028072492) (lf 4362477585) (lf 4362477585)) (node (lf 130305886822541) (lf 1130511269615927332) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510795824) (lf 8560262105793049591822) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1237015) (lf 900827140072210486) (lf 1153055658179723332) (lf 1237015)) (node (lf 135802505322663) (lf 7896125293534955274286) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 1130531064315183192) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 9076545764274534137878) (lf 2056427) (lf 2056427))) (node (node (lf 204817) (lf 94567664025616) (lf 204817) (lf 204817)) (node (lf 12685058221) (lf 112162400469046) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 8560036922513145774088) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 1071946878650023972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 8707836071577133973542) (lf 13356032135)) (node (lf 130303739125901) (lf 8264961083723387158552) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120437257) (lf 1130493675550572552) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 1153022669072302092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 10201096216) (lf 7969885253729721565240) (lf 44531361898509)) (node (lf 64324987412517) (lf 7527172396562072010796) (lf 64324987412517) (lf 64324987412517)) (node (lf 130856783528078) (lf 1130531060959739942) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 882786895388868628) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026202252887867526) (lf 1080969474624847936) (lf 1153055658313941062) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 7379517383576880857140) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 630578717843881992) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099734106334) (lf 8781478923887937257494) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6778363941) (lf 7527091316375616405520) (lf 6778363941) (lf 6778363941)) (node (lf 12819292335) (lf 8265042170506912530496) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 828737103596027912) (lf 1990851) (lf 1990851)) (node (lf 3309873) (lf 7969876235535350530084) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 9076770951952484466724) (lf 1204363)) (node (lf 3288653861) (lf 117657408552976) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 9371864833728054919240) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 8781541966586139164680) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3219847) (lf 891820483057057840) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 8855355973274968883224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107668906121) (lf 137998105182220) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584177088541573166) (lf 7231862345302922264590) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 79724123619464) (lf 13087637548) (lf 1153051259327840312) (lf 79724123619464)) (node (lf 103915996881045) (lf 8855446056262632734764) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 1130522266074546232) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 1153030366190682132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5972893705) (lf 15033983072) (lf 9003056061838852423768) (lf 5972893705)) (node (lf 516157) (lf 8265060178308352278580) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 6789077433839769534472) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 1153040261929697302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 972868784883105830) (lf 11074084997)) (node (lf 3825606665) (lf 7379472332187444281368) (lf 3825606665) (lf 3825606665)) (node (lf 1630279) (lf 13691224140) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 8781695088973470040072) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 878285499884830736) (lf 134148203872304) (lf 112709673787531)) (node (lf 4362477615) (lf 7084333445201925619756) (lf 4362477615) (lf 4362477615)) (node (lf 44535388872717) (lf 1130531059751780372) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 1098956382188994574) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836929063844724740) (lf 1144021519413788718) (lf 140750642348100) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 7896071250339426730030) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 1130533262130511942) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 738672807629848598) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850667668) (lf 7084234350616960499728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056363) (lf 1144013269855338548) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 7969732104954111623176) (lf 2089183) (lf 2089183)) (node (lf 3277077) (lf 8707610890496253411364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 9076680881059448520742) (lf 2617434119)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 16107143280) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108541542600) (lf 6789140486433576091660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 1144021517400522768) (lf 140753461166128) (lf 96216999387275)) (node (lf 91882494649641645491191824) (lf 7379517379178834346028) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1062962225558880396) (lf 1130531060825522212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 1153049057485979662) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 1071965570347958342) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 123156980039726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 140754334449752) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050138345532) (lf 972859988790083606) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 794641) (lf 9371720687753653223440) (lf 794641) (lf 794641)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 828737101985349640) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 7231952429390097743908) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4899086345) (lf 3244399) (lf 8707908129171172032550) (lf 4899086345)) (node (lf 846771849111306380) (lf 7379562404179991855128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333810761) (lf 1130511267736879112) (lf 57730333810761) (lf 57730333810761)) (node (lf 68726792233005) (lf 1153030365653811212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3288473615) (lf 1008895936929988632) (lf 9076689898154307928120) (lf 3288473615)) (node (lf 64325524299813) (lf 8855337969871575646252) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843418185) (lf 1130538757541249062) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 1062930883168043028) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 1144021520621748288) (lf 1098997064119550032) (lf 1677910037)) (node (lf 466997) (lf 8264961099116549947444) (lf 466997) (lf 466997)) (node (lf 778315) (lf 639585917098639368) (lf 778315) (lf 778315)) (node (lf 9408965512754617893054) (lf 7305793441184017317910) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436549) (lf 7379562399781945344016) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 8781478916191355863048) (lf 7315726437) (lf 7315726437)) (node (lf 3473717) (lf 891802891542118436) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p35089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d2e018931c8e5f183c39753498c1e1c1a99fc04b267d4cee2ee86e126754d1e31e9254a68b07b410d53438c7a07b41ac821aa68300ac0188ff5083e184499fc49908754cf63709016a67719948085339883218c42938446a66f3cfc99ac1d31d454cce91c9012a663485c415532f901e20ca996c31d02a94cae0328ea300ce4ca60e98f3ea64f163426d53258be21aea29ec53d0a72165a991c35120294c86347931f8be21c0298ec4170c1210b2941c7412025154621084912505153e2a7858b0aa14c6e0738ea2a633105c03084630a5a4c46987931102c14c5e2bc844b0ae54c560708120a627186c9425311a5fe20ba987c6310a5a111a986c1af2617019c04c43638c8a01ac22d436186c20ed41b153098076046496753078c1e197a3dbc8910f6d4c162a0845aa60700440068170a60300340b952ff91061f12195c49f01350c9e19583af064d4bf62dd844b0a914bee2da85cea42b01dc90a52f98b6e174a97bc5bf0d561dda914c3fb245105e61e483c5078e2b620bac179003205d297ac37925e14bce0f5804504014bc61c4838514b91c2625784f28e0b1c242f187048d2b007c06191de8d231a542f08690a5df1d3c2cf80b10afa19fc976c26d25d722a43f7c88f0fdd4ba637f8c02a5cf072c09791dea5cb13e427880ab01d94b8e09d8028a5c3075c0ee8a88a5bf075c0ee88f0a5bb04bc0b952db8bbe4b662f086baa5af163c27951dd85361d448ee52d58de24aea969c12f02a94b4605180eca59f028c06b52cd8ea61e32397c6f10e0d1cae39585eb0e5d4b2e85d90bd0d7e42e2964c1d703be2ad2963c5a124c54b161f9922aa587160c2c384f08baf107c2d0843c8bab175c2c185d4a583168c93152bf867a22d4402c89710094af638a870f14f94aee31f876f0e514ae620f861b08794ade0ef81d703ba2a1a95ac6ab0f194ace1a8854aa5631dd41f986baa55f07bc1298028a55b0fcc20552ab81ca048a3cac79510521112954c01b0bf54a9e31a84458832111221ac41f08694a9620c8063088d4a8e20f804108793b6e0d78edaa54307b432185faa53f1dd4203878a8f371f7c3cd883108914a7609b85390a454a6e2db84f2a533190c0348218a52f026404d806502414a564f886ff14494a4e93a8844a52320a444e87a2a51f344c946c7311a294a2e3988d52a513120c2348c809a4709441554cc19a460be466051d38e9e474a943c6b901da13ca942c41f09364a0e020843aa50317ec3aa86f50b2d1f5631b865a83f307943ea81f8a4ff0f7c2024895914e1d243cec79d112949f61e4875aa4f71944161820d208149e62ce8758a4ef105c21544418832110293ac89d10511d6e3a7875aa4e7041408981111ccd3b9e0c88185033a3b9a935c4d924d549c6032806b09e51d663a78758938f271c0af89bca4df1d3c1e6875aa4db18dc32c526b8e0249863aa9260a4d3185436f868d238a1a3a933c4170c0211d42155265832a2a9a931c5b70b9d49863798596a4bf094405480eca4b71d4c2de87230ef515f61e7867f0ebd13362dc925a899313242be84cca4bb167c33b91d2a4b71d4c3c2841587ea1df2209c1eb007e187418d8206813b10541d6841281370274006809a9db7019c04d4ec7809610da761d1cd10bd1f1e44b87c69d8319343248ec31d8e3b6c760854706b21cb439f86f11db13b1e32487430e7a3b1c76292518a8e494292cc3fb0efd495e30884348f5318943d4525583da0d3410d47998a7e116a09fc799027d494e0f6863d043149461ac9238a49f02a415080eca49b183c32d524b8c8a492637883510e59491e17783c0a48b0b9c1ae52438096055276bc12f02ed3b0e7618ed70e723b02761c73b0e6e3b0a3bfc7530efd134e30b84d308794906128827ea47f227c3de523d8c3e013421c413f8f7a04fa91dc85d104948e6378872c90ab04c41e0462591062152311c6230c4a437291bc5a1246b12bc26e52338c8e086a10ec1ed043948c609a8170a45f04bc0b8522d8b46470a915c251056148a63a985bf0d721df2913c1ed0c920872912c3d50821488e410922191221ec290fc823243b220c3df4879912221e290dc6f10e0148662d084dca42f227c40f52158c92086a3f6c8a50fd921464338850909f1e7442752138b4a48461ea81ce8fab209442e87d4a41f0f4c8f94853903e227c42951c58b4a47123bcc7530ef14836106829ca4171bfc1e6875ca41319440fa8fd2a40f199c347520591121b5a901c7fd112e229a457c8af11621fea900c251055947fe31c86588cc7177c39446618cc2177c331488d8c7e1ca2444c8af116222223cfc79f111947f68e688a0a3f70f4c20551f98722472a15ac3bb056947de06981cea3eb07bc0f883c0a3e7094414251f1a3ca10128f7c3c9078e2c028f6c423084a165a8e8d1d10db547ae33c826ca3d30b9c12883d70781479e3a7837b0dfe10143ad91e59146204a8f1c3d923c3053c0e651df839e072c1ec815490330b8c19e47d7913a1f5a3d0c7a1103121a63ca88690bb947768ec876aa3b7059c0e051d9916e1fd644787f4a3af0a6c44487f191621fc28eac12f0051474e36b875f23a3222c451c8a511451f2645887c8a39f22e43e8c8670fa1473645888aea3970f4420551c987ae0a028e3c8af116220428e2c0d523870f6c0e751c18962136a8dfc4b509e1) (ReplayFast.packedGroup 6 0x3fd420b817d03663bbc01b8a0b085a208c44187bf03a61ffc75181191cc14ca67f1863b092e197c307901326224c8e3a0900aa623404c7f1879926f13b5e0158041263a3fd2542c03d01250b7e20182cf150a47ec522414587a609fa0a0cfff000a36f480682df028a05f476b8f3f268e3ee4988849f093a402c7fa8141012600f40ca8eee828318d4031817d083202340ca8eef025e0504223882b113e207c9918e61006a4c749969012a647018c08c8fcf1d460a2c9978170a6233b5c79f817d013200f47779311032a402a988d3471f7219847e78099007639840208ff5005618d40318419270e111c4158831113e21743d787df26220cb498153118c6a018c0f3820f051a0adc808938901713b5e76b849f0312402a76bc17d013200f4183c17f1ddd051680680051b7a0b7c7ff933b093e12747fa8145025606b44e241418a4a149c99181768257402c0028dbd1ffe106479f80610a5204ac31a84471056227c3de8141012600ac01e83071ddd0506294841900c2111c415889f0f7a06cc7778129006e0502095cfff20163cfc2948061201a00146de84191f7204ac0f6863d043606cc196834f1dde40540949310828b40340028dbd1ffe0b7c99d849d1fea127c805809126524db47e793471f7218d40318e61006a10649c7839905ea051418e8ed72026111c998931c828b18d40318e61006a106477781450f7e220c41784470a4a05d29c7c06306a24cbc80a828d26724044415889f103e4c7480990172717183c37087d4a6db40340028dbd1ffe0b7c99d849d1fea4ca47308035011a024424f900b08323cfc0308529025618d4223882b105e227c441881f0f7a1f1498e90130ffe3bbc18e8399065a058409381548fff00d4183c129028104ae7ff900b1e7e14a4030900d000a0d9c20c8fb903da18f410d832d069e40542a7930f105e091c39988830fca404c3e2888f02c21ffc0958129060e3bbc18e8a64a6533ffc16f933b012212747fa849f201604647e78ea300ba4ca47dc86350516074c79f936d265e0e6417a938b245e3bba9c5c05d083200dc98e90132716111c415889f0f7a05129c5c5250a4e405431c9238a65f18d40f3832d06a2083c80a87e1265e4ce29b6cea300ba4db2994cea30c7a4954994533b94164cec79f81ad151d4cee99d8fb90c6a018c9c58e61151e10640dc81b320163bbc29481290066111c415889f0f7a05029c6c41f08754e2e08c9334a677198420c81ed0c7a495410d865f260e3cfc196834f0bfa18348098061202a403c37786310a5a4c3c415882f113e220c43587c502c2002499d9016a713130c36e900ea70f14942ba42df9fc60b7c2fe9387093e12748058ff50c0a403c39d9017202a1b8c9c153878cbe18f49be53858c1e4e0e31c865aa6c707b431e936304354e0639a901285bf0b7c9becfb926fa3f8a9bdc3bb05550b7e7ff937b1cc23f8c16f849f20161d0439d9013202a1fde307921a8857196c2fd82590d460ac216fd3551fea00d431e81ed04320a2420c86610cbe1af4306900f098610ac412885d0fee3f3c132840305bd4dde4fa9377080627fa9bdcfe326f64dfe7dc937d844e3f3a9b5c81f113e018c9b5537b9fc607b431e821b26f6127c805937d1e7e4d8e1ac9362a6fb3ffc9bd849f201618f40f6821905123f8c442c52900c210643a09013202e183c32d86bd0dc61b8480790110c5a19944428446a6f718f40f6821b00763f8c04b865f0232183c751901303a63cfc1ac93798e6a40529bbc3f106b60ebc205533da67a40429aac63d000f12749aa4005800e00129bac35102ed4dce2c88548a6b3107c0239358862b0c549b7c30d07814da625784f6a6b7199434053058c7610842499304a6b3135c21c535389aa133c2cb4799884218e42498798a68318b4222400782223f3a002d00d000e00149b747bb8bd61c02002c5fd03da18f410d865b0cbe0cb43dd901526d23f8c92a8f3f000a3fd4302931ba6b2403a002c499091e402c0028ffe8f7718f43dd488782d607021abc05726710d4e1a983570781001e003900c800b06343188004800f001c9ad863d26dd001e9b79341000e4c6c4638ff5201618ec9b18fe324aa221c79f531b918e3fd4018900b26363ee402a9353103e227c3d2819f01054c6e31d87bb83da1eec10d48c78c76123c9aa4887831a014c20b803101061e9444f881f08591eee1a793691fc5001e9a0863b0842403c249845b0cbe198498385410a7e179c30890131e7e40547fa86ef00a6105c003821926dd001e35e82890d5e4044332862b0d3a21f4443889f101e21ac3dd85dd000e231c06e931a910b20c434e885d11094d067ff936926823f8a9b8c31d0e0d4d069a0936f9f7220a61148fce800b015c20c8529088e20a4417889d11061e8c3e28004a6db207c44f936b90564a9a9a0c057083207b431e925504363cfc196834f202a4c3c2968829105e227444187a30f8a4d04805818d000b020c0028160a683015c9a0818501054da611f8fcea6cf183432d5365a02213b4751535b8c1a4d6a9b1c73b20294d861a7821a9daf14942948f3f03523b5a99fc41f267d4d7e371865aa6bb4c7c346535b8cb64d663719016a6af4054399930720254d56308865e8d3f1af43b186ab20221994146869ea6a7105c018842ca6a3039c091534f84b20f029a6c4ed0245)) (q (ReplayFast.packedGroup 6 0x1a4125901503da3bbc0028fff19b61cc480993131fea4ccc79f812926320cb410a839907360f4418783f307820a8499a5333800a04ac034824b202a1cc480981b903da336c1a6821504360e641cd864307a20c3c1f9932b87820a8427a523383da0d6491953239fc64c6e00282411f9d4c462c88552a60b0d34039922e825704ac7e752e3869a05d2941c1ed069e191c10b50118e6e402a807c4af09e11a562d28694849707b4125500d8a8215d2216c4170c0210b240dc419103536f6323834f24712206992872690ff105c216487d8ede1c9a43bc0050e7e4cca435c615243520e63138444904b209400247e78fce001234fc1ed0d3d209639b9014903f03a4014481b8a52111a3f3c7431fc51f060d885748f7b07b41a792148f2f07b41ac92148d3f0d3490a448b814e165a21dc739202904ae0958dbc868f1bc430d93708497191c9b041418d724962095c24300090026094818302c10016806812b0c76001422e93072026092c80580091e7e091c21d40099f9e001422e812b201a092c805863b260e404c21d800508ba050440d8dbd025601ac80688291dde092c80581830252002402f863b0cbe183480785e3118e3fd4210845b0a4a19841a38161065a1ca4355869f0dd221f43c1889f072a1ef417a9362868f04ac806863b000a1174210881b1b7a01ac22d8545028220a477781290012017c0ab88c71fea00dc32f860d201e105c2f385e30cc2079c3e087c5113e220c40f879711024e04005869f0986027c3948e61068e00ec971424b800a11740a0881b1b7a04ac035900d10523bbc4638ff5082e0d9c31d843f0aaa06e42458099107200ec4338e610fce2094125482983664e2240dc82900111fa639685e30cbd1f0e03a93048f3713ac2cb4247884201d42a3845a801304ac806863b000a11747dc8077028207b410d834f087e00241b382470fd2206c41d9357091510ee399901480130014040812b00ee403431d814124aa3cfc029845d260e404c0f6821b069e4054377832d04320a24210845b0a4a231c330865f1fea1af435785fd0c1a105c808900f0c56199434e887d10fe227c448886b0f8600220a0c14120163f8c43b928282834034095814100d610ea0a0c79b028121de095800508ba403431d93068f3704ac002845d201a18ec03b8fe30cbe183c8099323201a001422e812b0c764c4221dcfe30c76001422e8799265500262ee800902c104ae095804f1ffe1064806843b1b7a019c03480651e7e3ee475181e70c6a21dc31b863920224054149852d066e1e6a43bcfcf087636f480680051ffe117432f860d201e198409580651d4601a47dc80671e7e013c99e828b0c6a079c20c887710fe224441687db0892057c10748778cca1b0c34e443b825600147ff84651fea403422e8611003a003421d47d9913e21da3cdc79b041d13e6257859689eb13d42c684f882573ffc20c800508ba403409587d9201611bc23093371b7a3fd47dc8041000e018c31a80990c7205f40d681b3202a3cfc777852702520cdc0b087c5110620bc22447b3913a1eca3eec89110fd1f6620c800508ba40347e79379037219849c780990d7a3bbc008804100763fd473088250c4218f431b86391f72404480a81e7051a1f740318f3f2722083c3ec889f10ee4c6c9c9c2650c0a130c9ad5391865a05c23eec1e700c204a419b852d041e1f7444187c502fe0582412c00508ba403433086bd0cbe17f4306900f04ca130c9c0882510ba21ec340866526794de67e7900d1b7a4de431e82291f714de69bc8dbc825704ac7ff538f836a4e2601e8098a67f184499f5387883e011c21d5379a01a00142328ff50c224de29c0c6111fea17f401b842ea6ff1e049bec5b90ba504ae9be93370256402a9aac2192687039c04d5337800a403423784611b7a4d547fa412b9fc640349a1812b266d4d0e9a1901526fe183c9c0537fa01a18f4002937988ba197a403c8b1100e0eaa9a1d34320194db60be8574a6574054983938082573f3c806863d03da3f8c002845d0256197c10c93070c1a0a84809900f26da00f401d932aa6db4034306900f20263f3c7f1800508ba025c04c8119036a4cae73082831dde0c9c13282fd15a104ae7f1823f1b790016002932b02554d961fa878308214d8e0948183006e050a095c12b00094cee1eb8328a6531bc4393412b82563ee44148dbc825701cc0958f3e9daf0bf40a147ff8bb21112221c419088505067dc8fe3045a36f2095c06f2669001680680051b7a0504077812b0c76125c99493070136025c809817d035a06cc020803b1e7e3bbc7fa8e611dae487c3ff5311a60e4c42997c1b50f6300f404a412b828203bc0028dbd02561ec2442c5e90d1904ae80680051b7a050444280ef02fa06b40dc932f012e1274095532f800a36f48068141110a06b40dc817d01de0104095c12b1fe91ec63d88092910b4cbc24f88851fc6402c9b1937e910b3f8c997849f26fe3f8c79f8fff201618f40f6821905122212997c0ef012e1ec601d8e6102163f3a0a0c0051b7a40343d88140a65b07b490a47b18c76108424b845b0f624c142a3935720151efe0d380988f6318ec24b8f3f2652231c330865f1fea1af42fe860d082e403c3df8099005600ec73084c3085a2094410885d112221ec3d8932d04ca3f3a996c681016a199405093648f7f) (q (ReplayFast.packedGroup 6 0x4e5c448809ea75f3edc7f082271f994bbe9778fe0a75b400c7db822b1f994e5e9cb809f813e00ec01e93aba6b2072a9cbc09f0022019c0b98067272a2274002809f0022010401d93ab035e022c9d4924f113e4e5a9d5c06726564d1c44e8173275306b40d79215a42a3f929a3d347200611d47f9532b88fe11cc7fc409f813e019c002932b1122025c04c930d01de06b44478fe51fc217142338c2b0a4e3fbc3f392691f654e9e2ab856315214e9625b84f6a7474e6479f53958c82116a995d32b27294e8675384751d3d4e7e7de84751f694e7622d85df27194e5604f8067000a4e543db8097013203bc0d68e9d1fca3f9c7f08fc900ba17149cdc6270da211149ccd2930a2d4e5e2e28a0ca72b027c033824727024e4e0d68098a7233a9423f8ea6a7131b443649024a7033f949b1cfef0e6e3f9a452c6bd0d9e22947545355897e499a9a3c46908be3fe29a0c61708714cde39d874320514cce36886cf20454cae0d78574a643162c2c884f2a61f0fdc1ae52f7896e00a297ad2990cc1496e92d8fd0a5df3f341209002a54f02ec01452998f0e027292bc5a307b2073a92ad38d0c363ab24c4c5a30395227e080810d1ca11ede44f900108d2406204fc067000a025c04c930d01de048492a81ed0fce227427a888f0c8608649a282890d5e058c92b922713123a948008fd1203e01743188445105a1edc06e809f0052179432e8241203126262e28c2b131230bc01480bd15fa0b3c7e6925b8a4e3f6a92bc41f005202fc21b5255800a495427a888f24ae496c1b385c5247a4a647d8840317ee027494ec6e10cc14a661138fcd24d33cfc41688490a2e497635e8660a4af495c92dcfbb044e3f4292bc4671f9a089c7db5255912248f691e822f04823ec2927d2630b6e10ea91ecfd3044e3ef2919c6430431489e913900108be3fda913c47308ce3fca90acfbb045e4062905c5170b8215da8fbc7391fb547ae2db870891630cb40ba48a58c1a196244fc47f08ce400a44ec64908b5225e08081171d35224631d845a911f498c2db933291071d3c92e48818c7e2202439c3cf25dd21c6333926890df0f3c8f5486d8d864e4a433c419261d21961ff92f48afb1d3c2be485d8b4a47da3b0c74f0ec110a620b8428885f105c217420f83ce083a223c419088d1d9e3a887668edb1d443b647698ea21da23b2c7510ec9216e3a7920a8ebb1d3c3ae4449883211223afc74f0ebd1dae3a8876a885b11e4216480b90ce202a421c86710c9203e43388428f57203c3d5483190ba20c2420c88f108120de44788368fcb223c3f24835912e20d23fec8970ff9202645288088f2722943c9483d914a20f2400c8b110010b9644182e49093224442447af913e1eba005c89d0015177643985dc90b321c42ee485790de1772406c86d0bb9160642c85809017216c2c0480990ae16021d5c80b07551fe640683aa8f2720241d542e58ff20b92005c7930015405e30a9320a02b17c4347501380ba4d02805c1b906550d8e210836286af11bc1ab4fff83da4a627f1c42525393f3e3a992f69e7f018c9534ec7883e3b1a777c3f323f510563a9841489a7107c2694ea3883e495a730c07324a92096037924e8df71d5437d425d83de09723bbc7530eed1dee3a9877a8efb1d4c3be421983da086210bc1ed042d08260f58208840f07ac103420383d6080a102c1eb040908560f68214886f107c21b443d883e10f2338c7570ce1116e210845a85e707c41794523884a148a100c1eb040110e620f84388fcf01cc91941418b7e0502123c645048d1f1603993468a8f0fe492d430780ee489a10dc41f247904ae01485ed0431001610d812b060e151c002900b035e40322a3c12b092a402c002c307000a1d0c39b873d1fc6405480982878a8e492a141c28307620a1a21dc58709ed0c1e10d812b060e3f8c00287c50876402a3e2c3070fcd1ee635786e6860f04ac99b80691e7e209480587c504361ee424a83068f8b04ac412900b03724cdc03481ed1e7e018402c8fff1d46192424a93548f7304ac412900b03724cdc03481ed1e7e086c2108649242a125410c832d1052026404d845b05124d0c777803b01de149475181291cc2058405087c50f720372412c12b266e404441247b991061ee2183c12b10520c1a21dccdb087510b601b842c9f73039c0904cdb892a108429f836284373f3c0029389202a086c7dc48778cce1a3210dd36327023f8c09580050e62404c80b806710ee05f466d81ed069a0e6c1cc82150436101c204830f0c864caa9c4d3811fc6001409590111f714e061c48876a6c721dc79f83071f9e00149b18fb984563ee29b1c12b000a4d8c7f19011202a1cc48099379863a1c129b1c24100094d662c193338b0e13ca98dc61726b147a61fb91e8a63301a40f692990c860a8c153936290ef04ac002887720161d0c39b8fe3202a4cdc808c069049521de43b93368fc3203c3f04ff58ede1caa43bc12b202206d401e8fff000a01a443b8f3f26363f8c125938f202a126c3988ff520260c741cc8155065a049c98c4877800a4ccc7f18739202a191c2a1835910ed4dc625984e0a6c7086c9b0c34307814d5e25784e0a67b16ec3845011a0224cde99b8fb890fb18fc43e5337800a08ac7e753358082126c98653238cce46fa808d323000a04ac034824b202a404409593230372) (ReplayFast.packedGroup 6 0x3f62458c8b1041d3b960198091000a04047728feb093e125c7dd8fb70b8a4fbc29485271e6a3f140d68fb30e824e7c7e14feb9dca0014080803308ba3ef47f5805d0c4e1114416884927be4ea498e4feb9dca00cc7db93e5092a12449ee8fb5035a4f8a772c005020200cc048817d08ba3fac0dc81ad0366496c24b8e9f279e3cfc4178625105a212441592171dc94ece31b860d0dba196a92dcfeb035a00cc22e925b27c24c7292dcfeb0372496c9d553af8456406292dcfeb035a4f8c9d98ff904563f2a7f5c005020200cc048845d247a127c24b849d275e3cfc9fa882d10923fac2e28fd1044e3f927f5c00527b64fbc28b84bd0d7a496c11386c91fd23fac9ecc60d0fa9496e92d93d91fa94fd67e582271fbd4fce2d28c2a9e771ce439f8eaf1d5a0d8c7584ee5800a4fc428b86bd0ace14a490a8ee50c723cec32d53f18aae287a9f7c88f14514e1635e9384a7db17042b953d3a7a63d2a9eecfbd27ba3eea9f5d0030e863f829ddcf3f105a21242b985c127754fa625e9266a63b4c749e753e78166144a9f2cfb7092a3eea9e6d3e5092a4f329f2d00109223fda9f1c03308ba4ee400281010e8600142e286510a2e211c90b842d27c606cc9d853e383a63b929f0c0051e7e20b442493b902024f7e00293bb0b8a00129eec7431f654ece019849120061cdc39e93b3200d4f6e79f92930a214f6631c9366a7af0fe41e053d5909214629e9cf471e9a0d8c7a4539fa73e3f1a9e8c6f510f94f3624d8ff2a7674014804939f86c613d29c8cf351f761cdc39e8fc524963f0a04fc5a109b500ce04f806900664d5604d92698132482e01d812095234a4c28948a5806a4d521b1c6f110f9027e9348e9b273e4f0c7508e99013e3a541b180331e7e20b4424809b01de0014452818927223a92452cea1000a2a4429484f51d4a18dc452920aa4d3027c9d993cd000a00cc04f8363273e074c79f882d1092026c0779269272319842bb86bd27214f369cf93c3013e3a7a9cfd39f1d323a9c1158e9aa777194428b539f813e074c9db53918b82145a92acfd10a563f6a21cc0410c2210e2913c6af09e90d8e019857506c539462c685d29707168c8ef47b785ce0c8a1b1c00506c64e4475293c308ce3a82314c6390cbd0d8e0198005013e0d8c0e993ba86c7489c020806b013100ce3db8629036a06e41b18e931d3a00cc0428e9b0806394492a8ea70c7a4c1c10c9345064e3ab41fb82fd17064dde1ea840aa4ab3a741208e9a9ca33a7474d82271d3100ce3148363013e1edc019803b273e06e474e8e95000a3a641978e9b112e4dda1b1c62903720d8c019803b013e4f4492a80851ca24f3292ad39f03a606e492a53d18372074c79c8f432657090479b531d83724caa615c3d5039918a61b186291d42027c74a8ea50a521edc6154f3b8c22183c79d8f491cb300dc98e46298c520d8c3db809f1cb202149e88e518c7a086472884f4a7a3027c3db83631cb203bc31480051d3e074c934cf411e6a171493453cd83a6495679c8f35044e3cda314c3630f6e05f404f80050c523a547538ea51d42189c2948061088e20bc31285c50acd48567a085271e953a7e0e98f3c8c5318a404f87b706c601a400284f5111e190c10c86af03a63d047a18f370b8a1b44617462986c61edc019803b013e48540d993cd1d2a3a4c7538e991d4a3a8431480630a52111c4159217085a495474f53cd86c61edc04f93cca76f4edc79a53cd800a223c9e693cb83a64eda9d5d3ab20314ede7a1822b1e6d48561b187b7013e001444792149cb30014447810127950d8e04f806b06c6224444e8e5903724cac9db53c985d204ea9a3cb3302be2d2a72cc09f1cb201ac448836303a64d1a9d5c22b1fa14d1e7a08f430e6e3d2a72cce591d49394635786608f6f00143db809f244e06e4728934709ea4d642b886610b6e1b842e953a18dc21962728c06b1122227472893a0a73f01a404b53638c724ca23dbc7b726c600cc01d84370e1216dc2b8538185da04ea3dbd363006600ec00293bd0f6d4d8e019803b26c548f691e8fe71f6608ac7e44033813e00cc0da81b9275601ac448889d26563a74753822f1d314cae9d893b9045e4eca728d39f1ca211d49dc4e519ff208bc7ef4033a792027c00292270066394474f8e951d4a396475080610a52488c7538005244e4f5a911c0350c4e4d5499884469cb301ac44893d51d4d227e2c685ce8067001401993c9244e4f4a019c005113e00cc9e4922727a102ce4248820806700149e49227013e01ac1b1889d272a001444f924f006606cc1b0938103a63d047a58f350b8a0cc45e8403383a639647a08f431dca3cec050842d006612fc91180b2a44f489c035889126563fdc23a9018a7af3a9404f8e9527863a842948c2b800a17144478c2aa4ab1cf492a53d586c61cdc75753d3800a227c9e193d1813e223c09093caa79f074c7a053cb941a074c2e28f40a7934e749e45215a79a485479c8fe127963f929e6cf351f6e4f2c7dd5215a42a08bc7a19003279717142948c2aa79301049ac938d086e4f1e30b9356a78b1714800539d80824d8e035939ca66f4cdc9b153c380d622429e0c63709e94efe02093bd8c224e329ddcf4108ce3cf29dcc1d31e854ede7578ea7276b1ce474e53b383a63cd29d8c1d31e711ffe3ff9276a72f019c0b9409f80ce)))) (q (q (ReplayFast.packedGroup 6 0x3b2750c47323213a760a783d91d2b16940e64e9382324b42655d1a5044a08bc514d02f223a104c40dc73d236d138e3c88789080e1dfa26fc4df0b0e138a3cbc68b0dcd10ae154864304390b7e1549232854f148437b813a806700cc44b80048527018440d403388560a4c019845d14523a843cb8eab1d2a01847608ea50a520a9c8088eaf10ce20bc97f84f5195601a43219319268a0cb40048e93007a024c0e28120854f10ac5148ea11d563a547608ea50a520a4c3cb8e9d031e13d474e80690c86086474d82a704823a9c75882df15613ac63708eb09d8300cc149842b14521e5c655849f1d4e3b0474e90111d5e1cc47568f471d613bb698c84f49d8310ac0198a2909ea127c79d8ea69d5710ac5148ea1052601a401980050fce3abc7558ea5093e3a9c7608643268a0d349da4ec1945213d2755c7e71d5e11747558ea70f8a1cec74e4eab8fce3abc29385c50c6201a47558643268a3a6c1a682411d393aae75586c5273211023cbc033085628a43cb8ea5093e06e47538e9d1e7613d23cbc42b0f2e3a54019809114523a8400285550b8a14a49f74a2b871e102a3cbc42b006602445148ea1052600140d787e71d4a1e5c7574a2994520a4c0348649085600cc24b8ea7092a3a940028a2b1d2a062410c8ec10d5e3a6c3688f3515613b067528189000a17149278f39155d28ae34f8ec094530a4c034864900660864048842b092e3a9c24a8ea5000a3bb474a8a290d5e3a6c3688a2b1e6b14ac1208f351d5d28a60028ea50b8a493c5148f398a563abc3a18f3584963a72776c1ad1d813b962948f38881b0fc42064cd9806a12fc3ffc513108e211490b92750ffd22c60979242911f1b443628fd690e3191c10c425984b217ea389c58b0b2213da215c29310e24044215805d000a00cc22e888f093e1f1479a88b1105a11142218713242a14a480f48b18f8a04044248eed19b1223e002829310e210ac034803308ba223c0dc88b10c864d141a68f35020201740e98f4327da4e6a447c8710526223c66cc1d31e822a460d692e2911f0014080829310e24044215805d087e00cc22e85c5111e337c8148a910e66149c98c902727de40ac18b840901220e72548ccd91fa521c62158293006621c424f8a910e161f9c4588697279e4ec43a081d327a52a46019845d052610ac438849f093a18f4002810100ba3f049d98ee51fee407c7e8901b0c6212f43678a9108893b969d985c51dca3fbc7e48fdf1fd24ce425e86cf27aa20b2772c7410e7640cc81b860f0dc2196a438c2931dca3ed47f38fd310e240a43f393b890e300cc24d8ff9000a0404215805d08ba18c439a8445204e40ac41688491f8221c49999023097a144a7e0c8b108553ed6019829308563b9424d80050202017421f845d0c4e111441688491f823ed436882410a263fbc7ef8ff1097a1cc47f48fed10e213d27e0c7e703a64cac9d84fb5a3ee3f22772cee51fca406439c901f0fce4f3a772d3370fce4ee43a193b0911f4e6c4474e99a526111266cd02527124e6480948b1887e13d23cbc5270b8a4fba215c293006622c421593cd1d32109c326879719b2128477281b92022401c398900520123d1e27a9319062e10241ce4ee58c9a4bba754c66d1d3f029412e4797852600cc24a82411fca1a7c9e7442b85263aa445880050b8a1e5c801863d00d24d1410c83f703da3b9474f87410e76401480490070c1e4d8c378865b0f0610ac3c089749dcb100c74fcfe10f8a3a7a3cbc2930066125c3cb869f27711e5e99b879727713aa6149864d1d524fac39b9011200d3aa6149864d0e861cdc0e98ea90d3e40447a54ea9a66e1e5c79c4e999d32400c24f90009d33125424b9018916300cc4588fcd092a3f42458c03305263f3424b8fd3111f1d0c39b8fc920223f6a3edc8a5097e4f9a2ecc7431f910a4e002889705263a6401987db1d4a3a6c24f85d88fb70014019845d05263a6474d87db1d42223c2e293a2911f1b4436786c91d4e3aa49d98eaa8fb73a6c24b85d984563a9a149c7db00ba0014772803308ba04041498fb1111e3ef424f849d1f763ed42e288b10a2e211c422921724ea111480985d91f824ecc21484bd1f7d22c600286cf0d923efc9d98fc0911f017422e86270da2111441688490a2e17042e285731f750a4e00281010fb60174772803308ba18d479f88330fc2223c24f849d05260a2c45893cf00ba3cfc41987e10c6a0a2c41688b110923bb677685c50a2d3bb636786c91dda074c9d98f449ddb074c7a342939e7e20cc3f081011fa23f2c2e293db097a3f5479a863500ba22c414993b31fad223e019845d0fb63cfc41987e10c6a0174772888f051622c411593b8911f00cc22e87db000a04047728fd3111e4eec7e8488f9fa600cc22e87db000a3cfc4168849020210fc2aa85c509424f6c28b84b90d7a1b2c3628fd51fae185c43b47b58516040c02d80a1006a12fc06e87b50f661ebc42280b5059e144a3edc0330fb63edc24a84971f7a4f740e993908fb700cc3ed84971d3e00cc77287db093e125c03392dd200200149e28eed111e49923edc0330fb64eb424a93aa8fb71f6c9e54f3583a63cda3edd23d275a016c00281011dca00cc22e85c51e6a3f4c1458175000a0cb41a890290c661ccc107902720561f6c4248517266621c49c44f3584561cdc39e8fdb2496) (ReplayFast.packedGroup 6 0x4cae8fe875ca63b1d2498cc79d11694bbe1f98410a5c70fcc15852978b4630aa948c7170ed105760ae833ca4cb0fa492dc7110ed1492e81192f31d11490e31e821690a3214445c480f901e22aa90ac8a70f3a1d328fbc0cb039d475613f91cb84aa1a328ddc04b268146de30a87030be21a328dac3f10716472a8d7c049040146963098202a323168c9085173840608042ef800d0431454e2d181cea23b0fc41c7840e9b3744748a9806300c2366a8a9d11d1ba2017c6d1511d80a6015402b8f50a1b3069c96e50858c2640de01f8204a05f125c9e15025838e165a79cc06d23a910ae037842a85bf01bc16f4ee38c3e01341024e4b808a0812520c61d040900ae0248ee2801729048d78f390016392c86c802b204a08d481750258c261f5280fc61f009a3d1a809c205201308648f4934489ab13547f5c047086d3ed624684369f53187c026843c9e7343640158f39235e1b848dd4f398016090c725466d8cda0972798c31b040d3bb630f804d271914ee29d85370b2d09ce13983c08f37139c3cd4ee38c263a3618c82068f6b182c93b427985ce0d7a05ac6110932197a015d1b50016392c05a8a41235e1ed40158e8d008a09e2755c6130cbd00ae52091af0056002c72590d9045208fc11a8107210a447481787c5009a01247d491531e62014c0c080830f4e21248c8800b1c96041c36484bf0a253a9e31d8d6d8926197a3dac7b522e6002c72588c722a611dc8c84a418016392c12190d89037192410c402d8c5a015c0168109014211123dac00b1c9611ac8c840b58016392c05a8279a05e08d486c40b58016392c13c911d016a421411490d884f3002c725823f21b102d68da90d92322002c7258d6d022a090c8d786131f6a1f14103804f00ee01bc7d4831922e63b8c798846b005e060480980a1a522020a005cd6d21b2206c753911d0372002c01d80a1092a127c8d78237045640bc842806901260464776831304f10286005803b10363a9c88e81b921b20264035806900ca421410f822b205e46bc30993c10cbd01660dc8eb08017464440d8ea7223a06e4005804109364a5a005d0d91d1a043c7558fa922a6105c01a84bf1e72290477180a100b2002c035806922e6421422f87b480173aac7d48e8d10363a9c88e81b921b220a404c8f31007e04a481781e504c2002c3d680b49483206c753911d03723aac7d4806510520264798803f02fe29048174f399036436422e8495093e45cc8d780610da21ffa755ce8d1036436499a91531d56117424f9191235e043c25f88a50da24f9a755c81b21b24c3401f8feb205d3a9e86c8ea7046640ba753cea721b235b4800822721093a9e8d7824121b132ae30e820695f70b9c1fb835e903735b48d28afb205e00fc40d806b1d5646bc6559085265a3a9c324821923d23ce2753ceab235e2bec817803f234a3a9c1034cab9d5632ac8d750078b061532755c81b15f640bc750c613092e18ec32f4aff819e137a514c1650275206e5148d6d15f640bc8009085007e184c1038ea121b22bfc77181191d56206c1eb8afb205e0c640e44aff9ada2bec8179001210a00fc57f90d903a6089c7d4911d200b019c9c95001807e01a47da4ff78c26081240dcafb205e00fc8d282050c26187440d91ae9e730814753c61d10352bfe8b98aff1d42021c57d902f007e43646b684a11f6a184c84282071d4e3aae113911c9d4f2bfc8a9845d15f640bc2098319236e3cc430480371d4d2bfe24e8a29945246ba57dd0d91e722bec24e8eaa95f746947508ff723223ce408c81f305064364746826115fe2bec8004aff8082124427693bd21b246448da86c9235e1b9c23f8afe9fef43647fb90019fd63ea27fbcee31e72010475080ef234a01648c885c51fee40049de91aea00308dc86c4ff7a1b21174248849d22e64e6c8d74afb82ae46948b9854f0a52119c57d4fc18c22154279ccf391f5246948a9818921b207cc750919108e6074c77181191d1a0a0c26f8a4104c212fc0488af69483454c0f990d91d1a0a0c26f8261097e290279ccfeb21b13a86750806721b235b47f5902f007e3ce488e8241044e3f027f5c237043e08cc8d790850f8a4472755c237235d09e613c8200945328a48d24ea19d423aac7d44ea19d423a3401d8fa9234a43640328097012611747f5908500be3fdc8b985290c6a111c4159217044e44740d98f31043e28a481791af082612748db8e5922a53fde86c8497045646ba7f5c0651d423a3401d809721b20b7c8da8feb22e6125c8d791910dce1b1c08b8a229fd7019416f91b51d423a3401d809708ba028c7d491a51ada0184294862d088e20ac90b8a29235e12747da863d22a640bc10c860b007249dc15084b901ae3f7e1ed82809d8318dc9d04ea1a34a3b047718fdf00ca02bc86c8097008200fc8a9902f05060984750810b13a53f7e7608ee300ca02bc86c8fdf1fd645cc248849722a646bc8c884df0da212fc50c86e704560b7c8424feba34a3ea47ef843f0a52153c7f58a29235d3fae057849d22a6464426f84bf142d28a686c8241046e28a27efc10b21b13f068d790851f6b18f43098f47a68a086410391e904093d0e30f82069e830f4c20583b705093cee02084369e73019c0d680929e6b00fc1004ec183a63ea2758c49501313abe03480929d57074c7714ea7a6d621fa752c093001e)) (q (ReplayFast.packedGroup 6 0x270614d89c114e34eac6124a5f8f0a4df251fc1f5061127064e08c2f15262bf41ea81d7141a50e49b28c19186616cc61883cf0cfe167c3af88a1114e22a48e687fd0fde49945e883f1236a102ca258b929383077c2d681db138228fc54a83d526ca2a64a1c8a8d0b362a5c33f83cf07aa1d7c45088a7115247343fe87ef24ca29c41f891b50816297ca25c3670dfe07d4a24c309060604f41d481c9015e09baa23c8070fd609a2508c6790cf628440668c1c8ff301cc10a42038c32080a1d5c7510e9e30da19cc3e707561fe440287f5067151161068294a887168497c520385c607d437f885b24060c0aa20c5a325f150fe2d0937ea87b19e41e786ff0eb6229c45487fd0fde0b3c0fa826907520c0aa1dc2e306da0c0aa1cc0cd242550de28185c6a4b716ac92d5435849e0af4136543383ea0c0aa18c67f0b3e1d82a17c59f0af950b625784daa8571abc07384f6a853101440891cd13fd503625b940ca84f1c6c39086858d121a142fd5425811604929d0c5af13fd48161f1876894570fc4515457fa40a1b5c2bf93a11115508e32886da979f0b8c1b68bcea8431a6444153e38b56499214dc29b27c62fd2a0fc3db019607240a3814d010a4abc9ef541d9ef2074c762541b8d561ba2a0cc5a10b9d505e32886d4a81f031ca07541584a2039c35c83fb0561504e16f8360a8231a643b5540f817a00a2a06c0e10159502e2ea85cf0b721e2aa04c4dd280f185c9c6480b901622aaa02d1f10eb9500e2d99264a80319dc9ffc40523ca1d7a9fec80f09894fe62d193f8a7f71e042ea53f9a45a073402180c1028e00a29fbc1b70ba14fd61718bcf879a2f3a9f7c3e70b624fba955c08525554fbe0af871503aa0cf440287cca7db085c18386b509e94fae3218216a7cb168c0e647478e221da498c8746a7c74f8c0ee8a0a97ef0f6c5fb53e387b60a6c5fb87f2a7a71abc1564b29844641024ffc70f0ed11fce61181e117e90a6e1e989ff05364f4c1fa933326ca102c8fc8367071e19843f98bd316ee2f5437f93df0ca21c1412890d105862cca3f9c7f316524f7e06593de96531984126825127c62e545cb8b29058619449e0870521a14f8e1f382e3184e1d3c2ce83cd100e4f2e450885a8fe70f9c6178b9318620f34171874f279609341288793169a1fcc401820d05860ce619c93e183a60a529e5c0ef27964f7e0e4828504fe053450453dd84fe282630c8206853727fc14d8a0907a64ccc9e9c29b18512f3e18287fd114e1d72507c79f0ca20b6c36d4a09a38a2f3c1fa908b0f0647e461186610e0a077c5078a11141219449e08503230d4ea68e88758a1170f4c2084bcf9866077c5094b51829e0c924f7c5072751255e3c4809c92ab0f4c977429b853627fc1e993c512aa4474208809d076e0fcc1c883670b660fbc4ab8bd5172e4eec5a8495786ce255c5e889f516ee167406583cd0dfe216c0e4827f114e04f40f987fd0611255e388870527822d248de9283041a422a4aac29b278a0a6c4ff83d312aa282c06581c9036604924aac7630f12309c9e985b307de0f4c20583f1076a1c144f788a1239a1dac3b492650d2e1c2c387895712aa27d45e791f7019616ec2c285871e821bec27886890d0a11542fd49efa782308c2ce927910b619cc4f780cb1e814f4e1e993d2a7ab083419d53d3829e282c06581c8a797032c50653c583be308a9ddc2e30e22083419d8805116a49929dcc5b50ad617429a3c58524c5227e44f84e0a41b083414f50258ad6498a14dc5b307de27fc1e991c52322168c0e6814d028e03040a793cb0f0e0a6c7778367071e309461393c1204a22cc45a88a30f3a4eec1e68b770e2242f63288746a04b0fcc128876b24ca1a5c4ab8955258a0ab45a3c06f00510a6e9e5878713fe168c1e981cd029e464406591c5168e0e3c6128b4914161a642d983ef0ed622cc45b88a30fea0a6c5a88bd50592036c906429ba7824eec1d083cd16520b2406d829a969f1a649024b4787a627fc9e585a3039a053c3c391c50b660fbc5a386970ed622cc4518c25171e309c9e083cd27752d1e1e989ff08160fc49e587872322030406591c5169e03b4032806d038215ac8128c25141642f434c8b47268e141c7ae50bda17a044c6f650258f0e309450581110592045c9a38da4969f16dc2d183d308160ee48f683b7039a053c8c880c1028e053481293b90502081c3c39191019647143098b4ea7730f4c2d181cd029e1e1c8c880cb238a1a343068b4f969e4f146124b4fa772283c1608b4ea7731c1461382c327714f3e22b81690a9d40962f885f5096a00a481284fb08ae148a9e6c52320494f2e4ff85a307a6073404e81b70b6e17429e2c705184e282c2d983ef2772036c34c876b116622dc45187f505360e849e093baa787141c44153c18dfe2e3a9ddc75b0cee30529dccb290ca21bfc1bf9118a757168c53f49ff93fe2a3a9d1c8ab1086171a4ffc17d03b2076c9d193ab13fd4ed611b874ca7631a2c067828497ef168c8fb49ff93fe168c5fb53aba756308a9d6c8a70f3a19443a653ab819646429d4c677240b48143b553a383ae282a665cc8d030a332a9d0c83d099529fe3c392f893ff0f6c8fb93a114fe075c4ff53a183ba07644e0539fa5d609a29c9d20306094e4645988a310b54e26194936387760a0299bc3b705014cce1fa87850821) (q (ReplayFast.packedGroup 6 0x517630c827d0409516e23081789e631874798545988fa05e2a2bc465088951562328178a8a7036427954518dfe050aa27c46b02f151362418178a8930894002481b80ee206a9cdc469273550ce9f388a4a8531084278540b81ce047a936c60d0dba49b29f7c6c90a2527ae4f589db13a20af450249db85720b1c4ed49eb939e27ac16989e0a78318f432d53438e06219e2f886928143028443353118dc61a3297dc45f02f1496e2f486928fbf1f7c4188448a40712040bc51ef83724d0a80fd3e724ed30de43d923b24ed30d61a69302986714fc1af412b83da04aa27dc42109f51e5622e8794984f192403b901e8d071a0c34385fa984b15e42a74c1d84ae0ac25e8c41f0846136a383c5eb0bbe1c1a228c65508a21282138c0d303a109ae13883a104d52f362dd931109f52e5689a8e2908ca456a19ac45f08ee37d20bcc33502f207645474b93807a04925bbc0e508ae13d25a9c5df0bd21a4c3734b51873a0d7a3f9c53b09e50cd619a8bf482f30cd40bc87f2969b160c2c3942a93ff0ec44ff48af878e0ae44574b03a80e48d2159c5bb08ae13ea157c2b3076e0aba508c3d9142127fe07386af056115f62cd93a30af9270615b88af849e09b20bcc33502f22fd22bdc78105371ab44ff4179853627040bc89f5186e2c0c1e3857b07c222ba0bcc57b0b464dfc0bc457b93ea0dec5c74179853647bc1f089f5066a05e42bd8c3496671c8c60e4acd8ad64b02538c169038129062d192fa9427184c10448af915e15ea4e0c3e10b66284c1bd8763258215542b589c1184222d4387879d17321d22509c9f5171d27fe1fd877c93eb168c8f148118b6650a22bdc29b15f20f842bd82cb080915ee5c78813114620448e683e110b615ec61285a326fe40944e0cc2913fe30820bcc2d90d7a05e42d189c10ca22e5c20288150f3a502c2aa8b990e9927062d182d90d7a05e420288150f3a270456686510dfe1d342aa940a938305e4457c2d30cf2101440988a327821d6a3fdc0cd03950eae40087fa866b270414d8a1314e20cd219cc2e306da036c9f7433587aa2be45158b95066a0274208836707220f741f9833918662f445a68b930b664eea19ccc2716ed0cd651588af07e6101c92d83b5066a0dd40ef89f517aa2ccca1c83cf0b3a0dfc12782b7179a2ddc2be867f029e22a419087ef03e609a219aca2b115e0fcc203925b03be0ed46138b77066a27d40a78b5103920c840628a40866b28ac1d59433186e2d4c1e7824f056e0834901833920720cd410a80731eb150ce38892031691496e6198bd1169a1c441ba9203856e083484d90391863191c10b48af9456102c8fc836716ee0f2c6138c3118662f4437f85b305c607d418188af24c9309e0ef83cb1732309c4fa8bd5287216740fa8bcd0eba19fc45388a90ffa1fbca244c2797320f2c1f382e328661fec3fe91cd114e496c61b8bd38b3a216a5ccc6ff184d2e5651583f526ca102c8fc8c2f17a630d41b38b95079e16749014b7797262e645cb8b770b5a0f3c2ce926527824caa439c24f057621ca9e2c1471723147c09d4a1394262e449e2541787960b3ca0b53c5a78a282aa25c5bb08ae1c225c8c9c127ee30a414d89c115f20fbc2d98c2707aa168c0e6814f027a0f3c33c93c10eb6228445391cd0ffa1da438792630ad62b7c5c8541783ea09c23b6c5b307de1c5c3b653f78b460f540e683f50f0a16e49fb840e9427270414d8a12a6fb0f441c8840ea66701bc10a524ba65a13d2904cfa103a63b7260fc699160130760b5835e96030fbc2d9876a8ba316e42e84afd8b6e4da2509c3d515f2284c33d867928723072509ca132872305257bc8a90ca21e7c36d4a1394262bdc0578c27079e167c2be88a90fde50d45c78a0d16912bde0e4814f171d284e1e58a13039204f461386ff2862229c3fe8ade942703145094adf879607d41bf830894270bd435e866104022a5a056c4b7015928460a781c8941b0fcc8fc49c18536270454781db03ae28348c88a13266650e45088af70cee2c02509ca8f03ae282c1ea829b13822a3c0eb81db142616cc1f786bd28721a4457e8555183e0fcc205924b24121dac45a88b70f3a1e7c32883670daa1d2c3a6871115be46d41678b010dfe2b32904c6bd0d22482435e869126f9492e35e88a1239a1dac925937da1761b1c3309182a4971af4904c6c90d8a19848664c1f8536270454781d703b6284c60f86991691307e14d89c1151e075c0ed8a0d07aa284c2d19191039a50e497c86bd0d22010c05785b307de1dac45988a3183e3aa4925838924124412925c7630d7a101c92586bb0eae4c961e0830d02620552925c6bd0d22190c31b863f00161c4456f838b0ca2433483f821f24954ac62f59324a4131af420590950da2445c31b8ec10bc24ac260fc9c1053650e435e8691231a1af434890d50da219848d54adf97aa2b7c5e683cf1833167c3af4afd8536270454781d703b64b04506ca1315fa2834a1c8c190cf616cc1f783d5183e4bbc5a682bd0d321dac45b879f282d307e3b186bd0f112a5e167920894272a5c5098a9915fa283433d94391831284e5098b03287219ec60f53339422274a54bcc230b462a5c52f8a12952f0f5435e94390d222a5a54cc5a314bd2a5e9998b030d7a1984167865121992a4e15e8b4e951b1d2498c87688edb057c3b691cf03a9) (ReplayFast.packedGroup 6 0x1cb2ac3c1ef03da0ab2abbc81f2aed56161e782d50cf221bc975875aab0716f43bf4e65a12a3f241338e64ab030c84abc8204a69f1d5c9a746b38d661adc2fd557f8c1a196c2f4868eaafb1a5c580557b87760ac2abbc2af183a084401454a58eaa5292aadc043008a0c9aa98d55b0561399e32193449aff16fcabb858110a3161c25b94b28cdb02a433640f1aa6235fc07880fd1ccd09c62d283d904e1057638a815c8a5f214429746958a3e165a299c3d90b4a3a7442e86950a665202725d5791c960c82abcc3210c3a0c92abbc5bf0d5655d625785808ec30f3c13692eb0ec155ce1918619298955c6036817085230f948e688010522201aab0c3f52ac155be1fa878326f955b63a8874f18e555ae25e87b48db7193c36d5485879e50c49759484aad31914394556787ca0fb45f84eb7841a3adaab2c23b2081558e6e68db30476375aab0c783067554a631b9528aabf1c4419f457f8a0e0b241f686990afd554616b82db18192ca6aa88fd3165237a2aa8d551046208f47d8555da7d64122155c06500d20aaaaadc6b7268a0aaaaacc38507122a1aaabc2d705822d02aaac27d03a1554e6f8904904463f72a9cc3d7061654e2aa8cdb5044a372aaa7c43d1f52011c13f4a7786ea0e2453b46b18b7e1df43bd86b1291d553616082db16dd552e11f824304524142aa4c2271b9d551e22684f4a98353042fd55458b125202aa1c70f17d1550635c81410c8e52daa9fc4631c2d54f66ee8df104563912a9dc2e706b5132e28384caaa7309d41e0553787ae054c06881c89d73024c729803d0391394e01d80929aff35fc72981091d7154d6a998c7d0482321aa99cc7b1a06091468655319afe35dc07b8de4aa5f019c0b8552d9a0633ac1168c7aaa571f5432d95298c721dfaa93d25f25a20a12a92c44b2a4716ec2785521877609faa8fc03b012954763808328a9ff53fc6ee54f58b7653d2752c0651d49546e31c8728aa33193c36c4f9f87da4e82188c3110781062e88a8f9f031638eaa8bc805067d3aee0fe8eba9d6f0dd475b5515a7d630c43bc551385620aac321951180d24d12a87c07f192154365ac820d17b50cf60ac833caa171aac37554fb8b760fe439194faaa034faca8055098b3e13043af4bcd80e62f32a83c0d52a0b16949ab550398620c1c10a80730a9d5406183933309e953fe6e482251c8953bea778beea9fb1c8c3bf54fb8d561dfaa7cc70b28f50a461488766a9ef1a2c14154f5a972152aa79c4b50d6219c2a78c44b09450cee355833aa9df08345b854ed8b7e1aac2c054eb889613d2a74c16908a6153aa73c6ad299953960f894bea9c7130c87454e18eae09541e054df80ca025aa5ec0d52979537602280d6867716fc3be429187520a4419d481f81d6207a138c15304e13ade75b93332071536e0f98320a7db4ccc9f654d9a3ea17ea14ac3a90529535e968800d259d53563808322a9a701cc10c54d18e020c92a67c14b02a600a2a66c5bf095e16942a284f0a997187438048af815e22ba557c15f155d13ee21184faa99329dc0ad8be8a98f0bac37d54c586460c940248204a98719e458454c1896a19c2a5fc2e9005152f62d281d0a9775174194548f8e42523a299c14b0051146e28d8532a973164427854b7855a52b415844b1896212cc12e54b58c8a1cb22a2c75324b2165c32286f50a8a1cb2a59c1cd2956073a12cd1f504b20f02a58c0451fed52be037824aa95b01bc9a254ab8086035aa54c3d9294f073c0e68043259d509e35585bf07f2509c3bf54a585d60f02a51c5e30bbe1cb2a50c3c123ea09542fd5429884650a2a49c3d72925527e0fe8282a893024c2525071a0e251248c3549d808e10f2a4dc6f50bf552660348214a92f02a412e549583f60a0aa49c28129230c2c1e0548f8e3617eaa42c67f290952361ed80d50509474633b850723a23062a45c59109b5306633b8c18a91309448e45487889e13d2a42c0b104d9520e35086a70bf552061ec81cca8d716ec27b46a38d461aa42fd4a9387da2a4a3a3c3e90e8d507ea3a941e99b3117c66c541188f651aa9cdc1032735488e23492228d2b003c34a53c787da50424edc4af278d0b1616289daa8af015ca2b4b3387f22ccaa1ec37f287900b6235802ca74f00dc43f42e58abe4e9a0f4c1e905c951ee2d9947aa5230fa494845cd8b6e1732a3fc5a126ad1ed601c87b4a69711ec9a5530583524c1286cc06721b150c61e79430a3ef0f6c8fb51e78792479a8f8d1f124dd082630c82089b07186c6c14439893a10e244ec077113951f610d931b04fd51ee1f78768a52316bc94854798b720fe43bd54778c8a151422d53c7a78e13729fcc3db27f151d60658a10a8e71e44914547187ae032c8f4858903a117362d085cca6c70b1c93f4b47855a0ac40518b469d770f5c9b183228b03160427b4eb58096501a759c5a5039d1606968807109e10d061fd86ad0ef10826022827d04110cfe1a083a5067d0e8e1d1858084f7186413d82049b07012c21e4d7d9afa360c12182311d65360e75d82291d6935f66be8d7f0456360a9aec61526b9180690b8600a8df01b4076546d88ea05e22bbc5530ba615da954c01d255151ae0cc8a8ea02f1b8c80b54698c2e011c26b843c8c03180493b545d808a5172a33c60d26bd519603a8548a8c71eec32d54618ca605e2a2fc6170869))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7c1a782af0bc253845f8c685291e07f414180cb165d2dce25b8b728bc309742f08b7e97db0f643a983f905ce0f0405486ab0b7e1dfc75b81ff23ea1e0c5f6814b21be2fc459792b78196049286fc6ab0b7e0194a14802897db0f643a983f905ce0f0405486ab0b7e1dfc75b871b23ea2c7c5f6835121be2cbe2e092b703b62cba86fc6ab0b7e032c072942920630744014858502753ade17383d9029e0e3458f4bf183fe1aac2df83f90efe1c6c1ec875323ea0b9c1e0878317da052c5f880e72aee170495b8c7183b622fa5f8c6ab0b7e0fe43bf871b07b21d4c17383c123ea07fc5f6814b015209742f9802900e246fa5f6c2e707b22c7c1a88b7f0bca1784a4b957702761614a404b7f840a54720ffc15303fe2dcc2c3948096e71aac2df84f683ff005435585bf07f21dfc390871b07b21d4c8fa81ff0d0a07ec068828283ff0f640a9827103fe4c240e44b2f83c226fa0ffc3d90d5616fc1fc877f05ce054c38d80150e421d4c597825903fe0ca4435860f0f712cbe006800f01da03140924b1f864a1bc451649cf857e0b2c4e74a2daaf253424f7c2b71d6d276616082b713a1204651e8a8b285e2a023f5c5b102be075236dc4ff0db50fa61f1881087571faca1a430587560c121b4d5d906d10a5e15b829686d30f541b48bb717764bbc59789ef21be2dfa1b4c3d505320da46388a3125de2dcc1f594bb29de2dcc5f882e305862c8c0fa83cb049e4d721b4c3d5053252ec4ec94ef12aa27ec1f4836913d1276651683d513b250e497795e9206207d45848ac716421ac62d986b093b30a644ec4a2d8ea20f5414c8a2d28724bbc1f78b6f29762fb41718b1f29df032c0e49225076e09fca23c2850092282258fd5dd163e0f2c15b824f188e511aa5dc3d513dd40c6623869120610a5e1278296a7770e6404e50df85861a6486f43698b660da29aed56d18e619e4a23436986d24eea101cee304064bcc26f52d9871e02724f7c3f108211faead887ea93b328bc4f9943d13b125d63ea863725b11ac61e68355a78e47f460c4299abde0f64af192b723c2160c0a78a111d3a25d44f79551053248a435895e106aa0ed4a8a904929de543433b90db26ba52eaa8ad28327d61dda1aac77d2a2a1a5c824835529de543410693c307922d02af0c2992bde0f64af192b712ea053c35892292aa24764af68385209257845e346b18ea60fe4173838d23ea55e435855efabc65544a6455edabc6554484e55e9a5e646bc0e455e3853257661fa9224a9931c14ae190e2955f2abca6455d78c9e05e2ae5c61d0e05570e62d86ff175155c64128352a843572ca1085faaacf5534ab8497583ba25d2557c159155d35e636590c297df03445edc14d03910d565e38bef2bae2f6a09ac3550269042e9398d7b02163792082c105021a044c6bc41059ce204146fb555d807e024aaa6c01f003203b2a4dd1ed2936165aa10d2a9004603b209ac13527971bdc17951e582ae075214cc29918b9476610a949900e606ea86fd0df041a5572148c29127950a660ee829917fd2cde1bf8b8a953b570ca174a558b4a0534aec49ef83ba30323a3d1e524fd0a663a383d312aa02741b3829916e20fb4af485b3223a0e445f793bb17710a6604e874712aa31644f79567238a29541c8954d153a0f3459b8299165d2a76a10829923b1295652a8a9d0d320b24283859f0cee15fc9e186d701e60e848eb49ef871e2954aa6869907da47144f78a9d83ae2a7298cd3190e954766af18b5885331a641068298966f2dfc59b8bdb1422167c33b80af0afd0a6606d8b0123b20a62a10cb3728422f6a4f7c5b313dd1d1e62c95ed013a0d9c1c7839118b657bc56a85b30e8d57bea1e8ba88e8f1bfc3a355ed83ae2a9aaf5c15f257d57a60eb8ab694ab075c52a55e787220272af2c3b51c9552f61ed94bcabc719448e855e1841a2d02aefc231209157760fa8b1ea40f19e490355db8cf2479aaecc0d30395575e1e493c2abab0f243af55d3808e4b3a148c3cd05215746573951ea503191494054c387ce0fbc5f8548d8b3e216a903c6ff0eb50dae345948c867b0b8c1b5833c9893481c33395b6988f311c6248b210cf631ba623cc470cee530a623cc47163d573e09b8596ab9b186434655cb8042006c07655c9914e49baae3c5bf0bf6523c35a877eab8b1be428f82f2ab8747f4a0155c18b0610eaadfc3f724011bee29086faab7b148409d55bb8eaa0bc41e0429185c60a42adcc3cd183156de2ef86baab6b0bb41af42918ea21c4414854fd87f253f2ad9c63b0bf556c68e693c6ab5f1bc43838728aacf559c59b83e916e519b6152866ca57f0fa438b92bf252156b630c829cab570a04ad4c0452b4f184c10343a7847a424a14ec03f040d0a6614e83a705315696307865b0bd61c0aad1c63d2959568612895410d7248027a1cc3127d61dfa026c04d1e85567eacf8b7f06f22f1aacfc36906de2e2aacec0110032024aa10c507284132ae1428281008a32aaacdc58d09b9566602280430641550e633954317e1319e388871518cd2b9e00b800d01ad1d1e58f8ae70ca21d1aacbc3d92b255656ac0803f06411ed622e87b4ab27053c7258a1098472a9c2b28c22901f1324407942ea99b1ae4a6655918d5e4da2ac7c06b012d311e33f8c46ab1b184c3078326a497492c157558b8be217a439655898c8e) (ReplayFast.packedGroup 6 0x2a42e084d3027e0f64a088271095e16945bf81cf0dce51743c691b520f6102aa08c3d90f1a102c1da87bb0dce3754ab9531fa8be1b9a6eac615263e1a4a3ddc9e10cbe1eeca6249e18c1e184c1914561904a15824c0c1df13c1209641288518452090c83a48259baa08ac71a45619bce4314118903e82a70b0416685608153054c2dd93d507a202a427884af10a102a60a985bb28524f541c5840709a601c40548455265a028c41289810b8a413ca6794810b4a13649678045000a5044088821f1ba5504677c8de528224282412d32d0b8215e441286e728ba4062412d32d0cbe184c50e44d99aee10da0a9d3d509a60b9420383d10b8215e426c92c3039e52040518319061a054ca5984af09e2163c1e0882520322dfe37193bd09b5136621084e709d601c4448845b01521b9c2f785df24b6028c26c945d299e09c4a728b7e8ab32a0c2ac8bfcabc30fc41f9830689a7134c96191e32b7b077cad055b18f3a1d2aa5fc1db13994f5609f85c10f1949ce2cd898ea0f70fcc99994b4a03f5344a5f90189aef0f640a980470391042e0859273021a045c6bb4dbfaa9636fc11582411b9936feaa58dd7044e37ea50ec9f727a9219e2f1886689af12f4302901e89a701c409f85c107b2134c0a781c90f1a47e41f992d089a7170498b95bd07b2287437384ab09a6185c21e84d7039d2876ade844b00e204fc2e086e30f1a56c450e8f411dde4b4250ed1b5265a01c420395e124024b4250bc1170222389a4fbc9f71baa087c6df49f7846a08a47dd49e5943a27dc50b89e50e2e083483d55b1a36a4cb4a688ff72b61578620380a8abb3169426d40a987b201c421081c9039e0c342c483c123ea02a4a6755bd8b824c5c0a983d9089604fc2e094d10f1a46d40e4932d008a56c69ea95b1000a08d471355b1822e56860ed89c4aadb562ca518692aac7032401455518bce17d4349553b8c3240da514c2e91451496e2ef925aa7db01bc9f655158b3a166c50d550d801e003407654a187ae5282a83c1632b792dfe194926116fd53be1d6877ea9c7538c88249818abe2602a76c0910245539e8ac917b08e2389a9f6c5bf27da21c41fc877ea9bf360c191538987ae4e229b9d37309e1537601e8328a93b0494a4e84a2a9a3158ca6854d580d600fc04b54d18aae2a92a48c03f29bd0c4e1899490a7af1d4c17393d6a97f3b8caae84aaa96b52d4a6894bf044a08f4ab154d1a96a09141179562a97f36dc1188fb2a96b52d4a5f82210472558aa5fd051044637eaa5acfe71f7a08b46e05019a03252d4112823d1ba952d66df82311f75406680c8e35044641d2a47c61b0e014106a479039208209146e5548fa91e37a41178ddea91f08c41169092a86b155c5fe53d5a07e379c1118fd0a793116c2f58522a6bb0ba40a4813a93b3184c31449d380da01bca9d49cf878e0f2449444fb89fa15f221dc55f13a507fe4e789d8827f04fc355843b0f0607fc27d51e187b2443e8fa94bf078113ee2df84f70b0e478c1cd85bf09ee12dc2c384f509f60f6456091e103a2032c88751e1a99e01ac091510f87b216fc0e88e4b018a0ed417482eb0efe00a43228b770e5910ee2df86ab027e0f643c18b2f0876478286fc1c3037615042b8504fa7e2112c4f0c55f141527664ec8abf059a27824e7c2d7139d3ace2f585df0e012d16227845705c92b060f587cd83e21f32378c68b2a0d04fe09f81ff0de20f643c1813f15822cbc8f0858729da284259dc65708792b06a9b83d90d5616fc06580e501c250a40e4814b299e4abc0f5827e8de30fecad0413f83fe0f643c186ab0b7e1bc41da83dd07f62b0409f8811819a3aca3e6c5f90bce535209fd42901c2039407783d905ea20440be814f1422478498480c50b0a161c278843f060e564c88780290276055c0d881650f9a171409f81e10aae437a09fcef91bca40f402a813f086e05e423d90a08f9b036482781e10b5a07543e587cd1146213c59d8aed15ba1c5429a4b3b856e2d14a178b3aa21f07ac2fc85e72a39413e1ec91e10b0e2844984814f02fa0bd48278efb207e379c02a813f086e428c0bc413f805e1174a92808302f61e94093813e902350a407080e507b22044a6781eb0bf2179c380839b064542de0ed88f0a14742dc6f3847721452046a1480e101ca03641ec94810392161406281e10b5a076c47888110052228409d87c923c9437e59f82b715d92b0637883fb15812fb6451942e8de307fc1ec86ab0b7e1d4c8fa877f17da1bc2827c14f14224c240de4bed87b2039c07280e1285228dca679481039216142c380c517da13c40148247279135fe2af81788de31aac2df877f07b21d4c8fa81ff1582539c07580e91afe17dc3784d7f8b7e1aac0ff83d90ea647d43bf8ac129ce03ac0748d7f0f060f64a598587285213c4a678645048e072439680d7007614fc0de8b2e9aff0f64a59858717da50a4378c2eb0de2533c19494dd03912b063c183d90d5635fc5088b2e946f0f642f89497294915865608561146d3ade848904f051a443a5f8c55f17e92fb6a9294b509e12dce1f293d48bc316742cd8c3e83ff2fb45b985bf0d5613ec1fc877f1d6e07fc390871b07b21d4c8fa82e707821e0c2f0814b2aee437c5f8825ca1bf2fb42df86ab096a13da2f0cb730b7e1aac27d83f90efe3adc390871b07b21d4c8fa82e70782)) (q (ReplayFast.packedGroup 6 0x85c09f85c10952049498d9411095e13c42dd82e51ae91eee70484751c690c5e0548317084228a407080e507a2410456094ce862f02a43738a2901ca039c80c821725860c5c257942d09e216ec9298ee329a2287218bc6e707a240643dd86550cae128c20f8ee3062e360a3ddc6e707a2102c1da87baa0830f4409295e50815406609f85c120321e3281dc1e1216d406610b85c1262e0f440548a2901c2039410b813f0b824b0c80c840b236a0ed47258573245e16ec56095f510a1406609280a89dab090411f82331b8136261d6835e9af71b846df4a29824602a210bc13f0b82085c3c64149829228a26bbcde5044640f2350c5bb0c7618e4a5c428ba1462ca210bc3d1015204941c8840b076a56640a794752b01054e0a9904b045237ca0a9c23f2a9103ee6f0903b045a4232054c13f0b821e3435080fb0d4e1abc3708153015204fc2e08217262e4cf42b942178d2e17046bd83670716085c98b85790ae64d6425285bb2902107c7d48d7709e610f425b85e7299e01e40ab8d7d165203fca5f8b01116a20140ed89b9137a0a2caaf4d7b8b8235ea6c1d4df064135ee1ec840b262e15e49ac84a529023ea46c18a168d4304fc2e086a10f19260608981011b111a861c880fb0d5e1b848da93eb1b7d09ce71880f91da903ee07d81530152170498b84f481f704fc2e08981027e17043c680fb0152209427a881b1b7d03ee0a980a90b820c3c31d87c309261a8407d81bb02a205242b895f704e51a8609f85c1130203ee0a980a9061e124c2e0857881eb03c407d80f5020635ea139c42128d6115c97b415384e61a848da882502a61b8435382171b7d054e13986a1104a46d40a9901903821fe46df501984e61a840a98825236a36fc886950329a1054e0a983d704e61a8420583b501520c3c4f0863b209e197a350c2730d422cba5a2c58f0b2a13da4c0c3910f1909ce054827302a654dc8e28b45086e0c3c5a289811aeb437c0bc4b4589520c3e37084f484e7054c09f85c10f1a0e4413986e1168909ce1c58407265a09cc1879018968b054ca9b91c50152413c21b842107ae04fc2e086e30c7635d4ae0888d01821e344288077168a4102827c421238a54dc1eb844f2b82073ca4080c1299e179c446843d0dc612aa80fc5bb0a9535d614181fd0cbd0c3608a810f1ae9054e18681530d4101d603a845a8ac319242fd431783e20c5a186c30d13021584370901e861b158435786e109524f548da8307061915862b080a9061e13d280fc153221915860a98561221919c6a35845a8ac302a4ae084f502a62cbc1e8840b2bc252040e780431fee1e5a18bc3bb05d6530212dc7e70a91054e054825b0dc21abc18b935909524f541c8838b27d6054a18bc25b0d5e1b849ea838b27d61584187c1df209d096e05484f50152096c37195c127aa0e441c5924b265a0c340a9d481063240640a98b28861b112c227901e84b7096c05486e72b824f541c8838b265a231c18685bb05ca4102186c3d12b8213dca40830d0ce1096e12d831d061e160ca40430f84b60c3c18b80a9027e170427b878d0ce312dc25a8595080e0e2c1e0924b04b9096e373848f0cae02a4aa3844b084204fc2e0925f0b16160c2c6858f09b61e341e88407071647d439594c70bf652cc12d8670a4bf113c210813f0b8213dc2c38595096e1e341e8840723ea2142886d10d218a379c1229090a41b0f5c18c9554a1bf57b470495ef1c6930962ef845a942f0ed41d683228d43053c0e1442b803e004406b40a98d4202a435786e10dbe04fc9ea8a1707ae1a5c06c8391080e0e2c139842b050209345948c2521470014834c21f046a374a612c117297e2c0445b87f513ce27e41f6920c942f0b7c6df488d83d657ca350c6a101521b849ea91b5085636fa350c0a90cda1a8435384ed09d21abc36f813f27aa0f441c884070716559c50b94a5284222342e085a52bb20734218830d0af230941e082e51a923214a278d3a942f535c50b4b7f9f52129250bd4a9039216249b749e596520c4c6868c7b046233aa076c0ed2a65278e2c7859509e120961e892ac8f2f27dcaf144d3846a001221dc47d2265054e0a9855f08760adc4f140edaa6a08fc1218d20815302a41eb84d3104a03b407587970d1612bca86952716fe01c4961427387ae0c2c18c9481039216241394825a7aa134c076806d00e220942aa94f505ca0e440e0482581da01c496184d3001a10dc037806d01d602a49ea813f0b8241044f286e321be17042bc882493cb0f5c820840b076a46d42e086e713c2478c2bc865f0c7205e42a790a3142e279427e9068a08317041c8857902f2428c4fb8319290103b605493d5236a0f5c07680e907e64804ac3932d295a4b0c2f68851a99e0732076c0a924be4f548da83d709a61704a9392d101da1b8c999810b04fe02ac8208dbf0722101ca9c8579190a214468555f78bce197a834d0a320d208a471355f5884a17dc2f687290aa557b6af6914108ca459aaf9c1ef050157c6af68e092bdf118c70c55ed88e211f489355e3a122379c11c8fd0aab7186434953f1aab64b3a818c3d9299e53948184a298a3e28a2054c0a909a604fc2e090df0f194106827952327e136fe6df9040a1bf0e448f1814f21be4b0aa5cd4b90aa520964129040a21b443411f82411c6944366fc8243221941ee8f694ce8153) (q (ReplayFast.packedGroup 6 0x340468b822b190e116411582271a42104c0248d6526e632fc9d88d6681ef017407b8cd8995b32c46568caeab9b10fcad9c5950b1e56caabcc7572b993466944843f0eae346469686132bc655e469755e3abc657be21f89e2abc74b5c3398d191a5a184c3ab83bf0eaa0ecc0f586370bf6005410282851a3234b430981eb0eaa1d5c31b85fb002a081c16f8cef25521624682822918fe04648f1955ca5af10fc69ac59525ad34666828241048608ac68c8c7f19de01a41258d34abc3025caeec1b90941572e02e8838ab670b7c2794d359a6634d2accc63713c54a8695089e2a82300d4a0855798d1a1b744f155738a4e33faab4d5312931559e0ef89caa7634ec46965535848633aaa10c7550ea6191c1a78728a763396440e92752762191c79f8cf6a7631d543a987270e5214941a7925f19ed3a36ace815480930124746539b8e6250846ad53739ad21cc46b8533d91b219dc4644d299a0208a468b4b3982f2116622e8b39267a086c22c937308d6119469453739906117c63f44599672117499e821b08b2320469384771a714cf622e8eed251316542c484dd28ba136a59acb351902118c63f4d3b8ea61e22695d289190611c469c4b39967201942c784590b2a13ca663cd3d1a5a117c6a54b3988ba00fc04c83b3077a2ce4663953500992ce622e845916724e3c1d985890399331e22e803f012e11641df83b316723b8c10d93b10cc2331c6958d3908da352a695c47f08ce34f2663cd3b1aae11a46a44b399672331c69d845f1a91331e23984611a712ce66938d2908ce34aa22cc45d08b22ce4663955f007e01ac04c9373273606e466d933ca6e72ce49b98cc6aa6b4c4ca9a555faa724dcc6965555aa7207ac30f85612a9333dca6bc2291a192ce6a6b953908b22ce469654d788b211742428eed0eaa1d4c6958d3329ae34d2699c7390e623464a5c8d328d7f199435f8680998f116459c8c7e96631cc4646445988421d5c3aa81eb198e17ec22c8cc7166211d423c847d08ba5524641555198f208ac63d554983d610841df83bd0b2600fca6a82051a924c349c7813b0052503ca0655459a1608ac67a5535a71e06e41924cc7966211d423e842708ba1874641939b1aa200fc035809903721cfc68e45dd83ce1bbc19b85dd0fc2083a598d5392a6a321c01f8b310c3218746b28d6108ba01ac04c84270b2a0ecc1dc8589077a352c26d8473097a355c986938f0372336c663835f197e55e46908d6706660bf45bc4b31aa7254d4643845d00d600fc04c84210eae16543aa858f077216241de81eb0ac24a042fd8d670c82352c2398d57261a06e4663835f1a420ccc598553983d6184ca54553588ee352a619d32d186622722b0c7570eaa10842b054cb8eaa532aa99c7550ea6191c39355278eaa1d4ca6b551b8eaa1d4cab454df88c63962a6cc6d11905535e322853f0e4d5306699873d1a5552e63aa831b2b9552b62a18726a9531d5c3aa84212b6552763ab85950b1e162469a8d2728d7108494054218eaa1c02a08c4c324ed2ce622e8eec966b11c423e8d2692cb2cd43878b3892bf2594387895ea7bf0ecc1dc875308161e2a9eac7550ea6546a9cdd39b1a5611d46a4539b88f211fc69453738c3e15429b7cd530e72347299ecd350e72346298dd31b08d211d4693531b9a72118c6944b319a1a33dc1df83b9055a358c1468d0d1a420ecc1dc840b08062cc298bc5cf25993ca63ab875503d6107c30f85fa8853180c25e8428995b08ac6564a1b9a7a34b42328c869433286c519867f1431286e33d8679143536661ea81c88f7f117c25e8605088a000493b41f98c1607e20cdc067007a1efa0cbc1971c76066c6cc41978346065c79452f7819a137a95bc22120914a960328094a4d7123c123525f8c6a4a9261bc4c3006a30dc436520d800a441c8f8c3011e09443e6fc81891b3d2edeaee8bb6a21b2c4433f8c3ca16f48ec21741f983f210ba851c0690431285e1e88a17081d41ee1e282d30cf247c2827c5a303a1410604e83f50f11406616984048ef30fec3bc4ebb86f60fa2725c3ef27412d1e0379252946f0fbc0ea4a1d8e1e14d2338c67109e927dea9c8589241902a605493d48fff01749cd47eb87ce1faa3f9c60f27811bee17886fa8bd3561c5a344d98b761fca18bc3db27bd0b9622f87fe842f01b496e40a985ca085c0549439236a101c0928123256e02ec06280e701ca0c5c3708ea909da0c4c26c84a5083e4ae421e85e71b0513662e084d90af205e42af90de86270c64aa28312862f049495b80bb018a048c0728a1d01ce28dc99983d90b821b9ca5885e9062e195c21e949d0e0253c421094d11b0647d44fb8d0a862f0c5c2f385ef0cbd0c5e18b8583258650a431d93071b050c5e1ec948110a20c5c704c5e50cbd17a62b993170af216ec2f489e3237e195ca1494d8943b5174aa88dd5143a360e1ec94cf29ca0ca26bac237043e41aa350c41f084212922f4c5bb285217a431d86a104ba278c981910e85cb02a495b82e489df183c75d42e585ca02a409f85c1024a048c07280e109de1e341ec840b15820ed41dc8e4b038e41ea03ac54100e928a62dd937285cb0b949ea4a1d8bca17cc34943178bda17bca6742e581520f4451480e501c20c5c172842109ce13ac092840b076a5664ac095730c2a49acaa894ce85cb0c5c37180a92032) (ReplayFast.packedGroup 6 0x33eca2e823f19321114676802d105a00ac4248cb927de066425c8cf51617126410d4879887e566464346b7aaa2193402c80f7009917fe06e81150212343ca2e8c9a81bb0164794861f0b2a163c0f580dd10f21adc6438c7b13ca13c432185fe93cb31ec64385610bfd1ade02c8ee30ce60efc1d982851616279402c8f290b2a163c27986b700ca3a4a585c0591dc619cc1df83b3050a278c4f2c0591dc61244a6a80cf043521e602c8f292a7256623d9c58f0b124c5a125cd11045233ea06ec0dd00f60164794824b2aaa56642548b3884972ce432680dd00f60164794844d0951037602c8f2901ba190c59c8499009a03dc02c8f2901ba190c59c84992a9103de03d83bf077203b412189e481bb016459c848d13c501660f580dd0f6615842fe824b2a72016407b845910f234b46868031097a49dc08a86cf27cd21e60f580dd0f66158430e932d2a72016403d82431a2603b41a7928c8f67016406e95392a9208c4a9a42e5845233da125c24b01ba54e402c81eb1a1a343c11886190ac233aa125c0dd2a72108402c92890eaa07ac12182291ac233dcabc82e50c921a1206ec05901ba092c3408d3c8497016406e8d27006203dc944845903d6184c3d98d3f0c0a12f493b882110f2092c12f87d91a822c2c35e87d48fb31b049ad424b81ba349c07b87b31a7e12f402c803108b2181493b881d0c26105c3ab875503d646947fb80150bf618f43ec8cf11a8608b418d8d1a80b303dc94480dd03d6016430995391a4e092c3d98d3f097a278c585c7570eaa18dc2fd89950dc2351a3d9c0dd2a724a24abc86e31a8d092e06e80592a72341c07b92890d7a1b3cabc8d3e80b3016412545db812606e40da8a2c8497037469e8d07049656cc4f1424b845633c202cc1eb00b2092c2ed8c890c321584aa845ff845631e22edc5db08424a243aa81eb299617fc39e87371ad635bcabc82e50c8a1a122ffc4210eae16542c7858903d635646ad86190e624a046ae45db88b217fa125c059084203dc9448757077e1d541dc81eb1ac234b4a2e8619194615842fd8d0d097e33dc3208d63055a0a345aa405981ee4a2422c824b0bb6016469684bd0bfe355c2c785890b9e171461d405988b2016469885ff03d61d543ab84210c8217ec30e94c08d7f01ac24a8cdb01324c340dc835e80b3016407b84bd0d9619cc9448c9310361abc61e405981ee12f401f8421251211643ab875503d61afc32085fb0c3a016467e87b30e7a33d23d9c49518290166035822b045e344c681873d00b2342a35fccfb045634422ffc49502f1176e12584210eae1d540f58c87191619042fd861d191a0a3e398873d191e549c642424b8bb631ec07b85db18fe12f464386c10d2e19cc94483bf07721ecc3738b5b051e0ab40768071049652e45988c8e8bb703dc36086970ce610849448459076616240f5803f00d632bc2ff86bf0dce2c2c25e8c37183612541478c950bb6328430e873d194d0a3e34b83bf07720ac440d8b5b051e32b2585c06b0d821a5c21083bf07660ee42c48b0b192a0ac440d822b19dd325608c80a3012600a40a381cc961719cc1df83b3050a3274260826516151afe07b92890d821a5c3398d050dce12f461e45db81ba07ac2ed803f040a097c2c7842103d616243ab8595250217fc03580f7097a1afc43d923b114a4fa465480370e6e4e6c64a8495271d32be07b86c10ce634b425e86972512324e3738c3c8fb3188431b86390c7a35046a28cf10cca1bbc0f388688f7f193407647b385120a3440d8c788d03090c68345db9a66527207bc0dd1a7254e46a580f701ba34e4a9c8d4b08421d5c2ca858f0b1207ac30e928129724dba172c7572ab503de6a887310e7a354ca938d4881bb037407b81039a96040c6a88d09048609041158c831a3a33cc808928a8207342412182411906104c68e40f7887e278c06e86130faa1b846aa40dd9a324a2422c87570eaa07acaf780f70c2618dc95485fb002a3fdc10381030faa0efc1d985890d7a1b8414285db097a345c06e8cb505be34a41728c908bb7162468792d705be33e41148c8905cb04648f18e5282071d5c36e868c81ef346407b84bd097e040c6b0945d1945040eaf78d1901ee12fc94740f7abde3464944843f08b203dcabc81031ac234d468680d905be1b3c67b8c1b044e12842528d2100ca06e4aae81191ad233646514103a51203dcabc95ef1a3210fc22c8d3505be32fc452881d104249d4424810d1e7e144c3658cf881ef57bc07b810328ba328c6578cbf1925040e07b86bd2bde346421f845926e635846868ca301ba32c416f8cf70452089c6438d2100ca0464aae95dd29210376302805d0206144c1728847108a000c3ec921724ea1ecc3df80dd0bb60adc3405373abde03dc947c43f0b2a163c2798cbf887e0b7c65f804526e633ac121824118f24a3c6765373808a10fc118822b045e31ec681928f80ca0464af0955c997f326c1158c98995f10fc2ca858f28a503deaf78d19197e4dcc37686bd01ee11643aa8d0f1a1a32bc302941105be20746759275046208bc92f8c7b1a061494209887d251d4dce65f8d190d7a03dcaf7928908b2043c376943319b302bc1df83b3050a1d543a98d6119621814a08826505be20745868cf724ea497c292870f10fa359a65fd5ef0dbe1864af795cd1a0232fc11894d6997f)))) (q (q (ReplayFast.packedGroup 6 0xfd446441c78846107caec85f30bda108400e80230ae209748aa917523721aec1ec93d7043a421c79f882b242e396479981c71d1e12fc4c74543854a150c0a9896f133d1aee4a489a68cb3118c7224571924e26cc496867b132d150e35d85f30bca108c20f8659054a054c35d8cb10a8615e42b882a507aa0fd43a985f30046265412e88d30781265615285bd1962108421292ef255a1dbc68e4543854a0fd49bb82a50ea610840a983f50a86236465885730b7a0f54013801d084a48943b7855302e246d41a286b91a5123662f685e50d41150e65886bb002a008c06b83d50bda1794210841f0cb6150c25281b50391234e01385f7145647e417946bb854a1aec1fa87530be617942df8d3d0d1a3514464c3db01960724141804926ed1f860ef88d88d770a940a98791083e44fc6b185f30bca3514065868d1d0a464c261898e8d43024432d86a08a8717b42f28421003a005420f8b34854b150c15285f30bca108c20f86598d1e57622a1cd63054b17b42f986bb1962108400e80150846107c2a185b709e60a9407386590fc215bca2447e1803a00540bc88c9132a234c28087e11d26025443c81b927bd23262f985e50d1a26bc464933d09fe193c8c149af803a005404b87e19a82140428589948cb317942f68027002a008c32c856f0fc2035c5c1495f92be1c4438a89ae8fc317cc2f2868d0b460f6c8f6802d0501150e65789f7133e17b42f986bb0a8632d43c48459133e108420f81791a3623ca2a1c9f70be617b435d8cb108421e248b2918b0c4e150c761919a8a8710848b282890bda108c2fb87270e5214942dd8543065a11042798f9710660aa403087e1041e41ca761c5e50bee1cc4380919893ef267c70489f70f123a4e210841f227e4594231918a9c13142427e8994966b196ca244a1b966a286a6b7c02d077e0ecc1404d638846107c2d280d509b935760ef88de919f077c4674cb5996a234c2828994996b140c65a4d5b87923062694c5f300460f04694825c91e7076c0f088f298e3077c638496f83c225ba6abc1e112f535162df8421003a108c011928709e13506210841f1a822e542318d4388e2381a6a0c421083e44944f2915a9a7f04fc19d431b8ae23272172c31b05c934f62d291ec9a730e2c20746818842108c2df868091fb158c2ab88fc9a6b19448d84d33805a3d1a698c0cb024134a6013801507b634a2696c423083e169406684dc9a53032c693c1550391348e2d280cd03a110361c5840c9a3b06c42a94d1b812212923fdc5a50ff5132660c8677115221042644d19866e43fa678cfd91f8608a46e24cd98792501265fc091038532ee89f84c31d0932e6173838b07e20d6a65ac50d1191252637f894897a33b0c2e3487f8842107c43f45139962144c5e885d49963144c657c5ed0bca196a656c1dd11e5054e2d18152924f32b44ca867f124d32b633b86791235144e64e8421083e144a653c237043e41d2651c3f31a4532562108c951946118423c847322b5327664e8ca7192a328a654c403213d329e64e847308f2118422e85ed0bca108432f915a9947108420f8ca3225211fc8924ca388da119c89a4c9d88ba17b42f28421193a328c32f91669947108464e841f224e11d48ac4c9d88ba17b42f2865f193932861e99364993b107c64e913308c645ea64ec46908be450264ac45d0bda3822646d5ed08de121423d9128990316f42cb4c2f88c211b470541f9807207e2613c4791c35306e2f285f70e012f463708b3896b716845e84b398b6e50a2598c70f00152c2e2db859693ef11742f685e50cb1279623e953e90ff024425148798b9617248f647bf87a2104235bc09112111a0635584f082a71d4c2dc91ec81f7054c07d434986924d822ffc0691051144e25081788143014c050445987aa4bba209c3cf0cf216743af431b846e0b9411d908e85cb440c11990b8851f117c9b5956a8207199cadb868c81ef19443298c2e81bb00e443f4059984e00b606e802d1a920164794804d0206347418d8d510e7a1ccc07b41038e761d0c07bcd530c72352a06ec0dd005a040a06ec05909323bb2016c02d00b2187c20f87570eaa154495080590c3e00b42a889e300b2187c016928501ee55142c780590c3e00b42a892850b263ca431f85491f5203dc06e8ee3083e1d540f582e508261164a41828e88b3340c1178cea85cb1cf46b58d130d160a3e3688c53045655cc67840f7805a037402c804d1dc60ee459c849d1ac227dc07b424b851a2d8207bc02d00b22ce424e8d0d01ee187c20f87570eaa348411392a119ed03de02c84272abd00b602c802d049603dcaaa80591e5234f431e8d07045233c207bc24b005a1a0402c804d049607ac30f85610c9a03da125c059009a092c18d802d19023234a9c828f190d092e01680590c3e07ac1258c812a722792125c02d00b21efcaaa8d07047e346a016c43f0eae016420f87550c3e4a8402c8f29005a092c63d94d90d92321c31b8c8a849700b422c86d10d92092c02c82e51e5111662ff802d0d7a037422c8d0f2af212e467586bd0ea6345c9ed85c10f1100b606e80591e52116435b88790bfe2cc46878d0d19d6517431b8c9b1a2200b4a968f3f005620b465d88490332144c68584b916152cc602c8f290d6e21e459882e58c6e0b92598c5ff00ae037402c8f290c4211641148cf719f2) (ReplayFast.packedGroup 6 0x264828d6911e623d40168ce90b1e16242c986110c52002405a863d1a02088c6489335037215da004c01511e6351c4828d6911ea18443148d730c6223a4661802d19d21d5c3aa858f0b26357c2a48527123e24644c3882f0bf64bfc31e8d010446018c6488041200a333c19b8008923f357c4798d4708ce355248dc7550ea618e439349138b1e164c4894919a4be111c68080610f8a333a489c7c52842154a484c47102f124164798d471aaa2406234817891e700b467488f31ad208dc68b48f391d2330c4798d7311ea00b467485950766163c1dc8753077a18ec9838d7106520c045d78b8f0e66357c3e186610e222dec1b2807724a650ac805950f13e123ce0bc89011ad2549c6af88c711e5240647a802d19d224046489011044a3402480c02d047a33a247acd25005a23d4674435d8eaa0ee43a983bd06ba0d6c31c94ac91fb1d543078700812b00f403381a7012923e62ef872691d300b467488e91a4a23d61198d1691e734dc2398d5491d300540168ce90eae1d544748c91047a088c6b48d0103da18f42fd861111db34dc2898d5491d316542c7927110511c8625785b70d724964a668afd09e21c8439180eb08b523962d180cd0ff612bc46fc4e11d6a48d246cc3f52b05234e1dd83b10641233e3a9878a817f005405f95629193005406292a6917f3b9c6c6817f1b3d21fe008930090f321e443f8e81097a39e243fc4c1098644ca43cd17d1d0e12fc8a146bb871a2bea00ac6bb00291dde2b684a2802b267c00a896e8eeb14b46b945f78b721dda2f9c78b25f117b668882351915179616483ed169d0c6e1f8831a8a870e2c92244238b564f1a210c3f32401005635d899f002a233a20fc0cb04fd054e5e893e2802b00540a9842101961dd218dc38b04f10a86a7f8223047a420a0e3d23d038e08cc11b821f20a1071e2a182212ac904ae42d8557274502a607382ae802b0054a1c86bb119e267a013c3d51455005635d80150846054c21084f10b760c6c0bc40238cf62a4a00ac023002a0f540a98421258652ca00ec2a10691005605480150bca081400281530842009c00e8023258613d4073921102564c240e340a98842107c0a984f525864844984801510fe30ac1ea80e701b2108c27885bf2a4a21e435d899f0be617b42f28027003a17dc01188bf02561c9c34986e90152076c4648a2b036e257c00580fb097a246c49c89ef12b123262f985e50d26005410288f511ca23a44768905056e07d433f8fd4917f30ac35d899f03b622fc47a8503120122fe0db895690ff10840a992c3002a008c06b921090f3107c21084a302a613d4984815308421dd696192108d77054c59c46b788d2120c702451388ee05e2152c005038f41a46bb4153838e0a944cf85a314fe0a944cf81530a2625fc2d1877523da00b41df83b30d76071c34b86b70dbe0a045ad891912d22c043f0d1fd285d144e0ec8513054a267c0a9869712122c0445988a30fc232b445f47e18d76144c152899f17ee34b4472942f11e91dd615285b7133d1aee289897b03b22412289c6bb054a267c289856f13091aee35b82a5133e168c28981c70842107c37088790766286c0da81cc8d6f0a94a20899e8ca708d410f82371bad176e7d98fc9045236da2a1d039044a424a212c4bf1d110a9646782a50d7623ca152c2a524e61aec32985430b56071c34b8421004e007420f8425160222e442185c70d6e15542ed901f094205c437094ba8d770a9493986530a8616ac34b8b011172210c2e386b70aaa21fa35bc5c7192a05e2340c38f1ddd194e0ed88f90a861a5c58088b50f3a22cc451865309fa05e42e288cf038e108420f809110fe15b4252864d0dc20494340942f0196247a340c9ad1aae1c3c3a295e70d75194e152898e8bb7155443f88fc8a87071c34082a51332179421085f7083e07844bf86530d6e1b844da84a1094a1dd446f85050d5e176c4a887030dfe150c85f45db87aa007400a85f70126176c1da91f88eeb071c35b86e10ca61a043ba46b78ca6071c34081e112fe0a944cc87e10a0a237c3ba86b70d02179400a85f703b602744848391019625441039349136a24c44a481f520691ade0ed86b702491dd6210841f094a02443ba47e1838e1a0415289990bda179400e8015083e355486187e11976464c36e918b046e08ac0028f4720e51f863f081c70d020a944cc85f30bca032c4da8693126219fc8c947e1838e1a046ae465383c2071c34082a51332262c27e8653038e108420f8d410dc244fc8b284651c65194e0e38681131625fc329877583b62422329c1c70d020a944cc84fd193a06e404e86e10eea17b42f2801d002a0b9432980051a96440c7a3822720d51dd6210841f09fa42e48508463215d1dce2c18552881b0f4420646a19fba1966815822b1f8d15c61e993372115150e46f82c1127d0d1670a86591c490a96211841f2bb2071c34586730d0234b42d28d5d0fc255f445988a30b3a1d7c1e683cf1226478c63841c7854a054c152899f0a861d4c65885f30bca1084013801d084a008c0e387750ede1dcc3c886a11a7a0f5465a8e090d7215c40bc825d11b20f042b9855302e20d149bb46a18be6179435041c7933e17cc2f281c70d431a3c6b1868c838f150c15287530bda1794211841f2bb2306c65a8e090b7e1ae40bc91ed038e15c435088f28ae3)) (q (ReplayFast.packedGroup 6 0x36424cbc19d03223c1a4cac19d030a3dca4c7d1c724fd227e2d0889e931717d42f391c507b61a34446498783da07c498749458026008474a80d69253251437f89a2861b243c37f8928820f0f548fa40f58d5a1dfa078c0f101ea0c346c081071ca926169968420930330bc702497f8b76112c384481982be0db438a83e7103125ee173838d064925be1e28eba92d30ae493f495f819617ec09249598d724b1238cc71f0e320bf24a8c44b203d02b612880c101d202b24a4c5b90f0a0fd43bd45d18b46174249fc333065e411a198cf6906623d3a49cc08f011200a241cc4690a1e4a4c41c49318146010c00a460b84a248041d6828081bb182c06e46418cce190417e4273930209ca26ec43301a61372496c5a10ba5249e0b18167017d1cb639693d70e4d005600a8f3890a30054428491b802a360a489c0152941241600a94e491fb005481848f5802a4782479c015299d233e00a95c691630054abb46b3802a1aca299c0150a6521c600a9482903f005440f4259802a09623d9c015284d17a600a85e88d4700549fc4685802a1a12341c0150d4519c600a86828c5f0054a0745fb802a507a2c4c015255d0bf600a85fa8053005401440a180621194050422f88d24e64ae541e78f120a62076c1ab116100260f382fd045e05e400481e705fa1624076864d0ce22414020806907720ef404c8069035e18ba076c1e705fa16243388d2a8013002417e864d03ce03b2004c00903ce162417e81790c9a19c4482804127be1ecc15494070dcd1ece33883b90766102c966864d120a010403483b9077a23cc99a809906be15aca9946718c920ef41dc8075186518be438835f0429162617e81e7005a162466e823b1a3d162617e81e7005a16243a18cd48b130bf40f38589046e340a2c4c74305f908be016822f0b123352117c02d047608bc668458faa3615322c4c23b044a33b226dc4db0b122b3c33b8ad68b1319fc33c8ba089b72e8c56c867b17790bf60f382fd09b600b46818cd3047231ea26dc02d09b631f41198c7689b700b411a823f19a90bf648981e7005a0ecc1de82fd11fa0c8a17ec9130012079c1dc83b308160bf43d943bf8eae183434642fda77e0bf21aec04127190bf600481e705fa0ee41d9840b119e1b8c2c4859509b61b842c784f1005a0efc1d98009119e1b8c14086e10ea61e342ca863b00d640bc2b58671261218bc51c81d915950bf61dc83b3081600b41df87550b1e164c17a934905fa249c496933f123606d4467835d0dc64f541408931127201ac032855311ea00ca49cd38f05f924c601e92d2925b0ee41d9840b0f65249e0168d0319a60bec68942fd805a249c66a8ce505fa32da493ccc105f60c0465e491f8c1a1a3a317c02d0c5e334c64d82671a1d23a64748d06923701a49c749198c7a5442347c6e30d1d244e0f3802d19be34841198d0c91db00b411b88ec91e701a41df83b92ad121b6242817883cf05e40f3886d1a1a21b40f388f31a1211fc68548f39a1223cc23a95271a0a34544898755291d244e3988d1290272fb44094905a636331a479cd0d1a1211a46834869846e21a2436c86d0b2a163c938886d0766162441481cc90db079c01688f3046e21b2479ccdf11db090c63b462f805a23b43178ce091db098c1308ca490eb08ac016823719a121b611a8c8690d3087c67b45ed80ca4b42230c03b0131079e00a8009005a1d5c1df87550766079c0f6863d284217ec3309467260e17f430886e1050211845a385ed02f201bc2c4859509b621a4476802d19ae08d463f4869802a16242ca84db0eaa1d5c0f685fb0bfa50844798d4d1aa2354c3778d4f005a00140f284170cca18ac434887510da327c11a9309190523ce23b847311e635648f78c8891e701bc01685950b1e12f44768c7704c650ac08b89d491db0ecc2c4882926120742317c265192d17b60168d0919a634446878d051a2634540f280390cca12f420b862b11e5118600486610dc22d120f3c00908c24a7431d85950b12079c463946709b617b46858d091a1e341425e8473182917b61df83b9055a18ec32f85fd005a0ecc14085890b2a231c26d85ed00d619c4984862f11da001410f8cf291db00b44768ce3043e33ea476c02d11da0a3410f8ce119ae12f45aa48ed99f233bc64c8473186d18be0168cdd043e33d22f6c3bf07720ab447685ed0c5e24146a484771909241623d8473190518be3ba802d19a20a345a445ed805a17b467141e7aa4e1f0c31d802d077e0ecc4639467260e197c14085fd03ce23d46718cd119c2339c6628cd719ca0a34317866500be105c2ee48f58b12165426d83bd07720d943a9821f19e633fc67c8cef04c612f4586871115c1079e0168ceb1a12343c6698d111a2a341468981e70c5e199425e8039082e23ce37790b710b123b6677822918fd23a66758d091a1e0a3c6824775843e08d463c4577805a33ac669822318f5118600486610dc2278a004c02d19d223cc6a389051ad223a466180091a6e182c2bb8d5f08c24e9c40e92750eea3404031925f2672149448d8d728eeb23d44798d47120a35a42bb8d5f11d2330c0168ce9001234dc3058461274e207493a88ed19221f144899011199e1dd461048ed805a33a411183571a0250846b94577801215dc4768c908aef24146b488f511e600b467481b91a2e087c68089130ae9) (q (ReplayFast.packedGroup 6 0x25cc81d81d911fd30861ec881093630334a824973a07625ca4c9c1e11361248e1bf92f09027248c1f081e1080a264c40989b0924707844914967926e245c4bc8967049e0f3c33f92ed285d306e83e9021044638ea477c3cf285e19fc9cf42a1854253fc7e3823120550dbe1b7838311dd25161ed91f4927b179c2fc8945029e1c0449e4c15a656392a1d2c37b0792479c93783a527252b862b79262928b0f640a789451421269e1bd8cd88bb707b40f585db15c2269a12dd32d04b5199e37586670dd92fb638793a10aba4c625e7c1fb12092e861768b90971f4cc450d4b83897a55ac36093e68c3f187c024480f8cfe203a44ac59d0dfe225442d4177802200340bb4b5b869a0d0c09d4b4f809a137a5a4c56b036a0a9c39342e585ca001250ec5af143922c61fb88b0862f51d418b44dd8b4a1372217c037085d28de2378c2e93cb11d44f2442988e610a207ac3fb01e9150e1f88542943711a4ae5499f8b6628da49dc02d20010a76309829c8ac307b42b0492f805a334248ac02d18ed242e0168cde91b700b467348d5805a334a458d5871161233e1fd954090a30f6442848cb8796481a461c2d32bb523061fc88ce82bb0ddc0ae44ef8c1a13ba19ec3e706790dae128836a8647232c485892f07b60c8a45ec36d16910c8e191891512750c8e0f781eb04fe032c191893703ba2302191c1ef03d609fc065832308034b7c46281d911790c8e44686730d1607bc0f5827f01960cc446883230b4627d41fb81cd125204f4200897903ba2352200c99f080207743ad88c311424734a0188da933f259c4a189530b3e2f3a497c98b1215232e465890a924b033ca7b48cb83d607bc20f82c1119524564cf8d6f03da108436f8458921f0fec1e0441f87b6107a485c30d122e0b6415f892512160c3448b88e106620f8449785ef03da17e40f881e11246168c4fa9025121e248439393a1116a201440c891507ee0d944c381ad14352386186891703b223825a4c2e3257d2ce617195ea966b15bc2ea46a183da1a8457d9049044a434a57dc21f046e420a570c1ed03d62b5e2ed821f046a3732198c1ed03de0cc24cfc3f3133d2b3e16b82cd122d2b2e2b4926295833f8c2cb48d191a207840ef88c491a325cc0ee88d092c737441128e1a92c306b40dc854c92bb112c04c433187f60cc24a7c88d28ce21a24a0c3d7064124fe27f8178927b07c40f5933a8af716e42bd4935843e08dc84049339ed60cdc87248758aba1c543a443318d5a0ab2191c1ed03de4f4a186c32310ea0c341f983f107ea0eb42f7801b004a17e43948933125e24f415b833102e20e44560433183da0cc41c8893f120d24ce2fc830d07ea0fc42f78729064621d41f9801b004a24cc1c88171126a07b40f587111282239c0ac8f4b043e3d5a4a0c1ed056e083447081591ead24d63888934927f08340ac8f4e926b07b48238f69041a056447349338bf20c341fa83f10bde1ca4191893312690cc64a0893f06623d6249fc337127e40e24a0d09b127e3da249ac71106ea426a499c30d0bf20fd41f885ef0e520c8c0f681eb0e220dd482a821f1fdd0c8e43a830d07e20c8c48a468f83da07ac7ee92b721390c8e1f883f3126a0adc1fa8963075a17bc0f6801b0bf207c40f58729129e250419183291266101c1c8955321ca20a4399870f0d1e432c2b4895c929f0fc42fc83f50bde1ca42f381ed03d63ec47ed8fdd080e071c7e4865f045a1cec6da849f1fa11b7636e8fd692830fc42fc83f50bde1ca41f98935056e258c0f6801b004a07ac4a08223044a08844a79553213a439486983910e1e4c1c0b8895d092e127c2a7494f87e20fcc49a85ef0bce07b40f58407038e377c32d938b0cbe127c3c3908f1d6e17144b049418bf20fd41f885ef0e52179c0f681eb2092411c20381c72072197c11c873b1b96127c81f4933875a07c40f58323080e438a43ac30d07e60fc42f385f903d624a43818875122a250449a82b7123f07d47ec4875861a0fcc1fa891f129e21d4497491f8bce17e4381830d07ea0fc42f7872912520fcc0f5891f121624cc0fa87112065247e2f385f90e0607b41068711211121d649e81ed03d60adc10681f51f611a3e4b081db11dd0c362f385f9020e0ecc3478703061a104449485f503d6339468982631ad6247c11b8d64861b07ac34785e70bf2041c381830d19ca344c0f6821f19f91a3e08383b3081621d41c8838b020e1a3c3a9890712c624bc2f785e70cb607b40f7801b004a23a415b893d055a1b840b88159199d1a3e2fc87530bde1ca42f3865b03da07ac474868f1a02087c674468f8bea179c0f681ef03d61b8434782ad1596338c6688ce7051a1c4449a4acb83da087c67f8cf90e22098c48a48e98bde179c32f85f503da07ac66985771a2e001c24b868f11d121d6083886983da07ac4348d0d19a60894675486983da07ac43a886919bd29fe2f785e70cb5099e53f826704ca3f6253fce6304c639aa50dc5e70bf21c0c0f681eb061a26624fbc929133127be1158dc0933333c44cc9045044637ba4f1d3af1f751a860f681eb0d4127560f681eb204641fc10f90cc936b409c1158fc293673fa484a82611ce526be048865e935b176c4d3cddf044640e24d1d03d044a42e24cfc1ef03e20f4c1e04999846a087c6ed4997932e06540cf81a11b19265e4cb8df90326) (ReplayFast.packedGroup 6 0x122408886da87c722341f189a910d24b021f1c48707c62632243c4870aaa4b1a243c6d51122121c41d87a1113e1b548e2892b05a60f1c4fa894d06f60f8420244878daa21c444f864f0a62105c20c84870a16239446b46d58daa0e1c1bd89470e433a7447b46d587920f848e28871113e193c2dc84170832224c37f87210e961c2c44c8817106e1e7c243850b123a0b4c33c86d50d2e1dfc1d68811119922661f091c50d1e07644888e9d11c51c868e2889f0a62226c3d093630d1e1c8448648938792193c20b84190e9a224c44c889b114620dc3d0927d090e1b3c202489fa87e268200dca55003516be7638feb209d14be2ad852e87c74b041f185af135122460ec89028b5f1a0c2d789a087c70f8c2b5888d83b223da1f1c55507c5222621b8435001a3092434c5550ad60f8e1f1899a8b5f21a42d789a490e314c40bc45af882e106c2d748698a6224fa2d7c3c90b3e21a21f1c3e30a5f107420c870f274216bc29748698cee4ff460c48518f0e422a426c091024914c629892c0903f168c56545318ade23dc2b4881f133615542d8853103b2213c45a884d0b3225b452f8e4b135121362d887cd0e9e269240fc569103e16c44cd481f909a15544cd8531883a10640ad85309027329c4f1447d84a20ebc176828123e60114010447188e2453c232916e88e311f423891308f9b106c20e88088db31b644448b008f670dc41bb836d14b91c6603888908d67051c2c646a3808212749de468f878e4062342c59d27224f8a341c5a326fd19c66f8822d2091190611482351f8905de0bb90048a5714ac2938f6e856b0ed415a462f8b6e403a305cf6f1ef6149c7b945f98232394a003c007126117d600389388bdf001c49345e7800e19022edc0070e31163600388c8817f001c05f4015800e0052299c00729511006003885087d3001c48d43dd800e23f21b9c00729350dbe00388f28663001ca354323800e2302186c0070d650bf6003853283e3001c43841ef800e207a0f6c0070f6507ae003868482e3001c3414107800e19c2049c0070c5d00a600386a2804b001c17e4021800e00a200dc5a10b9e16340669409113d004e5378a3b0572293a003c107004a2514200830d02e2001c0128093020e17bca3381eb03de25141ce91c911d2179c32f8a7f0c9a07c41b38013003600843c08c2f0b4623d456583f7120e0fa44734171804a2514083839d07b221a40128107128a0c341ce81f103de001c19187810036004c0f5809303da2ca404c83670bea179c010841f0b4623d45658811039e0fdc34980af02e2259c1f48920864700940838945073a07c400381ef06464f5c3c54323804a041c4a283d907390c360838025128a23fa049c1f1004a251408380071026024c1fb95870dc221a41b941f1804a2514083839a82e307b40f589d51faa0894821409381260c8a0a2cf4f044a3d82049c025128a26441678976804b07c40f681eb038e193408380070bde179c00d80250cb6197c0a286e30dc20cc44c395870c160f741f9836f02e223842ed80930596125c24f854f120d07c60f681eb038e001c2f785e70bf2196c37081450662561c1fb8728828b07b40f581c7000e17bc2f3865b0dc6041c0f781f101260e141bf838911d6051447841f18646204c12f830c8127041c009801b0bb6024c07781ed03d6071c2f785e70cbe127422e80070cb61b843718fc9212a423c84b8b83211905168e4830c820f041c1c2814503da07ac34781c70bde179c4d785da828b041c4c881ed03d61a3c0e385f9127a4d240a28929213105161c2810783da07ac34781c7000e17d42f381f1020e1f341868145111a033c98847cd918a041c0f5868f0f99041e1d683b3020e25aa462c94303e207b40f5868f038e17bc2f3865f01220dfc2ed41f183da07ac34781c70bf2253c462897903e20f6c1ec8917159e262a0f8c68f002607c449b897303da07ac34781c7129e23144bc8937122e2b3c2fc898b92864d240fa8c331fb124de0f681eb0d1e071c49b888c929f07b40f5868f038e001c18683d313161b8c4464937800e17bc2f3935e9027264440989368d1f1a3c2f385f903e207ac1ec814f2a39204e15b83228d1f25143478812928b001c2f7830d07a6253c4a24813800e179c2fc8703102617bc0f781eb12f2250c4d5946718663f640fa8fdf122d26ae40989790bce17e43818c3303da07ac4c9cfd9208a08948684945800e101c08348138bce07b42fc81eb10261c0c4fb481383720ffc003839510261e443c585b911a3168c2e74813835a06cc1ff8367000e26ac3a9878107f223444c983c9128a1fec40949ab87fe001c2f781ed0bf207c43c685a3039a0eb41b290250e4d2646165832292fb08d46ee46a184523722003c6a1061a097c191800692a7089c1198db28d43001c347c323059625aa1b9c01303de006c010839b073a0fdc47a436f86de254c1b988f08527149c85a40dd83a63d9a003c1ed03d6554c34786a120923f742f785e70036009432f800708ba127c24b90ad219642d406e80630c6a207493a8293088e4ce47b5852521ca06b49ba497187da4772483c97d11e22fb44b848fb8f22436a473c1d911f50fa64e7890707d20c8c15c81d911cd24864d589910cfe2482483c1d9120d30ce37f8942985f0f841f7897c828b07bc0f58145061925ce0a7958091ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250e34a81ee927b1614a45493983e211548074937889653d2498ceed05051396272853a92571cd48cd49298c2210f2487c75304a2243a0e8c3db0ebe16240a681d0924f0f6c0e6491da642154a48dc2f117211ece48d87b3123924860b7816d004124761c3837b14b5246e3d98a6f07022dd248bd2e9170d24462c29006921b158c4e2490785ce0d92481d5a7009a129a188c02d062111c65ca89e51a8644920c6d1151efa0634701434588e20d1247fc79b0aa523f606088f382d223f23afc0c10ebd23661ed85850a3e470c0e680d102a9220e2b694e88e3f0dd45b94681a7d630c446c406983be568403485c10e3e23944aa868111061e2238fc0690e3e077c4728a0d0d0223ca38fc2510b7a0fec35680f529fa1c7ca5b48fd82ca008247bc0c104fd23d60ed89c880d3077c03495a09123076c4dd406991ca0f6c3ee889123c6053c1c88149142216142c180c1004205a40dd806900d632e42a98b1f076a0bac9be92bb258522460ef89e711ea077c8e29515144a28545119295112123d647281df1942009c479ca27144a27c434289f891e34f8c388836d263922462818677058622420dfc165028e06fa473c56d11cd23ae1bf93ac91d316241e048e7804217d453848e583c2238e0ef8a0091c309fc141860d239523761cc937691af25f47e3489f803200340aa4893807a3a32428d4d118a120d61c3837b14c9203e00c845a8ebf034401043a18ae6432a16bca1f07420b5c3af82cd16351d7e44f82d70742287c3af83f31126214416d8c688ebf0b045b542d78742287c407883505ae1d7c2988a1f074220d446e488b98161c445e242d785ae0b345764835901e0e8441a8a1f1116235c7778a0d252e00a444d8705036603fc08880eb1b0d235e1d0888b143e235c41a83a1101e4a641c88a1f252e226c38281b311c122c6635871117d5222e445880f11c622c441a48e38742287c16b82db1811222e1d0888b143d238608881171c5d222e16b82c1167d203e1d08a1f1116203c1668b1690e321c458e48dd85b60b3458c48d785820b6c5b4488b906a222c1d08a1f101e235c1608b6691af009c5f48a0d11361c144418c670e56233608b919691070944441435386a61bdcac443a187423152464d517116922c6014889900321abc07588b1249523162f19014918346dc65545e58ade50621d0c893106a227c1d085e50db327d48c892970a6229548e280c325e6051c01085a10b6e4b1c57081ef0e1206dc0da866100ee52d22f2c893113e0e8441a89f511364a5c0a3814d07aa14c48c889f50b460fcc2db81ef15c23fac00486610bca035c12b80a70782165c37c85228bcb1c147778ca321a242a40db81b3113a05e423c95f08743224c44f85e5074220d494b8147232216842db93ab095e2b842c0800925624f322f2c893113e2a644498835113e287c4fa889b1182168c9d58ae1118a314c2d985e516ae305c34c864f0a161b622f2c6770a0e17949d4864f169523166228bb518d630b41e6864f23a1227e44f8bfc9183167c61c483b8b0220ea44fc1dd143d226e37f8ba69117287c0ee888a91330f6c5f74893901e3142437d2eb10dd224632893a8911b034c909488b943e077c603429b8f060a6a441c6b9119e1082438c71115c921a65b6871112c921860a781be901b19dc33c8b068fbb05340688d988d3b1a743ee880c90b31d5492345dd827600821d1c3a30bb920361d1880c90af0e8c42c483f8746215a41ac835154920f624986ea907751fca039236899719dc26543a18f0a510a1cfc6990cee141c16488830dae0e841cf91d686771e0419d48379fd63b1c4c4483583ae287a396d4a50e59203e0ef8a1e86372c7c18d47cd892a13d23afc2c1059a2b123a3c6ff134d0eae33c83aa88fb07ac23e4721a3fa4f8a38dc8a31195170e3c292288a631e1c22c452f8b1a2f6a28ec3f90e460f8a263c495113913161fc871b0efd121e28e94c6883b029c01043e38b7e1d1a1d1c3a307c5106e2d284af0b7625fc26e859701c2039428f802087470e8c4d240d38186034c010441788ae407a1d1c5310f9a14c426384170b8a170c2ce8487074619dc4d4891d1342328429744178b5a05f42ce874f083a106c4c68721128e202c42d43a3882e107420d84c5108222a41d1875e9013053c0a48a110b1a05a404281bc8f9b158c47b44878cfe121a298c7cd07c62694263c1db0a5e16742d58751083a106c40488b328f623dc3888530867b0cf440284c68f9b26944d483e30b3a1d3c2d681e10f9a21840ef88cd0b8e25b4ab09439131a140c4d047478ef61dfc35587908dab50bc15c87468b5f058c0b3858c8a63009c4ad452f83c225b2264c70f09910f8e1f1899c8833083419f43e387c625b429784190a6226a43c293f70aea1742297c419133614c44c183ef0a5d13261c08748898f22d4a3d44898c9e1d1220cc489098e1064a1c898c898f131c4664419883212242da85310b46174c3c3898309fe268220cc4c9098e23342449191015e14c425c83d50b5e105c54c8bf728821e1c34891371342106433d892a8993131c244898d28722332263ca410ad6075c47b448987c625b220cc41b082e167c2638841101e14c40bc841d0cee13241d18419123a2fdc2d988dc890f105c20d859f27fa50ba20cc64f0a02105c20c841b098a20fc41e88351116) (ReplayFast.packedGroup 6 0x218a4cdc3f11685243635386ea91230394043811e90e7039454a476580460a5a336c1f5059e19e47ea43a98cf6304a14dc381079628fa011c02307520a6c2e094730536077c2d681db0cda01a43b28987139624342be466d8752008c14d85ad03b626e447786b910e6290c2b1857d15550ea60ed83a903c22a0a1d4c02307e60a6c2e08b42853f0b3c0fa8fd48537077c0ed8023133601a43b28b2f07e60a6c9bb89cb0cda0d9c14f867f079e50bc8da88a7115222443fe87ef07512a5604381229373008c27e850313722a525a1c78924492a3e07392268d531aa4547495b87b60944065895a95ef21540aa42ef805a0bba188d4710622107a4dcc6b910e5266e011896781ce1abc091812110e62ddc23048f586fa4bc236bc79f0dad23be128863310ad21ce07394ea8c67032c319482f81ce1abc92546d7859e508a14dc5bd05351a061c588248847140c2be402380460a5e0ed8a9a84f3485442d4023804601a441781db0eca559c43989c480471dac538802303b655841fa827908461a0455588ef0d220a5c28186770dae290a14bca791492083414b48ef87aa032c9bb8d9906322384554927b14e9108e538802303b609e421145ab8db605e213cd5610e46268413c8aab0d2e2aa433b85030b3616ac53146d7857a2bdc20945ab879a0b0c8e9442387ea237214bc67f056e410a0b0c3e5041a0a5a011c1db1536076c52981db155a16ac0ed8161084601a43b280230da7170496488f4884716ac0ed859b11de140c2118699116622dc45c88a30f3e210c36b85c712ce292c33b92790e7a1b4a4b3c59b0b5623bc28184231172210c2e3816114e2158c22583d523ee032c092899b25863664043803d01c24b6c1b7820712f923be0b081db1551008e2818022905f076c0ef89b882c305843b5c1db14a50ea60fa86ff06060c241d4813d04de02bc6cc476583be26da27dc0d9056e25c2205d42f148505860ed816114e2102c55683ed09f6292c53d824f27c61c4445a88b7100a1fd41ba82b7041a4f8419f44fb87da16ac521942f11421f248e68b0128f61a5c385894f09f61c862dd844b2a4a53ac9618b568cdb077ca5f440ba36a102c5268abd07ba29b2205caab0ea20fac2d683d507e2290c127942f079e22848e6880716020b8434b894f0782102c27dc56309f605e2205c5bb089619b4a7543dd849e0adc0fa88ee853f26f439089b683ab10241e0416194e20f4c0348161211602741db80cb083e259c6cc416194e2076c0b08069019636641ee8069019647dc2c38aad053e05e427e85630b36075214fd5250dbe0e647a041d582a629d20b0c069019636648fb85870b0a0f4c292832d07e246d4205885706ce048412683bb01b227dc0928b43007a1174a92844b25a6055434b86e10dbe0d944a881270e16155424d8161157a2254536416187d616b42cd876b0eca25c445b88b90fea1f4414f81d500be058497f882f1e7e08ac89484bd22d52d9e1ba841896af164406c91e511fd0f76a9b814b024a0484a97806501c20f723b2c5ab17a21d925a5c67f18e92d0e6cc8125113e20a242bc3d50196107ca238d988cdb19b48df9496906320c442b4b3f9d520c52592ca35285e277a344c689293d2b96572906a84f30fd413c4ae5844e440a4d5c6770cf6292a13cc9ab071609e435a94d2951f195437545638ac6157c54749878a0614144e4496b87b625aa4c1c6e1130d132e2cf84ca8a5f00442974177835a05da1d1c0371dad0b4602f83a2858b0b4407782c48bcf4ac42f3431f8d9e260a188c31f062121861c8886095bb168c57049af89224e722fcc0650bf110be304842e8c673bbc12883f307a626ba1d1c63307452b3e6b7949290eb0ddc43a47218e4250ba48ec5bb12392b2633b95d4957f2f24a178adc94ff0ae452446d78cf61b5a538c1e114b525a61e389688dab0f2436a4a6f87b6032c0e4812101c203941b74a5f8126048252dc1db15051b5e15e86d682a716ac0a94a51964a19dc59342dd950229444398a8a85a30b445a182d5157d0b4616482bb15e10b1616e82c505a22b222f3d2db0bcd29061f98251082e407c4c2953085df0944177447d84a211f4a5b496da19641f410f90208ce319c484e90570452380a338c671047e25b24fbc3070b76206c941834d0aa5268e4d1800491d34f2c474421b843651f414049ef848608a4841496ba97a03544b548ed91da31ea4f1c6cd23252536479894c934735d44d149d58c2a0ca2224c6350891273e1f8885885f70bec8f842ef84220bbc1e0447d840e1b7c14042ef85de084c23e49af862609fa4d5c7230a8526a63a98c80934f160c99349a5877604ec2c449a18b7a53f24cec2df27d9198e2f186629337112c9ac499182da2e824c6cba50e222de2409c8131fa240fc11290c4850b56ac1424199a092434c1128fdc832f065c70181992229262e12883d327ba483a442c5df110926162768984930f4b6c76046c7a596260c8c186c72319260e36186cd230925f68ea828283330664786497380fa25ca4bcc59d0b362a824bbd46909550c1e183933327d608546188bcc91db23b464349739652194c4f78db292db089c6ee496b84fe259e4ad804892cb5534a86815492b70a1430c827e8b27164cae283c0929f1654a928008929b15b44a84947890a11e47034945913e48ba228c45103d5)) (q (ReplayFast.packedGroup 6 0x14342828a9e91b7289c94889f8915f033c3458b4f124922b6066812091030f54af445dd811606cc2ee44bb89763f243268f3522e636fa428c78906d121060b195b4823b503418a811c896b169425a480ba97a121e2d28486844b08946e2902704623f0a3fac5b306a91d1e3b387468fa70044006817a8f7737f40c88f08844b1eec112823d1bb51eee84082231c811ede3db87bb047208ec71e47bb9bfa08f488b47b79fd2408c1228dc28ecf1d9c4a38b948ecf11cc23f84811c1511b671494e708da385a3a3c7bb1c4d1d1640d899d09e91c7e046808700411b9630a93428db7570c89140c7818e525236ac6d505b20afc5b746d596820b0c60644ad82fa12b2340c0e7061a0aba2f9c5bb11e6154a14ac8b70fea22d440283e7056e0a522f4c6af0151037e06f8c1c85470a8c1a445458c72519a2a1c543033a061c6d645439bfe06147bb44ff87160b9c4f0865b278218e42a144cb8ca22fb21b8c55d06e1131eaca81ba8977424c8d28fc8896b121c69144ad8aba214220cc5bf01ce1062041c45d0105121e06684af0836237a20cc6b926d10efe9bd836486e31c3c98e8f9e862b0394010425584aa53ca155c1c9027a4fd213bc085004109ce0578a1084a715b449b421d86f61a3a079c37b26c502c62ed848680b7094ca064013954e004c02d93ab01e6168c0588acb02f2168c5658a9f1386142c3278661013601fc71440f38816168c0588acb138a05e494b919100122aac02183d504e62aa410e80f284e72aa4521864f05aa0f3c8e8421d87e63bbc128932481634eac0588a9a82071bfc1e68c1481e727140798a528163168c97c8aa923224a5c54c80b100860f540818d6f043a0fcc7778251159e2bda10ec2d715322ab44e2870f043a46d43958175001619dc53d8a5902be0b247b4421d8b464a5c4b2889f05ae2a6455689c50a0e0f543878eb90b6e173c139857511024b9424986c68207464494b8a99016209dc16b8aad00860f54387810307e63bbc10e81550ebe17a4340831505563fd46478d15046a236a10ec1312b7621549a783bf0d1a177c3938d151ace1b446a9410395324a5c2d19191016209f413b80c10206087420094690b6e168c2e785810aea12d45e4844f0d1a019430684a4843b2a6408185b723224a5c02183d50b46227c0aa8965026604c45a28597078212d41f884070d1a177c306821d038d02c616b8aad00861a442158155016226ac1b88aba816346d43958b3080b7004c02d93ab154d016e5548a9b154e2fdc20c8013154e02c40778691135612b4073805b0245078e4ae84f280b70fcc29283ff0b464a5c9bb81e324c62b2c2ff87d302f20024157927509fe1394769906d22ba016c22444ad9356168c565817909fe290c52985b3152502c65538bf7016112268e787ea81632a6c009841901622a9a1b8c3ef06e102c62d192630aea1a448c880af0b46498c2aa8489252e04f40588873039d02c605888a1114e47343fe8e4b148a226c56f8a6489130f543b18bcd1576292ca3d89ab116622d400587ed0f3a1cac1678651282e09ac3a2874b14d607cc37e83670f6d1066553801308172a6455643df87de0f1a009c01315050f1e3f093a086e3102c9d0401380261ab219dd5090976202a058c59f285e216c51c401395362a9c5fb80b1154e004c2d1926314a61abc0738967055e048c26384f480270cec24483df06e2167c14483fd0b460f1c07281cf0f66106436a8013052228e21e3c5a324c60cec24483710512132c1ec81cf22a621cc2ba8b7708ae1a9c7548123294a019c394891c86e3292c53d83c705721c441b8898f28f50f7e2d18aab07be03940e784ca883312b420c8a3887bf2aac2d19263067612241ef84cb039e21cc2ba8b7702de115c34b891d0e161d9c205c8b31146102a265ca4310ca1b52256c59f07be1d1a244ca4d157a10661c286d486771e049bf93fb06761aac7e795c107f24b0c072853f0f32562ca5186930dc902c655380b115062fdc35642dd9c961c3c2ad88b50f3a1222058caa7155610642f980b1150207744e140b18d5a28f44df82d50162141c1e789ab0b461a44a1782dd23a24f0c45485b70c9e1a5c42081790996498c256856925f2353474184f10b2e1e2c2158545098a148a356c1dd1389106654d8aab154e10643568a570b46510407392630f16050435c84f519b6048a356ca8315562a9c4d5841914860f84a20878b0b3e2b2445687a10d1e0b4c2d188a90f3e1b6c0bc8865039e038c52944198832167c3568a8914920f8433f87472baa29a445483d90fde22bc8a946ad9506167c56488ad07921e841c2927e8be74b844e4457f8b4617ca20cc41914fe2a2220cc2c7057a28f214ac375041a106438f81d305290d061f887830d5a2d5c1a0439f82ea3daa079c59f0cee0e7c079857e97a31c6427b4bcd8e1e2aca3f4c6390fd1095e1d882572965073e1ec9481029616340e74bc989ee13d425b844f06dd038e07186b9290d2e862b494f0972b44d48bd847b1c51260686f8c8d130127568798e77097e442a469c27511a525f64be83bb13a92e0e3af922c96f31c5444a4b758f1211625b9c3d11a712dae12b802096af4bbc04e83b1069e0ab24f5c43f26b10b1616289ea96870e2c3db4a95a21a317a4f6c38113d928fe31f872c93730eec1d8832490c74a543a446d78dae) (q (ReplayFast.packedGroup 6 0x54c27e8b97012215b4225887329e212a429789288a130d1414b826f0b8250e41ea8b750f12447444085ad0a1217043c48581012215b4a818c1a8b0317043c4866103ea518481545098b821e24348826f09b6469c2b681790b0214245d54581977a166c5d1457d81ce4b8a1a2c29704de16043bf9561004e0d143b4857d17be1a1462b457da85e228440091cd0af91da662a83fb98c62f940af83fa868b16b425c8bad285e22848e68345176a1da45be477f8b0212e414b826f0d221dfc38288810fc2317c33f86ff03ea40b23f0c5ad0b3616023bfc58104de16b42cd8baa8b030a5c13794390efe55840138b9b0b02310c622868517b116062c08c3e8eff0a5ca1c826f0efe30f4a1e8c3e8eff50e45cd457d9032392c5f3450d86fe1d2214bc1e115d6078447181e10fc209bc2e0850d147619fc14b857d012215b438289170efe1714464918f23321b8c4bb81248eff245c382856d012226fc8d191a914961b8c0a394ed024a12a4038858c8afb05e45f884fd0b5a15f214bc1e1286a09bc0f0850d0b3a277c5c38bfd052e040c5e18c050b7e1aac1fc877f0e160dfc44a49df83c2143451d85ad0cfe1f8413785c10d221e444ef85c52325277e2e087910cfe108c5c686ff13bd292e2b68091038606f40b5839494771f840f08bf893bf1c148dc459b8b361b5a4dfc6910f220ea438289172371263e3579522875319fc1d443cb879607d4a1d48e58a3a1e3246fc237046a38a2464c6910f2246e245ec1dd1445202633c8c4e8fc3239408ec81107621fec0a38a55019a503408e85f50969140e588850316091dae1fc83648ed32e743f092648b030a5c5eb45598d0a2f5a1fdc8bd17c90d165bd9291175d0a5e2ab836d16f109be011859b04de0a5c61095bc84df008c2cc91e282a31714152408f82a2023c0e1413f91924a42011c2f50b5a076c0f0802304de04fc2078a3d15160fec4c78765150215642118d3f151104fe0f0826f03be008c5008345098e263c2c085250d5604fc7e7956d0dd116060f0826f10110d160ef85ad03c209bc2c08a01131e17043c88345286a2bac600842317f11606137850d83c2300a137c02303b616b40ef85c107a209bc9b289c5236a50e4348876529a215cc0ba850d1486160453c8a9f137e19fc0af8f988b0319e416790c68a1b2aec52586d7154109be2c0802384de07840ed8a8304de263c0f085ad05ea239426389df07de28ec3b580230e1e1da445988b511462014286815f11bd28ee13788e513be294c26385c10f1a263c0f08691068a222c395800b18022bac33c8c0293bf09bc0f08c04904b02fca12802084df076c0ef82f50b822674207882513be2714a1c876529a215cc13781750e564af47ce815f14f628ec53e83c714e520961f9838b104a2dca36bc67b0a061b5c2e34a53969a478a528ca511619131e1c684c6949b16745894a378f1a445251ad32d268a18f42544825904a1e324e6d32d139a4d124fed0f50a5a44221d1c42f243e0e8a4f7d0451bde08c486849e18e72462a188c3f704a20c424efc3ef07ce29f24e6c6470a9d271e073897e9287056c4e346598b7612bc4a141998332196457d81989303437c4c08c8d146e309a4e5c46b22cd25ae128896a939300fca6e49c3aa7a27bcaef90d2930f2784a62495780e64d124a3cb6b2a610a4e865829321c914164c38505138521be24f8660881f008c207894689f30dbc0e4440f94e246d40ed852502ea1494a6885c10ae629d40af87151f3a30c41068f5286371d4c2df84f8852b17c474f4023949a008c14a826f28ea0b5a14ac99d04df076c5524023949a251c20784b900460e444ab826f0972104c011426f8972008c1c883d1029e2844057831b07a212e401183912ade077c034886f0ea20fac14a826f13ad0a560ef89dd052a27f2437c3eb13be053c508824f015e21ba4abc4b900460e442e089c912ad0a569f187110529272625c8581004509be127826f285d21be51a8b250e9e09be1e7867f04dd103e526840f03be3a741c8841314290c6e173816b063516061fa91f88abf048c0908085017d13ee2af8af8882705240a78a11017603142c688f3010a06ea207ca4d081e50e43b2440f8eca16b452683d1128e01a420981db03be484c4db85a50186093c0e68401081e27342dd84af08ae1604384869709f5104e034876503b6077c4e489b70826272a13bc08b04ed105600381c08827484c0578412881f0f443a983f50f0616f420a8b3f081d104e12782bd10de104a137c8a11152201c3f782e129b609ba526c1e110132ff40f085ad131e077c3b283d9029e07246018bf9149a1d9450088090aaa15b40bc84fd0afa2baa526c0cb00d1292612782b7288912d62d289b1019a2c0a219c56d086507c625a89b10eaa253c34381f0937f076c558498f98423a7459744b587b212d21a2c14914222024062858d0ada10dc04281790cc2115c1a244f381c213ca219c44b012225fc25180e501c210ca4a3c76b165516be225856d01222134a7884a9018a2cea263c2e707b2053c50885af098d10ce21980208ed71dac4a3898f28ea26724d5c4fd02a514262ce84130a124e8a4ced1f9076a0e441e89592931f077c4f3495d8aae0b5a4a3c1e116791be637c82f2926f071c79a8dbe924b0b0ca8c48df96ce2f0a445c70f1115143655f8bc08a0b) (ReplayFast.packedGroup 6 0x25a44eb40f381e607740ef40f3852e1a0c0ef829700d22b7437f837b1446282c2ad864f0e9a1e744f3881501e50a5e0ef81e183ba14220efc1e1052e4eac0ef41e180d2077c14b8299140216c417a8917167a2bac06d82bb049e52145fc943f14aa07846024299852e077c03491c517f2167c081868318090a5e0f38509004e008c5af833917c10a56011954283cf008c5ff41df83be079c14a8b61052e01a454c8b6507de2b0c9d091fd11950a5e03491c515320f345b2831b16a90a5659e81df852a079c14c8a9923220fac06d85b100d20a5c0ef8c6116220aec12783c712e230f434b85b72ae9077e0348297232202bc54c81df162a093c37f9584852f2a641e691c5052e318461e831b8dfe0b262cf8c14852f464406091c5252e051c0a680db0b620f34164869906aa1db40ed8bd70ade0e3c14b42c985922a6462091d10c9e2b7461442c58cf219dc5744299852a036c0f3806905ea245c3828299058a3afc85f810d022639ac2f68dee85330f348e28c0117f20b248e8864f15ba2fd214ac9e703ce01a45009191153202bc2d88295238a0f345118a270756275a14ac3cd1446289c1aa8a1483cf008c5af850900460a640f380db00d21e4469d83f50aae0f5417a8525004e15642d29213063630ac05e814707820a542914559804601a429a88a10f921fac5f04557a38a14d445087c90fd6009c2a3c02317c114d6011885b0b3e30ea284c023144101a651281dd180601a49d58368898f1bcc291406996c62894034836903be317a1b4c02318b507864b88697095e2b742db883a83bf2b740edcc1f0d3222dc0bc879f0a1624920a8c023181d04e6011836880d3008c6018c631532316a011c1e100d2008c2d6406994b6008e0ef813903b6131c01385c502a2142403482d70b5216740118a2711b627e4081870f116a22e40af89f1109e1f444cf853523c603644f544c782a204e428481db00d20b5c2d4859d0046155c01385c710be473446d41db83be076c2cd8a24898b039c9a889c7068a49a2177c0e70989076e503850903b5084e1ed91f2815b0f6c05686af04a20fdc42c920104260bbc0f58280856b07bc0a086b90569108624387fa83b7076c545426f82660552011c02314e2008c0f081398a12238a095c7910a8d008e09581390832008a09cc139025601a405bc3d302821ae421080b7121d04e609c81db02a209bc0ef89ba8273076c095956102720544369956703be0544a1e89b6827309441e9875312b2050435c84212ae2233a095c1db0b5e166c03482d70ab204e4ab09567238a131c0ef859d0b5204ac4dd45598b5e0fd4ab085c103be1784284806912ba15648fc89f08bc3142451145c183be142451245af82a216b6ade859ba872008a15ac0b70569160631e836083974bcc8d781ca8afb1c1c983456391e64f14010452f875e3622219c70f0e2a2f2a1efc5e901ce1abc27a94ed11390c0e06688ad00ca0492011c5090eca076c55281db0a1214bc1ef8a630a12076c1818023086514be28481db0272298c1efc3df03b614242978a9f0a12076c55085570ab31bfc4758bd28a5f0f7c29783cd0a12076c18185ad0eca534437f875d1156210ca1b8aa88a5f14240ed8aaa87bf0f7cab0843287bf14243b281db07be2a92011c63300450f7e21981db0a121564477826f07be0c0c5308aa302062a821efc52f14da29ac1ef8a388a5f14240ed83030a5d1566284813903b60c0c531852f955a040c55544c580664d42219c1e103b6142454143238a5e10ca12ac6ab0b7e07b426282550dce195c191452f8022140a284c95f02a114161fb924a862f48941db8316862b016c18a45038a3e253227fc3c9280104fe38b813e89fb1d8c44544fb87a213fa05bd533016d0e9637f83a4898f1414009442387ca29221e2c5550ecd02c62f180b081e70f1407944158ac6308a207d475098d0d4e1ea92ac868b0394a25430392f2004a09cc2f5081d02f609c86f880b702f402d40b98b7623fa05bc3bb06a5000e05c8003016d0a5e2fa91db0041094e4c0817882a3054412981df13ad094e0a8826f15a20a5c1298b132ac2009c58a868515c5094e0a885ad04de2b4414b8b11149a2c4ca1c8691160a140c33b95b91156210c2e3870509f61bfc0488e49110240b432882352751069e12992ac82a3077c14b815104de27c418181a7144a1a1401389f88607054413789f1144650f451241a7aac2289a0a9c4570be5054614b81530aaa09bc181809129da04941a2838f034e4bcc0a843cb882a070a1a2c091082a32fa181cd7f02a5094e1d8857c82a7054c14b956104a60a5c1a2815328720f2c5e988a70ffa0c0a1e5c26f0b5a2eac2118b9a86071bfc1e781f506fe50f41e5830317c60b841c78b3284a70a5c0a99561052e50e42d685e118be1b5c61f4153868a0a5c2849439004e17842d681530b5e094c5e988ab1086171c0bc84fd17a6229c3fe86ff0ab20f2c5ee4253852e0d1428494390b5e054c2f0802704de22046318c3f04a62e644d58be484a723c45ea81f509fa00120d3c06f1469054e2d6829728721784137834507aa009c0a9825b1156210c2e388a1239a220429781a728f62c044c6869709fa094c0bc425ba85e2e6a0d3c02707aa05940b4858d242207242c28583035206ac0d3825b0f2d14be1378bae82a717845df8b811746)))) (q (q (ReplayFast.packedGroup 6 0x2d6220bc02316dd0fee0118b4087db008c62c43c5804630421b5c02318950ce60118c72860b008c591400d801a006469342f39fca3b947f042e385c608dc11e8c7a85c7321c11a8d0c854f1e2c94b878885231d543ab80248503184c32d40ff80d6116a07cc0ff01f109964d9826304ca397a129c4e70a7508962d19480842b024433041d1819e51fa0a9c15302f106fe7cd81d31db103e66f780f91d7d05a688381172131059608990be82a71d1c1e28153172a11dc8a04153890610ea05bc0230e0a1b6a04bc023070a2cda044c2c90fba00a416b83db011209441f980270b26262c06088f314820b2404489551dde009c1ed83f304a21f748e2802905ae15ac2b681b7042a00240e687890782161c04b82f3003254c44c2898e812f178c2f5847c811300a416b8acd05921f748e2802905ae054c1128291011210dc0138663040e025c05b81690139025e01482d7012e0b8c0a38165037902de04482c900520b5c14891c505ba009c0a98663044a540c3ee8437016e05a6314816908ae105c2c28c2b0366094a05bc7dd004e198c10383db26ee0edc1b581c68113008c148822502a60b243ee91c500520b5c1ed80272b5e540c331843d040e570c16e808921160ed41db827f018202dc2b14089837e1f741ed840701120744171814702ca0a9c4d2845105010b8e1ed85890ebe09fa0dfc7dd07b606fc9bb88e7076e23da16ec02310a10a46011822502a60b243ee91c5042a1c14ae1802905ae1c8c2de82c907ea3d0c3a987dd07b60224474801f0a050a1675f8101217d022616e808913310896011815305921f748e2802905ae15b410a80270e0a570c6188663040e18a40e381b9044908560118ca10e0a570c17140ff822203fc6c3415385921f7401482d707b6054c16d8147042a1d7c2c49211122206a49ee8f40842b054c01493cf05ad054e011815305920c1438295c300520b5c2b68339004e1f741ed8215012e0fb41b381b7036207340e485850b320304968875f134a17cc2b182f108aa07ac142829113de03fc6be4291804627cc4f48a2f14620a444fd43ed8046054c16487dd00520b5c2b680970e0a570c19c8027042a0f6c9bb809d076e0dac6df415380460b2438295c300520b5c2b683390fba054a1b6c169036a01ac0e685850ee50dae371828482a7005c01385bb08ae0c1c0a985850b2230ac0db81b5013a35ec27843398fba4714171430580460b243ee91c500520b5c1fa8ca10e0a570c01382e30ada220c0e892fc85c7008c21b80f70cc2461c8a5817908be11dc8b6958f1c810b76229808912050b6e44c83db039a072447e891083a30f6c2c2851f03a2164a164c31b0b4603ce014902505ad02de22b80890eed01a601194c8805300a405b8a0d00d102de01489f503c200a44fa8508805301a405b80f30db201a405b80f307aa4a5c0a3814d232214c401485a30592529c0e58ae70d22136c56e83f30cc2025c3db838f128d0b2603480b701e64a5c77781b725810ad63878bbe820702b435780eb249503ce0148b8703ba27c2014c02900d202dc3829297027a2a642988525004e1cac1fd83cd0dfe03cc37f8be317ce27e416d870f21c103ce171836d060a2062014c0f300520b2403482b512de040c0ee859f142a0dac16589d6856b01a405b857b091103ce60180b701e61bfc2d192631c9622d43ce870f0aaa1432079c029016e01a42bd8c04805303cc15a802906f60b7459c848885bb07744fc40f380520ad421985250e5603ca014c2b505ba00a40ee83e10dfe0dec4fc8a23103241ec40189d711464714adc8a14805302dc15a82dd00d230045e1802910322bac38d880285bb300c164c1dd14490ad616488bd056a0ce4164c0b7056a0fb43c5891718020b2416e8b3502f10b26164943d15e90b261e691c5180a0b245fc43ed980622f41f68c028913077451343ed856a0ce60ee8a2705b225ba15ac2b518020ce405b8069005250f4575433986720ad60ee82b4867302dc60982b500d200a457982d50b461c1448b81cb123d0ad615a833907da275c1f088c314450fb605b82b5067228cc4ee837b07c21a3c40a879d07da1744a3c85550e16218a1f6c0b7056a0ce451989dd05a616e403483f70b46072c54b81f50cc254a4a3385e514323f5219cca07140a50f44e842b5816e01a4014c52507b600a444c890f00320ad205bc0231752008c18d80b70e0a570c292833907aa4d94395829521c2233428440b780460c6c38295c307aa02dcaf483c70a120b3448f40b780d20c6c2928955016e1e221e3c023161d0d5638783ef151907860ee81e681b7044c002406980d207844fa8b2b03c227d4034835513e22a644fa8027175e0fb49d088b916f61f4406d87ea86ab0d540ee81e100d227d45c3435583c227d403489f083c3078414bc02316bd0786011835507d6078462e8a2117c24e8406d848883c3009c034829705ce0e340348297029e0f641aa8b1f03c2008c3c68c1114061c3caab90e48757008c5dc4355804601a419c836906362ea45108be11d3a55bc06d8c3b18b21fac2838677141e1f3a19cc027063707840f3429780460a5c5c542bb80462ea214cce9f14210a5e01181dd13e5077e88686790cee2c12079c78b0e0a245c8de406983be077403481df01e60dec37f83cd144e3054725859f117628543d091c513ce) (ReplayFast.packedGroup 6 0xe242b14157925e23541148914828346d40ab814107560ce42f0943907aa23bcaf486910d320a7c281433982ae05041a0833912620e3c28391b507560f5447795e90a0607d41df89670b510efe1f7836702b61c3c5f68fdb1e9608ac1a68fc482af05040ab8c5f07e627fc25542b5856a2eca0abc931071e055ca1c801282af25240a0893102ae46d4477829b06ce207c1df836b03ea0bba1b5cbbf06d62eca1dfcb2706d62c6a0abc93102820e3c8da81570613194435e866106122e5c040943911de4a5c34884db113e20a471e430987aa23bcaf48a97162509fe86686c1219d096e4e191a503bf09fcaa9821f0d41055e26280128283050422c8787126225241c78367236a23bc8c89439054e1a440628013027a055c5d58c3d079a1bfc2cf885b114e1ff43ce8309221a1c1496990d71f4e06249da4157a87223bc0a084590f0e077c0ab86ff079a050422c8787126250e4477869106ce46d43ad88a70f3a4b042aa87050e9a435c368918e82af0504a1c84590f0e24c4477869112920a9c8da84db0016055c45091cd04b62b6c32882cf219a4b04437935084b71c3c2d191b516021a5c0738123055e17fc5658ba682af039c8da814108b224c447794390f0e136c348800b12920a8c38783bf054e04f41c780130b461024091807b02ae0abc2ff8acb04b62b4a1dfc5550e6623443ad85b5079e2b4a151cba5285e2b6a0abc69706ce2c0445a87c7034a055c0e983bf19660a8a262c0e7098a4b1c8f5935111c62bf21b5c3ef09950a6e10092f3007e0492133c87f0131050622c82670d7a05043c44267a36a099c5d588ef2872220437f86db0d321a44382902c84cf24c41c791b506d6074c47794391102004c36b8705078e099c0ad89670ab1099e00981f51d5a06140bf8dc5053617e43fe82672b910dae498838f236a0dac06c943900261f2c49c86d70e0a12b42b98f9a92730e3ca1c801311de46d4440834d055e1b84256857310251f2e498838f12cd0dae498840926ca46d449c88ef287222041b586d71296267c3e588a3128e1624a468488928f251c0fa857a92971c147a44947a86222843e4899e86d71454182836b0dfe07d433f8f490dca3d1249cc34d0bd109961328e648cdb08cc11b90ea8a1b158c28385f30cda1432498c3f726ed24a62d084af1615249649289291faa09048114929847608cc8664925a12a445c11b8fe8923f1b7c34843bf87ee0efa0a8c1d902a1244607782c8920718ec5a948ff9d464c7a47ed2c325f1119687490f508ca37da47bc579082a4442343c6871272041a46bc7510e9e0ce213fc8d7209102de3c680b683f70f5c13f8282818f0f5c06381fb04ff25f413f437986f2158a15ec2bd0dfe435a118c23120c6088c8014231847a08c47db44b5890611a471a448580a23a6447b448388da120423f84671c3512062418481139509c613884b488db11b4a73848508de456a47bc46b0a2123c60ec8916917f0e7447a88be91d72b2c9c6452b8a5643fa35bc4990cc1117e252845e88e321fc45f445f82f2117c23889e50d6d113e22b844f0ae923a68769105097e39ca473c53b2791238e03584952729236e61c8bd70e2e310223bc0f72341117e23888db08ee117c70d48db9c1611ac89448cf87c20fac1fd48cd8b0e3942464c5a12b365062461c1d9002522de0ec8c5f07da22b45548bf71756047445b48bd846e40b245bc3e11622077c16591e6915b27d461080129157147c0aa489995960022445c2d9059e11f2163c88b08fa0b1c2f648958f121efa445c2bd05a60fea27ed0db1af2434a219c4fd0866302a441d0dd0d9e4652431c7bf2775217ea2f8930879704641e548598dfe2b42429c1d70025214629d85229087529c44680710c5d13262ae84c890771684a16483994a2202641c867b101120e65a58c4c89571e1c9774321877a00b419041538956054a40cc7110b5d205677f81911bd5200e18c81ca8f771eec0ce81931b291ede1c287b690030e143ff83670b3a025c1ba85c70ebf0b9c014814f07b2565c50891e305ae264458f85850b0605ac3af855300d606ea3ffc17d0c9d1f861ec8d228f9f184430b86ec8f6f0dd42e34797a6424e54389477f8f221a3c05b47779d664c1a21dc3fb041a171a18fc31f0d8e1b2436891aa882f105c33b843a8ee73ef41148dc08edb3e8c0e98ede8ed3196c3ea95468ecf3aac37347658dce4ad4376475780121a52239c47302f11d1e1d795208bbb06b42ee471b87c21be61e493fe8dab021410c44d7819e1a2c26f435d893a0d7223cc47709ad10b623c842d10a6159a011c0230da9004e01180128de7008c41c422f804608ba07bc02301ed1b6e0118bb68db3008c55746d78046570a369c02329851a660118c468d1f008cacf4685804629da327c0232ab118ce01187fe8beb008c5f445f38046291a2f6c023158d17960118b708a23008c28845e1804631ba2b3c0230acd146601185188a2f008c28b45d1804631422e3c023178d17160118c3a8b83008c55345af804631722d6c023162d16a60118c648b3b008c543459b80462fea2c9c023129516260118ad48af7008c5cf45638046299a2acc0231761155e0118b8a8a2b008c5dd450f80462ae2286c0231569141e0118ab68a07008c590448980462c2223ec02315dd114e011851488a3008c287443b8046)) (q (ReplayFast.packedGroup 6 0x1b5c23990708493246c28f87830e52191480f420da0b6429410f8ff882c30374284895f01ba1424048816101ce06b441780f70cc21e443b6416181ba1424048836700f6083460185c708fa0fec21d83cb049e0adca3082490fc61fc421181610d2e03648e683e50e9e500c40383c505c216fc38984f7096e0bba106c0dd0a1202441b3807b052e151c0ae820d07c20da41e48405102e1f94a30824881bb037407784f881bb037416682b3078d03761c882b3035a06cc6cc93f30e0a1b5c98480dd1d7d13e6488850888bb117428844db88ba159a26cc45d0a31121622e851688f7117493b444788ba111a222c45d0889110622e844088871174221445188ba11420bcc47b02f101fe03f817888ff14040bc44798aca05e223ac50b02f111be2ad817888d711bc0bc446788ce05e2231c46302f111a623f8178800311a4000440b88d61212006c3db0019095e128825684d718d413544078b761a1a1f3c4750fb50bfe20782fe87a73fac42f438b87b213e21b9c03108f10cfe0be88f485e30bc4a8342818c7a0a02109c0cb042502c62f880b086430ecc190433b8b3e0cea19ec1af16910a46148891285ab0a441b9426b80c61f7c107420b8f0217da0f9c17f03263dc20edc5a3131200f48ef41a5a38a004a0aec2cb057e17b20a8c1510a0d04fe84790950d96424a052c25107a60fcc1e0407982fa029403c82d6814b5104a1c85a323ee2a64196872b02fa05d494b87870d2205643888377067a51ec0058f7b116a136c40283191ed20cfc10f8f4a80f3057c0eb815b0e2e1494196817515321cac66683e7252e04f42d183d523224a447d788b511721f1c402884f0f3a1f443f580d90aba0ddc0ae8a1d10ea069409f8f7b05c210fc03d820b080e0f0403c9295014a10020afc67d0d7a076c205832d2322004c06685a315324b1c2aa81f315960b5c0ba872b252222d442787170b66057c666851b125107ce25792c7238a464406692970086168c1ea8a99001224a40998575111a136442180eb18924b6c475942c83b7102c33e80132322033494b80430b464b1c25781f300120e2c4de857503b6136432c8a4e83e729d48c88013019a168c56582d7081619f48e280af07aa27145558a4305aa0f3c33c8e4b11661fb4451826b11961d6c0f98a630dfa2d0a33ed3ab1551190e0f0839126ee0f64508814f03c20e44af2431f8246142213fc31f0d8e190c13f45d78bae23aa321c6c70d8a1b2c86a460188be13b437545e58c761786129845a870f0e1c4f6433582f223d41ce809b0669177620190d284cf019c13345c38022006404c45518aa2152a2d8c6490c7a117a2abc33502f1131e3cd8253098d143645b8c0089971304a7144c5902a13143608de503223be2262cded03223c0209dc797027512d63cd84ab8cc2117a18ac91d0aa6147c18a44a98c2e4a12241c95f0a11000622886f3108e00043004481836a0c9c36b435d86ba10f4236c0cd0249119678581911c010e0e37f8bae853f1e1c14f433588ca0cd46f9846b21cd0206040817886f30e0c1bc859c855b12a4156817888b323a473784bd1ce10d562d883548843198c314438b80124b1c2ba85b507e20f5442e92970b4a12bc494869509b222ac446838b13a5105e40883b308410f36499904887070e0c1be855686db1b448d8417782ee39821a6d3470a9105de0bb86490c8e190c51443178dce0fb20bbc69f02ed01ce0398e670fce1de43fc41778f8a2a4425481790f8a0d3422e817705590bae20b85e48567257c3ee831707a60224014814f1422478c013839105ae03042c3814911e6008443081bb06da019458f82eb25760aca18bc3172bce02220d3c1a717550f2e1e483cf08f90efe40c854684d340a41218dc683ef0f3c0fb867d04d10d061c08baa86130ffc16442ff871a1d7a17bcefd0d963bfa177c0850bb90ab62368483090212d470c42a38016220c36186c121810a7e1f9809d10c505060c28d94813b02742e18140849b178c47c41a78dfe317a0a0c1a707e602740a0870b0a6250e49bb88ef06ce0a8c12682ad28f61bfc14f88b4855b1bfc41c926f114e0a7e3ce90bc849b0a8c477809d07aa46d4af494390a62069c156824d0d222c9c404829e855b0a8c0139439002602742d183f326ee46d45658308849b0504385947b116a1e7445983ef0ea2050404e83d507e648949bb834f055a09341b388ef236a57a40d3870b25820bbc17b85550f260bfc3a442f787e64ddc1b388ef013a0f548da95e9034e050438592c105de155417b8748855b0fcc15689cf10f90a8e04e83f326ee0d9c0139439002614c40d381410e1630f462f83cd0dfe167c3ae88a1114e47343ce87490aaa1574a3d88d10b6a31aa0d3d1b5034e2eac1f9809d054650e4013937711de168c54c869109b6004c1b38ad90ca20b3c1b590cd15961982151c09d153246d40d38bab07e602740a0870b2872009c9bb88ef0d22136c009836706a219441a083bf15b60a8c16788a71ec61e740c4874a877f53e40a043418e1622d43ce874b0aaa4b0212cc29104b1096e2b7884d01220f2c091409d813a069e0a083f326ee0d3c2f440a98b1250bc2bd409d933602a404e8341015205044aa8723236a0d3c96c825b1e6a066433093830c1a127c28684ad12d902a60a0876f034e0d3c05441a782821dbc0d3433986fe) (q (ReplayFast.packedGroup 6 0x36e07e80511f9601ec06d8fc9087e00747e882ad0c221d0490d8fd881b73f7407e80511f96015c1228fd901b603bc36b83910f1a1e443b786bd1fae00143168447063b4a4c24240db81b61422122c61b243503f602b817d003a3f447ed835710661cec39987ab1f923f6400280fd020304040898508820303bc0418705005e0c7477540fd80a23f2c7ed801d1fa21cdc7e980050a4e0d5c3998fd90c1e20b4424843f01fa0b5c077884d008e10f425c845c81fb16d41a64051803a10fc03d8427094500762058fd30ca217b46da8245090200142058fd3003a3a6c07e8051045e3f342468fcb00620404242884b0f561a7c79b8185010504062058b28803b00740808fcc803b102c7e985ed16520b7c12294af0c4636d4240801d0ade001402b8109097211140098567105904062f6840b165236d41228481003a15bc0028fd3091a1a7c7e58f370062040425c9267016611422fbc5f91cb917b62058fd3090212547e68627003a15a4019849b1f9615bc00285f91cba12fc452881d24ea182c16f85ec848b120400e85690ade00142058fd3048a126c24a80331f963f340e385f905be397444784bf000109167e4840b1fa609146da4109911e1bca080c1850025007624081011f9a12546da800508163f4c46a8b29048a3f2400e8e9b01fa0c7a00ed32d069e206c1fb800505be007444783ed0dd610241f1878c820304247e58005081610fc22f8101006617dc72e85f9023206e40da8fc910020acc9f993088bef102c7e984bf0bee0b7c305c88f000117de2058fd3114a207493a8627090217b67d8806308890406084840b087e117c7e98fcb000a17b474d810101de17dc447822e8203040428445f78212102c21f845f0a4a3f2c0028fd30bda3a6c02e92231cba286c4168849090203bc117845d0d9612e47ee8fd50196247a2f6c4810ada14942058fd30c4e17e472e88a5103a0c5e93a84408213120424d848d1f9a102c7e98317021217b420582df165117b66da80051d3603f4284822f023e1b2ca348fd48213120424d8db5091a3f3402b840b1fa6189c2928447105a2124002888f07da1b9c24294690212397218bc5730902126c6da848d1f9a015c2058fd30c4e00140be856d062e06dc7758113005e17b218bc0051fa63f2439c873f1fba3f6c7ec836310d6223c18b458b913a0d82240c40b1fa612046da944d000912062058fd3000a51b44808fcb1f9a4c4c66d8fd90e623f6a205c40b1b6a127c2408fcd000a4bec3518fca881700142058e5d021212047e6944f09323f2c25f858b0bee196c31094570bf74a4c22e45f789023f34a27840b1cba042424c8fcb097e00c42fe847b0b5716ac4104567909201f4242440b89023f34a2785670ade162c24c8fcb022617dc0c2819d03223cdc7e48eeb0f8a001c7d88e9b0c6a102c25e8fd50c1a1da22fbc031289e015c04180130f4e12e42d5c84908b9159e2408fcd289e12647e5803100ae01ec08985090246159c2d585ed81061e543d1458b89023f34a2784991f96044c2c545ab8c5a18d47eb82df1f61162e35e83730b163f5431686dc841f1f5c107458b8d7a513c242929328ad120624984811b6a162c00244818902235403584930b5617942e58fdc8b571204817806b092615ac9aa4481800a124c2408db50b17144c4638fca8903124c31d8579260e06e42408fd88acf36d409181250322061477580071e6d15963c88fdc8ab751d446142ab87b602248fb80cb0b320aaa2a8c56f11a114ae305852b21ee14b4889452b8a5214aa270d461231512c62588e9f09c1027e771809f28ba486228dc5a300524ee416b451980d613d20f4c67b0b5504b609681e884e7336423e83fb049e09ca150ce450a26513c8a7916f1dc64cb4150451787da19e423e81d90be514460ec81e684e711f42cd867f04e61d82177c84908a106ce1e582ef03664a5a285ca3f0ef9141e3c08b348a03245c0ee929489e713cc280913b28b645fa280c46725f64512279d169225a11cc8b044239202118c89d44218b6e13ca1f2d39501c2493a177c3cb059206cc2d181cd075e26240dc80bb268e0bba1e5c0a7071e0f2c048831a8797029c1c780dd06350f26126862881bb029c1c7838d01ba23942fd806903ce058616583c681bb0f24053838d0372518438286d7233e40bc3519169228a4bec8bf40a783720374284809102c20acc1c88f35014e1c1436b94610792467c48c81be879311bc2e84249a162418c10f9002814f0374284824904ee029c98a42e18e0a1b5c4c98935136906fe80e9079043e4322053c0dd0a12092413b81b9010a06b44e6816107220acc79a8091023202fc0538feb079219841f283cb0a9e0b8431d858b2856558438993070dae260c8cc8473037d0f960dc80dd0a1202440b082b307223cd404281ad139a092405f8feb07920f2c0dc80dd0a1202440b082b307223cd404281ad139a092405f8feb0792153c31d93070dae3fec854821f20b90f2e33086292ac2198a1e4c813134611a4239820c849303742848161012206b40d98b910a3e0ebc1da8411049219843c1842105c1092628f824905c316ec4b0424981ba14240d981ad172206e404289cd076a05841c883af0822246c95d82b31e6a204c048824907da03dc3c482e1134609fc239861704190b8628f85bd1026246c3818551041a) (ReplayFast.packedGroup 6 0x46d420a85790a3a1e34007866108ed003e2d181e3236a0d6417f84150af20b9c28e81e70f1a432c007834b0e4a1c741a780170bd2057200bc0cb0d120a42007c3590b4a168c0f191b505fe15e41b383d90b0616142a6816f02da1634007801712410d662d191b50a3a168c8da82ff0c9e10542bc8a3683c716942d182ff00a3004c0eb8508802f14743c682e70b7610542bc9115002e4acc2a44017a302432c22a80172816014471d802309da144c47f9146802f01044e49147260e51b48d0400f881e16ec0078017017612dc07081e300a10d5e0ae83fb056e11f2108c3f701ce17a43578c1d0422570420043518d221a6486d434d87ea47ea1a3d10321d2118c87a431d83ea0adc25d430d8dfe298a17cd0ad216a51546f842ef9c6651548b242c18f061efa143c15f0b81091e03885e4848b1684091812500da02fc2db84af2b9d055e0ab87750aed08b61168a2325c2057c1f6422d87da057c45b8a8883bb1b3c1b641c384a20fdc8f48af682f70adc0bd41bda46a276c942812483070b3c0bdc1f5006105de08a86cf06e5047e31686c901f9045e16681d703ba244451e411385f23c92088c1ef125218bc290830c8213044c488810907e647e408b811126ee1b5c38280a71c5d0426013891082032444080811702220424089c2c1052d04261ea83f3255a47e40dc86d70e0a38ba080c0ef0ad600a601482d681e3384c97d8e2281b744f48b194551c61020e71092fb1c5d015666d858a80a71c543878bf280a303c408f8508806300747e880db1b6a05ec017c03101b636d400e8fd1033e00ba018c0db1b6a007402980551e6e3ec401881771f9100c606d8db500aa3ec402b8fcd0c92014c79b801d1fa21d0439d8fd924a23f6a017c0db1b6a00747e881091fa6060c7ed873b0e663f247ec8031005e3f2c24780051f9a0d5c41987ab020100c60848fd300a23f342478fcb005f001406d8db5006200747e8802f0226136c3d4808280a300747e881831fb61ccc7ec8fdd02123f4c06d8db5087e0144009938b0c5d060e06d8db503063f340288013097204247e9802f037a18449c180050d7a110c177882c837b036c00e84a2830704247e9802f01b636d400e8fd1091e3f2c0c18fd92696208c31284da830704243fb8fd28213036c00e8fd10c9a1d0c39b8fc91fb6070c00e8fd10e6e3f6c39e8fd90c9a036c12284a681fb0c7422240db821200747e880fd037a036c0c1849d1fa600747e8873d0e6e3f641a38fda837b042400e8fd103423f22084c0db030612747e9801d1fa217640de8f3701b6060c2488fcd093a3f4c002801d1fa206cc0bb80131f6212e403181090e7a3f747ec87371fb60d4496a41bd81b6060c2488fcd093a3f4c0208005003a3f44030873d1fb21cdc7ed886b25723f5425c86cb0de5060e00e8fd101b606f424b8fd30e7a3f6439b8fdb0e863f240178fcb050e3cdc0c193791dd5060e0c1842c837b3f2c017800501b600747e88fcd094206f4220882b242e08b47ec873308523f6c7ee85451fa908b67e6801d01b612840de802f088220b44248fcb0c1e08b47e481b3048e1af4a314247800a036c2288485097e17dc44b422d8c1e00747e8873b24363f6a0dec01d1fa218c431686351fb63f5c7d890111f921d047ec938b1fb903f60ca8eea81b700747e880db1f9a119c00240db800a00747e8847308d23f2c7e08fd2805f149400e8fd108de15740178fd31fba08b439b873d0e863f6c7ec8fc901b606cc6de8fb106c6004c25c8005006603f47e68063021103f624885f9246d036e00e802f1fa23f4c39b8fdb0aba06f42e0402f803a3f442ae846f005e091c2e08091005100be00e8fd108de14941a6802f01fa3cdc2948fcd092e36d406d835881fb00747e880fd1b6a06b41accfc90e821fdc7ec402f869a00747e8855d08de3f6c92a85270e761ccc79b8fcd1f923f640d484970c761f147758db5000a3ec4017811300aa020c3d38849090a1af4926434d803a3f442ae92c70025091e00e8fd10aba17041168db5003a3f442ae846f00a23f342478fcb000a00c41238fdb24aa1cec79b8fc91fba05dc7d8811300aa020c28487a70246212427684eb090a1af42714247803a08b46da852501fa036c0e0422d803a3f442928fd30e6e1cf43a18fdb1fb23f246de8b2883871ef459441bd803a3f447e985250e7a1d0c7ec8fc91b7a06cc59440db80a23f3400e8fd101b63f2c247817ba406001206dc0fd1e6e014c0288fcd0c7605f400e8fd102f200c40bd80051fb2044c06d934a82f748e41c6872e81fb01447e6824701fa01447e6926b1f9600c4002824702fa00747e8817b0226020c3d287a7242e21249a58485270a3f62028c01d1fa20144235417b825e013c02a8fb106b205ea07ec0511f9a123c7e58031000a18ec03d817d003a3f440e1811324921f147ec8fb12696015406dc8270f56020a028c07b02fa00747e8805700a23f2c07e81bd0a4a14a479b87e71f622ca411686110c723f2400280db27060d449248eeb0e563f640178507022614241b4808329da04943d280a300da011c91f8021024e51420dec0fd00ae05f400281bd0fce3ec411686351f92111c06d88331dd61eac0178113010506f603d801d038206f406dc0fd00a23f2c00e8fd1009606a41a38f371fb214a406d873d1fa618442eb835d05ad))))) (q (q (q (ReplayFast.packedGroup 6 0x58619f870503b2056c48b8f7882bb2ab40ec8c0481eb058405d8029040102ee0b0956103da06a40d683e307f208142df80f502ba0e1410883b51422478c95595970b1a161405d935c842315cc12a839b212106b635582110dce1fdc13985bf2a5207b40d4956102c20f6439683bb130e06b4ac5882f05320e6a0d6c1a92ac2103c0d6421183da06a435585bf02c20f6415c93d7042219ac12e949727490ae6ac594a30d2612bc80785a5066109ce0f685bf02c20fe43b8958b2946542ca0d86930c7212bc2d282d4840b55840f341a983da0584ab0820103520f7c0f383c70e0a1b5c15d837b052e0ae484c4201aac206b628885c08353037436b81ed02c21c1409280c504021aac1ef87451331037604880dc8177478c2cc85870b06284405d83d903521fec0d881ad02c21f4c091806d120a08142ef86ab09e2116c32b815328d21d92102c1ed06d2058410283290dfa3acc91c80f5119e0d5c13942c18ca64eda155d4690c0107b6650816112be09542b981ed02ea1b64327839b1ee5095625685c083db032c0b0895f0ae6095437881ed07a6105443c85c482c30da4155816100a2079c1f08161062e05841ec8811118605841ec881105560b048f18599078e171433f82cb0df10c5e1ec88110ab50b061b384130c9d0aae0b083f505810586ab094fb072a0c5c2e0868f03ce0aec2a387050dae42641558160862f1b5c38281d70ffe05f4a7d839711ee441c29286bd0d56112c242912121fa2114316831688f302fc092437789b202cc23d40798a1227d400993ab1446120403c91b513f101e62d985a306ee1c4403c9265159622d423c95d72b6112062848a99144d11fe02889f5002611fc0ec8a0088ff01444fa885280a314240288643056613e2028c0510a123a7423bc1d70b8111d62b181f50be509e63dd8dfd000e06147ba414d829a09e2237cdf303223c0a224c39d08b910b62169091033e377a216c19d0342379a212c425033a064c6c544259bbe064477a43e58b424dc21eed149084a460a1d8c6e704fe0fb21d2c88b07d90d761ae83a522d64bec8c143a5a8da118c8ae435da29244ac480913686a711d423f8c3c83e73dc4009818503e637dc782806b0f610af615e8e2c85a70b4c6e9428985124282177c2ef227d0c766f38e370d8638e2031c063089109e613c913685a74164a2a9060857b10b489c42ad89ca15d2144cde528aa42ba13cd15d28aa38aa124cf93030a38aa106c4790dfe09e20f4c3ef17d905360a692fb289e38320a6d12b0a2638720a5c20d25f6092209ec5a30276052c00d86bd027a47dc348814d05121c140f48b6d163a2ed440482bd18d907a609d8289029a006c0a585a323ee07a45838ad316361ac45624289a58227d423b842883d304ec0a685a323ee006c0a581e91102060a0f4cbb3173a2cb41e787f4829b4b042d18c2b26a20d4c04e81b50aea21cc214839882970534a1c8c031842006c2d191f7090104ee00d86bd027a15fa00dc14d0276006c0be813d0b4647dc0a581e90e562ff43c3829f02ea3dac7d78871056e21a20f4c1e9029a0ab20a5c5a303d2520492b80bb029610a40a6813b00360a24156d1b517f90a260be828925321e1c2ea83190aea1c7c091806f03bd0a260ac8bc483d304ec00d817d27560e740a6801b027607a414493ab1712168c8fb8aed07020c7210ec1191d8907a600d817d027605345fe829f16b905360ec801a8277168c8fb8b19027a31ac00d81d9181250e403c8c3d17c646d404e8bab16d20f74634401b954a006c09e85a328824aac3c582a70d66484200dcc55115a168c8fb813b028e053444d87050036033405d86b304ee048c0f480710ade128c156861106b904ee2d181cd075e262405d88ad11361c1410e811904ee024404292c1035e04ea12dc3b1075a544c158887d108108763fd85a323ee2b840f4c123002e020c03884ed1206116a00dc147024a2134090806504ee06d41f2801b002e13ca09ec46f153216e42d191f7027a300c58d83e105a6096c62181d9115a004c5d9821d102e1e7c2a881e884b704f454c8c030b7203343fd9419024a06d40ec8ab2827b2a642dc85a323ee096c06687fb18425064092813d036a12041d281d914890e9633c82d303b20e94532448195da50f45c4425b9532168c8fb848104b62bb2240c4810b4647dc34186910b4647dc406889b0e0a0b6486b425ba87a168c8fb880d153212045c48ad3173a0b4c6ad859f07c222a437c879f06ce20d412d81e8890310a44fa85b911a211de439857488df1a0c629445988b2380c885944f289a4404463911a88d751342284467a2aa130489f445d88ce1174289946d1bf5119e8748df728b2440a22ecdf3289a43aa22cce0321e6144c885445180f6117c2a0818508873e442898f82888306147d0442da8aa144c8af44298b46073a205d4551f110fee1fd92fb289e38521fdce250a2644c2041c08322c238bca2a913a875351b4a2c8e2e83c73b4c0e981e286db460c2898e3c86c751b4a2c8e2a86b3144c9019142869756341938eb30cbd0bfe03880e1028e0082041c083225a513c70840838a26020a029c05311610b9e47484cb08b10b1660182c505ce2bc20a0c141032205fc6d5414182823ba2173c679075230f2148c50b0ef5078e8be915d00ea3e4a00bcfeb1e760492007c5a305fe) (ReplayFast.packedGroup 6 0x3ce04083ed058603d40798dd9043e370c30987d51c8e1b2471540f381ea020402885090d32084c04082ea8057023c04083ed047e08d411480f300561b0c36780050102184c3ea906e805703d4040908720a63efc3c8802b1de6064400982b307224692079c08f045208d404083ed00a2142405d8125054a033c36780f71f7d023e04080510a12023c0ef8791287203ca07bc0812afd03ce07a80510a12023c018812501ee088c079904281ef03d40798dea81eb0204442936681e70204028850901961a6206cc2210472372a047c0810cc20144284861301761f5432d88850c7218ec0478125296256a406c86710f120d343c840d980a2142404083ed054600ac2628013036215b4159838d04ba0f347b590b50a5a17d2047c0510102184c32d85090cc202ec44287d501b2004c07991a51fee1a6404790db07221e4206cc08107da10b406c802b063a06546c540f38102184c32d863b0c72014428480bb110a0fb415987910b8a19c4149802b01e619dc86d40f385b616a206cc42d033e06440158efa8177049406794b0816f071cad68dbe815f370c1148fbe8103014428480bb010102a6955855f01c22092040c08100c6014428494390b8a02a404083690b5e02bc2a3815900a21424a17940311721f444cf80d91a620f1a054c08100c6014428494390026020403180b705660144284943906d202a4057c8a1239a02ba054c535015102de159899c815f02042d783bf28f5020604091b5010201442849439016e03d4040810901e6014492d8509013a0a5c1f583f107aa4894af486df0dc603dc45088a9239a1fbc0578305274216b45bb821905c102be028850907aa57a43398297079e2704057812521460b82079c0510a12027414b83d52bd203ca084c0f500a20204284809d052e0fac46b80b7065a0f54a1c80272bd2004c07980f7114222a48e687ef021214542c985890af616cc580947b079e093c15b867f0c561a6c386880703ee09b485d883f025a0cea084c0f7114247343e480f307d605ec18284890b662c049d0947b0b3e1a5c2d6870b0762253c3268721040103de07980a9291a05ec24440f3875605ec28140b780a2142405d80b7018f01445378508816f16bc07980510a1202041f891fb013a0a5c1f580510a1222bc36b8339052e16cc8fb80cb0b0a160c6cc8125001a00f4969882900a2004c28483710ba225442258555151a1c2c18a408183ce0144284808112be03d405b808107fe018c3c6830505960144284840f00d1020605b80f5010102de06383ff00a21d8c3c68509016e03741ff80510f1a14241e5809128c2177488d40dd8dda048c1558124816f0ffc3b180c701ba01442848063081e02da06ec0510a12257c031840f0f1a04940628a1300d21b5c3828e4f046a40d2063c1d90b8102060ec850e80c71e340288509010220bca808063028e03743428109213a41241c9843b03e2230a040c06301ba1a1402885090f1e06cc1d28d170212427420d82710725018e06e80510a1204341f6878f00c6167400982d91a2e202c0844063821a1e3c1f680dd0d0a1b4c1b48063213a0b640f3406380a214241c9806301ce256c109896b10ee492a031c0510a12032c02d825f0d0a008c0848e6d0a4a0c1c824843b01ee000c3d6927500c642d4225845704e202041b780c7013237c2086c0510a12032c09280510a121e3406586f101ba1a142e2839b13aa1f3c95141098db20e7a07bc59f09fe0fb206ec149021a01443c6850912be06cc3db83a50212430c84e866101ee03741504149821a01443c6850912be20bc3db8307028e430c84e839501ba05240b0834508f105863db878d06d205842e281df1386167ca58871b098239b20b0c3690b8e0f142cd8a9d08f90436028878d0a12257c14a872b21ca04340a3c0510a1220bc1ab410d852a0144284878d0e5643944af83a4821325fc070832281f35264354951081e7014424140c3a77a029e02081ac80ff206c5a384f480df2824ad386ec80cb4bec6d1405183c203bc1ea806f00a211dc084807f0dae1c1495682851bde42fc032810d25a239aa03fc1e100de04241c786d70e0a029c6f7405181de014203dc1611b4d01be077806f005201ea037c06f00fe15b403dc0f300fa1702037c06f01e601ec077807d059a004c8e285f327e616941f880ef041a4ddc40181a880df0f542dd80f90b4a4fcc42e84af00de030c384845708aa0bf4446922f11561a544d4854d0eaa1ca2061c0f9028e03e490980c327e60f5442e8015095e16942dd901f0b1e165a0a3c06f07aa21749f980f301de014445540f981f201f400940f981e6042415986430dae1c140b2406fa426030c1ea885d27e647142d280f300f63a740a388f3111a070440186d70e0a03e4037899881e703bc2d1807d01e6057a177c19f13290b36014838f110d0aee2fd84448573168425785b7068a2b2c3ab80be853324fc1a98a2283671e3c1d28350816f06cc04b80b684e70c6c12ec79101761e32108c65f0c521602106d1b5063508161fd82ee84030e0410641ed9c4a45941fd944d22de4ef40d6c047024905ae0b592d2811327d404441a988ea0b340184161830e37e200dc5690ade004c0b0815d0d7a006a0b0c56f050e1ab4541415da87e15bc2928555184250e43fd830325ba0e740ae816115062aac432830d06a9)) (q (ReplayFast.packedGroup 6 0x23c40b440c78e0a05d494a89431ef102ee00685a3016200345fb8089004600541cb87b301020f6c12887050012471410d845d253a0abc00685a30aea1404129808281634be40064097a8820032040c00d17ee02241ed85a31126073203dcf811f12118c7c84063a582003202dc00d07b64f92011c00d07b6168c01181cc80a30d4c14c8a14809f013c177807a809f0684013402ba45a0032011c00d004603449164023801a2fdc04492d3001a00545fb8089073a0fdc1ed8022804f0bbc887402386b60ef40e14015801a0f6c128929723220fcc4aa80c101a2009c4e7802b2b7e328c00a84e9004621f41b282ed03dd00ae006853107b647141288027118246440688eef17ee02240af92971d5e0d249828ccb03ae4a52013c00d1dde2fdc0448398804700345fb80890b4616d446c88990b2d003600680270046020416e40278a22013a006c02707f2008c015804f02fa014428480cb00b602749bb8d99052e215c00693790776018c39189a124661dac5c9816a80c7008c36b804f02fa02041f68573095a0b0c864405b804e008c027817d01021e4409587050dae15cc25691a8804f008c027817d0102009c1cb877e804f00ac1fa91fb0046013c0be83988047013c0be808100c6025c01180f5004e025c031804f02fa020409580d8804f016c02885090056032c04b808100c6008c01383ed0f1e434c44895d680b70144284802b0196016c1c54097816201442848097010222541db802b07ae032c0e48319083d02c605d802a812f00ac02885090196031c027817d00a214248da9303012e016c0158081016207ec00a922f00ce046a058c02b01020fd406391b50176013c0be81750b7a4c0c3df83d703fa3cc418580b129c200942ed86b509c5031e02885090056032c028850907ea00ac03183d7009e46d405d81c923ee0c642c18f43018e05642a340c7804e02041f693b7018e0b0c14b40c7804e051204bc02b00a21424067805b0fc209c4448836e80b700ac028805b0a11018e01580510a12505404b831100c5025e01580510a12505404b40a1846e3d8a034c17f1e4500ae04080510a1200ac33989b10d3100ae013808107da01a43c4802b0d2234d2015c05100561424073812100a20334284409787e6020444a406980560144284802701021ae420c8691076100ae015808100a21424a1c8699004e1a441e38069219a19441f6406981020b3c1f6404f8b820144284811d00a214244af80810d221a6402788fb01020e94027c0510a1250e40098081009e47e40a783f5054e579a027c05101021424a1c801305661a4434c83d5004e1c1436b90d7235a57a445e402b81021e4401383ed058e194486940278102014401387890a1200ac31e8661009e490c0719344809f00ac31e804f00a2142404e8219010221cc3304027805618f404093670502013c2b88081005618f432d86110bfa4d9c330828100a2009c01890db215a1a6401c84b908f616ac8614027805618f4013804f01020a04926936700d20fb4161809709f60f449779242812f01442848399013a0a5a034c08107da285c19c909d223e1b3c885404f804e00ac31e808100a21424027806906f2025c32d8791213a256c1d24097804e01a41bc804f0102008c3c8909c80d3013c013802b0c7a0204327865b0f22427427783a4809f013c03482f5010200ac139802702a218f4140865b26ce184404b94890749025e04083ed0062436c85686770cf207e2027c02b0c7a398404087f304e6009c0a883ed2146086440d80232506013c07990b521c63dac87282810cb64d9c31886ef0a5a00c42fe90db088e079433a883080d30e74013c0510a12031c013809d012e0e344af80810f220e940344097818e0144284840f0102014428480c70056009c04e87910502042404b909d1fe208d47014027818e009c04080510f2200ac1408109018e05f431e881b29a6196c0118f6b0c2215946f890b5215a08e4050909d069e4392079c02b0c7a0204011865d0c220be2063c02b1232568c028831e805700ac07b829d018e03ca07bc0f30102014428483db0196471447040f381e600ac084908501020144284866101ee125c24e8087025a05d4918922f027200c407a810d0f120fd42de952b0c1e23741e88328827302041f682cf078d04b601580810cc2127c07b8109210a04b409c8081074a0144a1c85088273020434c813920ee087c80d41398026020434c81891eaa087c7a2412d80560204330849f093a125c07b80f3021204b434c8013218e06247b1412d81ea269c49e854b0db20a1c2568f5e821b42b482490db21860a3c85a40f581021e44327839b213903ce0158109210a0204028850901e6198407b8497093a127c07a8791074a436c97b869881eb02041f680510a12027465c8297058600c423a810d01ea153c39182dc821b056c2ae8f5e81eb02041f685ad03061562079c0510a12020407987910f1200ac08490850cc213ec24b808d093e569407a86d704aa06fa07ac0510a1216f439189210a92038499040f38056042407a80f28213020402882150a1103d6040840d027103ce040879102a203dc1d2851721b503660408791004609541d040bb810241048fd408f811e00c406c89ac811f2b5c11f8952805702041f680510a12023c01580f30176049415280cf0d9e03dc6ec821f015d) (q (ReplayFast.packedGroup 6 0x12f4a3690cc81c3010c21582c902a9030606084f5024601ac66d938f02c10306097803d01c2039c0ac80c101ca13c42c881ab0026198400b835d030608520d5c1ab04ee06e40d7866127024d748ec89368357005c25540e581c600243cd80c101ca51dc0b0c12f01c60a9ca7781cc8183039409780e3001203042c8813311ce13c2060cec702b2038c01e8009018204640da879b002619841ae81610429030676384b4807b030404a8225007a4d04031888500ea4c3422f418d826e4e5a01ec0950182018c01e81af28be12ac4428074807b00f404a80c100c606348dd900d0955063604a806301c6249c348403d807600f40a4409581821b8c36f80df031a517c22f806703560254a8f81488357517c22f84f502320954a2f930b08bd063603180c1201a037e37180c100c6038c0d581af28be117c03a892724b5030612f801303de00a4055c25f002607bc05592ab038e116a055c06304be004c060945f0dc6002422f827d010a07bc086812f01c6037c12681c70e4e06342f8886704ee297c05582d4838f056492d40df810a06d40dc81ef0dbe1b8c071828f01be56b40ac8149039a071c92d81190b1a096c36a40df81160214193953b04f607ac516897b0c960ed45e780df23b10a3e0ac886684fb02140da81b9021a041430a886b0e0a3754759870111a640241eb94a506c220bc1fe425f84fa0304082806301c61b8c36f945f051e076412f81591baa097448b8b770415097612e829728da4bec8b64297a25a24048a54295a1424294480909e84bf0024129845504bd093e1278f20852724047c1428fa6da018a13ec06302fa09f42ba42819b4a3684a368da884fb0304082817d0dc6517c031800901c61b7c13e828108be14ec22b84b708021c14280828508d606147ca42859c820ea47084281807a4cbc952851884fb05f40d98149124e1b94ae8850104fa3c9478a85131b2d09f60c8817f1b5d0306a2f80c102b21a42139d0af08c64282060c0c100c6198422f8271813604b4014425da30e108c8b041f3a2c64624231913c81832214348825d02b20b240ac805104ba198403180e3001200ac060827d055a1e2c0f9889d134507ce22b89a108020e5c3d981f284db01c42f0425d80c6038c004825d04da097e12f812284df3e440bf8f2084db03942f0425f80d603fc0f7809904a6482a12ec25d01fe07bc04d425d80a21984031825d025a517c009946108a238a212ec05102061984031812f113a116c0388ca30bce13dc334868d0c320a2a12ac01103b5094665490e6849f3c642318f10848b2ca432086531b8d0896371866084431b8c8ff421ba05e1c64091421583b20b12089c2fb022502ce26c80b30f6902be0578235043e3762006c2b90019084e1f2800c841b20ec006413b8276003209ec13d0019082e214800c82bb0574006401b80360032100c51b0019027e04f800c8223044400641fd884200320fdc245001907e694c800c83ef0a7c00641db83b600320f8c20b001907be566800c83cf4a6c00641e1925200320e8c8fd00190726468800c8387232400641c18bae00320dfc8cd001906f60e8800c8367089400641ad974200320d4c8370019069654c800c83471a0c00641a18c5e00320cfd1eb0019065ea0c800c832b2b2c006418fa75600320c6c33d0019062ea21800c831324b40064183a52e00320bdc5cd001905ae4fa800c82d34dfc0064165a2a600320b0d1910019057e9fd800c82b32fdc0064151a5ea00320a7d24f001905264c4800c828f498c0064145899a003209cd237001904d690c800c826316d4006412f8b920032096c56b001904ae2b4800c823b16dc006411b8ade0032086c781001904262dc800c820b1e1c00641038f0a003207bc5d5001903d62e9800c81e7173c00640e38b96003206cc5a3001903562d0800c819b13f40ee89e32315032e901919c80b702f4035805a817b0034963804f246e016c08c939515f902ee00680cd024a20441d987fb0b4248d49638487009d022600680130b4203340928089246a013c9634089882e004a040d2c70019016e00685a1246a04648f5404f801a16844d791eb023206f2016c013001a168415c9234804f009c0168e3128da390a016d4590a264622013d14d1c26513489e4023801a04bc40f9396803309bc2cb4015801a168c1ed81cd001a005401683db04a200641fb8855170500660068bf7011200b41ed8eb9004609449a285df07b64714aa785b0802b00345fb8089002a0e7400c802d25ba0f6c75c8023077a0ee4a99802706be03549a280130e0e1404665402d801a2fdc044889f00b5006600683db0b4607340068bf70112227c00680191705009e12883c1005a490200cc00d004600545fb808907b6004400c959d0a3e04c40978081268a0fdc0e1802d16a20d3c0278569004e4902040c00d0b6a191c3248552809f4d1400481c2804f00345fb808901aa013c0094023801a2fdc04481a5001a2fdc0448023002a0e5c05d8081004e065c4a280ca804f00345fb8089004600541cb87b30176020405e8027132e00340118bf70112040c91740bd801a2fdc0448023002a0e5c3d980bb01020f6c3c585b9121e009c05e8175026a519491840cb831606340d1818f1b61031e9f2800c817700345fb8089004600541cb87b3010202ec2b482d70e0a031c08280d50026) (ReplayFast.packedGroup 6 0xd60038098803301ac2729394801709fc0f5806b272a033407184e4800f046c09580070016127c00c8705006a010c36586cd217d010e86886cf230d00d6044803506fa010c0d2837d0ca21bfc62a81e918c500d604483890086069401a4043873a245c16c813e806b19441c4836b113607a41c140198016126c24f8495023601a400c86ed020a1c141ce892311e200be077909921de441c88c90fd07ce18cc10e8e74803301a45d583810236002c28681a70e0a126c043800700320e640178159152900be04e83f101aa137c57f95d92382269c05f81890962165417681d4803303bc877910700ba12f47f68c3d15fe0a6a005c11b00160224003812b0246006401a821701b204f40ac81cb0086025c017822302b63d3c7ae82df0d823d9204bc6cf09a5010e38281a702b63d9c11a8f48806b046c0058089006a001a00cc11b0016022400380350246049408d800b0112001c0958043042e036409e80190e0a069c0ad8dae8033025c36786c118f637c400c8dec812f379464186c31c6638b400cc12f09d2006201ac18302b21fec10a400b8236002c01a8123012e126437686e7020a0b7c1ce954a812f01a4091803500161af4003812b023603bc04b8373014207e4491818508de085c7b640a1824604941ce8399020a0fc4374841105be07140c882291de1025e0918125012e041437486ed05be56a41524097873a248c04b8217030a3dc204bc191033a3c1201ac11b024a048c01a81f7020a1bb4ad48b4703bd017625e80b2806b01a4091812b023600d402e8217027a248c0ad8d9e80bb00d4034870511e211940c98d96806b046c1ce400b8256046c005813d024601a410b803502b6367201ac11b012e041435e800701de00d424c839d124642341b980a0806b002c08d8123024a025c0978043025604f40ae80d90dce13b42748b7f003200bc11e8d0c80171af400380ef0016362c77c83731dee126477e823d009a00ba005c6bd000e046c077800b0dda126401a805d06e602840c8828681430e74491908e80bb0644143839d1246423201ac0ef1bca378425e8605006e0dda005c11b020a01a41ce8424800f046c005800701120284092400781b202c4057805d0236227c00581250b1a04cc0e2812302b2036409780070f161d4c2cb8035072e0fe442a866f01ce3a7a01ac11b015e002c0928123025e227c2c6813301b20174003878b0ea6165c27480690256085c12480350a861b241a0405d8236002c04b8105073a0172057c0690306002c08d839d0f7502866f58185102a05047b140698236022202ec923006b046c092812304f20222005c11b093e126c01a80af092a1c140508087011a04ac080918322d63b7402e800b0d7a01a40ee400ba30603bc0d380fd0dda18843188635021a0414005907f073a09346998924820308dc0198159053502be24d849f092a0234095811b01de433485d90b31d7a08bc35e80cd00d3038c0344035823200d407790a7219a42ec734865107cd00d638280af01de04048c1914907ba3a2401a860908f62084910884909b20b3c0014101848208ac08081a704fe1b4416f906c82031b9c37682df020a0e7482940af81de463c86b91ad22a23a2c36883e680d301a438280a1a31e435c8b891ad0c663b82034c08900d2436409e8159039600cc904815b014101a604481a7020202bc0ba92090da201a2080d0a7219a42ec85982f71d7a2e3ca6f40af834e09fc16c8917020602747ff92db040e00cc11b821f20fd001e382811b011204ac0928123020205340d381790f7620540578243000d05e6091812501c604bc02192d3027a09240ad8cc91ec6006436484e91f4905360c881851e5e3e9c0a0c04325a502be0578100800f110400381911e5502be0918125023656a41cc809d168e02bc8218223005d04063828e49034e040c0918deb1c561b443648e3d1c8e039c4ba4075820201d4139814c820301d40808e1d1c56240471e410182025134a27916a8203460c484915c819708b40808a2280eb032c03a836306d9032e03a8141019605e471584731c6e038c726417980ea050406581790a2645f40719192828332242898d4c8197051c3e18247019636ac0e98d848197051c12380750a26155431d843f03c501d60a08297030201d4a82820d008e097c9de80ca84bf083425780d50a760a3a0c0cd611a5e1844299407580ea0a5c89b8359028245243e18181052e44dc0a091490e323b2c1ac87c303a63e120c0c12d04be004a03ac889052e050422a829900ea3b1c13e8ea31e5606047d042999d46032e0659182852f05047068e3d04e7184421a8611270e54120a0c2731c1a050471b84691c55050614b854105323b1c0a0827c85330a5c29b8c8903c10a5e644828f111109cea268273053e0a6414b888885330a64a26854104910a7ea26886d22f90a6643682991dda08f480d4299a89a09f46a682990a6e078214cc27d052f3534147d50503c2011c9c685e30bbe203c291427d802604b44444273a89a44da12fcf85030a3832034c0691f25096e0208fb484ab01ac05e4225844a2404a368f0e844b3c6c97d8f1282f718ec0bd84af28ce231caec40db81b603c60788513289e44ba0f5c27321710736776861308bd071e6f18e1d04c636ea0d5c21f1b7506360d78539031905867c392fb1f2d0556491844881cb)))) (q (q (ReplayFast.packedGroup 6 0x4c2c01d81388167268c61a82e480ab01540a5946d12023fca058c225049d02be76d80a188be15043e0845f0a8222746df40978502110ca2c944d1f0101960328da0807300e41a3404380860a2202fc05f03d501c6091812100d61182036c2e71609017e14a92fb28da42c202ac2370295013e03580968073031c97d946d21f100de192832707ae421201ac11b025a00dc01c803500e2030c10d80b103f2013c0da81af12321fa402f8055070a42347b690e720960afc19b852d04d5015602a863700d9017e06190f100be100c855405f83f2015431c905f044e42aa02ac65f260e184cac680b2809f00e405881f9023604b4038821b018600d4021804f080601543f480f080ab0284036404584aa4e5402f8096806b011401c80b1006e04b408d8035019e02bc0da81af00aa0a5406380dd0b0a161c9c081fd04ed037608d812d019e02bc0d78055036a0474067800901ea037406f86e701ca046407382f12642122c13b40e782e221f47ff836081cb03d409084e905be165c9e8836081bb135c81b80dd026a1644259938104ed037608c8233006502be08d80ae819f029c9c640af82460494033845f019217bc17f81ba806b01140588039025a046c2f185df006a049409180dd01c6043412680af00ce041ca1640af802e185c2f794130dcd00d62ef8045016200e401b811b025a06d40d780ff006a0a5405780c7019e240439c9131225e043412640cf819e18743368ff8819f178c0fc914b019e186437386ed10fa14bc4bd8916819f08cc7fc40c7a1d6240487340af84a2100c48090ea808b00e4058812d023601140da81af015d02ce48b8ffb21de08cc8544045823604b410d80c3007200dc021804f008a08440e680b2808b046c0618037025a086c0218039009e049409180a302ce058c0108045016708fc1198db88163046c3308071823601c400b846d010f046c01a4071807200dc08d8071036a06bc04381190291021ea308f8303a63b22038c12d0236117c44e80fa8073046c0dc812300b6005c01c866108be13b408e80c100b901b638581f1086500e608d81b900b6005c033816b0071019e091845f01ba13b402fc03d0dcd00e608d805b002e06e4096821b00be00e41fd405f807a0fea013c11b002e048c096866108be01c4276845b028a2214322800b00a6009a02dc1b70ff500de2138037041a017c08d812d006e016ca3692fb084e00240be806706ba117c85881b9010a06d40d7808b0d9e43e41128f8b187a100c09481f9074608cc113837f04ba400c8318b851d661874809406780be046c096803700b64bec213806d010e049402186cf187a02c40338427039a2764ad4865f01e20e3431b81f111b5019e05881b702364bec01b812d00b6017c0438513084e071c58280670eee4e22058c11b25f600dc096805b00be021c036842700861b3c61e81f90a2637d42018bf881434a741fd4087837206bc0438f5b1ede08cc1138f3d12763d42043c1b9025a02840438bd7023606e433081af036a04b4057c0af03460f22057c52f018d021e19689192946021a050c11b037206bc32f8629042218f45eb8087810e0ccc1979064810f3464826406d823605f403a90b3037206d40d790fb1e3a3e340a8840302520e8c1ba91711786183c108405f823604b401b805b25f612f425f80751cfa06bc08c8f8d03a63b3202dd46d084e086c44e92ab041a4e5422d86e704fe17ac2ef8c3d0d02039425e907f049646aa01bc11b28da144c2138009025a03bc04384b901aa016c0928123006e086c44e8071272a116c3cd8de91bae02fc71f86210c8a0a3409b86c9004e0a04229833700be083c422403780b6049404384b90236144c97d842702fa028404180af1b1e00dc2178823243a01b40d88da30252050c17a8301041236ea036cd8f0246049425c817d037637d403683a3024e02fa057c11b00b6109c0508083010e144c97d81b71bea109c22f860d0316088439a80f08143016c213845f010e049406790170315016e043811b084e04b402d409d8232079a04bd02f272a1baa043c11b007a51b42898427025a021c722821b07f5021e08d803d025a021c04b80ff121a221204bd46d25f645ba043c11b007a04b410d926d03a1019e091811b001601d425e806708be13b41068c9280cf046c97d812d0072086c0f6405d81b203d2027c04f25f6144c6fa404f9be6513c8734039800e038c0048123048e001c0618123253a01d4005804300724beca278e0f0cca18b40278db903ca181c330857d020a020c48b8233043e0afc6f98dcf0d3a52bc37780f0809f56a409240398186010c09280391c0a08d4ad48ff28073030c0218125253a01d43028513097a387c330804f0ece071c6dd87d9007242dc43d404f8c7a3744ad481aa8087010c97d85131bc5010e6f0944f213d002e00386bd0016010c33080750d961b3c13f8de9289e4d3485840438016013c13f812309da117c0038eed009e09fc005812305be0a92005c0430016001c027835d04fe01ac9ca80cd01c60024272404f8d7a001c330400b8016010e00380359e76105c0274019882e15d2005c00724ba09fc00586cf0d96343485280cd25f6038c00c90b08017001c92e827f0012002c3668035037206bc7c881d315ca0b7c7684035800e002c3668089006a019c44f826e806b00d4008803b03b5) (q (ReplayFast.packedGroup 6 0x16400884af1b7e042c511801f009a027c13a929f0625007e1458b290ca61b443b9400d831606840408059033e01140208011095e035425c9357003e03bc00681bd02ae01940fd809f03c2366c145804316524f4415d86530c6209a202cc6e10d6d007e0cf804501020104008815701aa4d5c023819f010201649c6801f0342062c0f0808101aa4d5c023805903824f4416b819f0222028c022804100220214026861f036502160218b29048a14b4a3782c080b3067c02280810082004421881cd0516010c0768901005e2ca2020c0d50bf212a49ab4029833e035491a85f908bd007e005801101aa4d5c10685f9093236fa00ecb29144625cc065401181aa0474079808500ee004402086490116016440d84af01aa123400e853b005100460428649010e4cb41a1881b07ee047406a820d01e600442b080f5003e04140528409118a096200fc0d5023a021403b808701e6002c17e839c8023083430a85e3010a1924043808b103601dc996834300b20fdc005808d003e004435f801d03c204cc0c183e90739023600580d5246a0214324808b00b201dc25780bf1ca6007442881e0803b0b8c476801d0486242a045c17b1d4e02d4306820c810f021404388c7010e0214324820d0c1a35b4040408780b200c406a808500ee010491a803b006a3ac404040418922010403ac03501310166042805900cd00c603a8ed5006208e411d8de880eb01d46db803104863f9a042c19f05be068203ac0751bf608dc6ef4075846a0e9a037c1bf03cd019e106945d027101160058080806b018c005c11b0066198408d9461001600d4022400b8236002c0968e2900ce227483582292171019e08d800b08be3bb4033400b835e002a014c89d033e0aa40d0400b808a00a401980630122021409680bd00164e54060400b80520244031812d010a02f40558033004e06e43308087006a07ac01c8403180205ac00540298402018c048803500661984270402780c607bc019802902d6060c1ea9439036a28ac013401588020052036c53902e501962ba806280b70a0c132806c805f194c6e0401b8116024c00d813b0066248c09280750d7a1c1402d800709521254478849f005d016e38281d90aba245c888401b8066024c092808d011601d40328013155a006c03781c3115e080c2d384910066004c45780d512462a9440892e707860bcc29583ef00b61c2c90288bb0f4210141658a42812700cc049801300360202049c09303ae0e1a049c0330292022c16b80750e0a140444f92dd02b63de2045c0d9032901d6019839c80df00cc009801b032d01960af810d0d5620f40e8405b94ba07d451e404f8b3e2892022c1ef0051010e11880f0806f0414375403380c604b4014811b025a010c019804f00b6005c0dc81f9006a011401b80a900ca0f24885892b01b9019601c825d0e7e462a01bc045023604b40218033009e016c00b808b010a06d40d781b9006a05a42c2935d00de00dc3bb8075007100de08489b900ca00dc1d783b50521019637686eb0cce019413d86190d4a00940f986f7064901d63bb861d243627840f9406f864e0d2c3768dd501261d1c4a040458066046c02d8017008606e40458085006a04b40378045000a068c1e4919b0e0a030c88540338236016c00b8043037202140da81af006a04b4086807502320254382804504360a741e480c50066034c15a80c3220e3dc44fe889a81871cd411990be808b07e402280c2818b0a741e48033221208cc86040c38e0a017c01c825d0806245a04ac04300ea016c08d8095021a005c0dc81f9011602140da8035025a02a419380c3008a017c01c86e704ba019439f81f315ca093431f8d3281870c9c01b908505d2024a032c065007102a60d781b9006a046c0968eb30eee03fc994805f007207cc20184330d761b541b04075808606d40a440658e6a097202dc043010a046c09680bc8087049402180c902360354091800900ca047405484af05fe165c09b805b0375019608d803500ca3bb4061806781ce0012032c11b0086117c0c5929d0341010e08d812d002e019c10d80430eee020a021c0650236005c09680670436010c0928035040a1b8c03a8159018a284c002826310b22c4a032c12d0236005c033821b040a04b408d801700ce086c01a8105021a4a7437182bd00ea1994301811b025a086c0218123006a0f2406d87350aae06c41c680650866568c15f82d105a503c64b18dba81db513c11840e791be379411e90b881cb249c06b814881bf12bc08e8bd1034103768ab917725f64662057c18708b902867cb946d1f4501ee03d80af01423dfa04ec1bf0139034e089920c80cb01947c0840b1b490196032944f0a263dfa067c1611f1d02bea3692fb1f150286149807a8097002429d403f807e02bc050813102de05b402580d9001206a406e814880973b1c076804b06de034c06740dd808e133c9c685e31581033ea038212814302840148574818f047427840b3808e012c0a440af815e00fc05980c7025a4c0a063c0af007e1f4c059c437280e5412057c03f266a3bb426a80471fd6133c9c685df001214f40ba81b112ae52d2050c03f266a0494023938d0bc63f8c7f5800903c100fe01f80a080ab01544d1403f835e031c985803f015e00ec0cd82670a8214e4058805f00263ee40c980b300aa27dc01c40c7835e) (ReplayFast.packedGroup 6 0x52001c001000a000c07580e9000e00cc004800f0716052454291af0061003e000800901b2001400180e90d5e001c01b80330026018c2fc92cf2ba652ac22f800f000210ac19084c727e1002606c8005000603ac07486af000e00dc01984010739000e00286af00c600cc27a80030002125404d40038002001403180330d5e13d4227811d09ee12dc003803700260024a5580d7000606cc007c155004622fa004c001000a1abcae0816504ae0eb415840078002001435780072b82492c1fb82570561001e03180050d5e03a407580190012003c00381d1092600a2003c1170066006c00980e30802001a007c019000a03ac074803300c61abc1cd839d001e038c200400f823a03d40e88493001e1c62004c0190066002400f839c80130004019801300c60e2450a801b004a038c00486e3002100260048ea3048e155a008c03300c60e2400d849905ce52c400840258066018c00d80050d5e07442498458804704ac43f401b80020caa00cc105000a1abc374806300360062002c00d031e00040198013000a11fc06c802b124e0e74382833f0a0203444b292d32839007e000847e80371a9c2f58105006e1ba432a925b080e037a002c18f000200140ff800d0066004c23f839d000d006608e88670c1a00946b69322800f0004382833f2132377c03e9294800b00040198ea501360014031849503ce12dc08e870926b2001c000803b08fe224c0724007800200ccace81da800b00040198ea50136018c24a811d26b2041407a4003800216542c893530856011c20e400181b2000408e801910e603d407980030dc6001a001c019023a03d4079800110e6000c01180048007007c00d81190032047400080f5020a1af4439820b0005006e00d80010246139c252401f800221cc00c811d01ea041401a942b005a031c373844d039e086400f402d823a0064000887301ea03cc011c6df000d006e0068001023a21cc053843d0c2e036407980078416001a00cc00d000221cc08e80d902b207240e78691000d005e3aa852103c1001609180010f9a053a000c0170cc20064002800100360464187401b800a00d42e181da800b006400b8661000a006c37082048037048c09280a300c6005c3308777000a0064041801d006a06840e892c316ee004c082840111e100660048063002e198401a863b00e235b4276860d0dd2038c123401780c600740028035005a018c00b800101c6002401f801d000a00d400c801b00f50066031800101c6002400e80350032006e1298070803305fc0c380630002038c002805f016200e42ff81591006015200bc063007e001401a80970246117c276801701120614057817f003251847148d931bd238fc9bc86c9050a069c8da8319265a00ba00cc00500c600fc04b8035011202bc00e845f0a7e14dc091800902aa0e6c00780b8802f001422f812309da0494031801d0c021b9c071803d09a2012a002c01700c600d400c400380361432000c0f70052125404e8029000204ac01a8121042e0522000c0230052126c24f80ef000201840228119037e01a409a800500820124736811f02fe061c7488003008639da024c04d037e04d40208053215a05fc0c3800321e6012411b8ffc80a7189c03080ef097e0aea026c1bf026a010403080ef21a6047c0bf818723663cb488d804385be01240cc404181de1bb40668c3d008612fc020914e808739ec25e8e8e80073c5c79680031cad001603490c32316010c0bf8f27046e001418c8007009318640244045805212540374043830e442a011c029092a126c24f9165216a44c48b780031cfe0464767802303a60002011c029092a127c8b790b522ca08ac83380690da204ac01a8023031a4e5c3f38f1f22f2064c8808b5b00e603e4029404189be30f423383e70986464a014c03500ca04c402e400b801a004a000cf9703160002001c6d1021e0f9a000c0f70002000c6d8944d0a263e8c7518f8680070004005806b04b63e1c05080431d423dac7a6827101de000c72d803b00e9000e25f826108a6211c3d7800280173e3c067890108723e8a000c00b00823e1c014849f092a3e8c7c7804d000212fc72d8f6b0c6617e474b4029808a124c0148fa2809b1b447b5404580823dac22f8db11f1e015c7c38177022a047c7d593b31f59010e7b586bd0d9e1b247d593d91f59010624d84991f4636c40c58fa9047a3d32014cdb104863daa008c031011e18f4020807f0052004403b932d07ee018c07184930f321f0c004835f04da55ea008c041023a4b0c0798031011e010427a95a300fe4b0c01481050dc6004407580e9151e00cc00980ad0802248c02180b3066a016c0d680e108e1010e96780e5267e016a020c08f00621b8416f86af103601ba014c08f006218f4374860d03a235b407b401f873a02da00ec00b0ae9003608e800d003a035400f848d01e5007e0228009001a12bc08e80d501e614ec2ba401d801a047406a9235003a01ac01d8075092a03ca00ec029001a12bc06a8153001600740258574803b003422680bb001a00a40a9800b089e004403394b5041a03540c584af023a055c594801f03c20074082868b020e0e6c1ce81ff24c21bd437d83f700da241a014c0d5041a003408e863b0c1a35b4079400d83420114006820d276600a2006c19f008a0204020818b001a51a409281a10dbe))) (q (ReplayFast.packedGroup 2 0x575c014803d0cc2000c000800d00a2285451191830cee2892003c001144e0694002c001140200140008308800b003446140038006001408e959101d603a425786af201e03540318007003a1374249844d00421ee400b8106800f253c1294003800a1abc00180070a0a48aa003c005000603a4075800501b2) (q (ReplayFast.packedGroup 1 0xc000800d142a288c0078677000a013c00480270026001c06c8079252a1d64453879d028e04ac50f84c913e1003e0008a248013000c000800d1446) (ReplayFast.packedGroup 0 0x1a800b03ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35089 : (runProg 6 (evenMask 217) (s35089,get4 s35089 0) p35089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h42 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7532,(R u1 Z3 1)⟩,⟨(R Z930 u84 84),(R (R Z4852 u42 42) u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u16 Z1620 16),(R (R Z5734 u42 42) u106 106),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2525 49),Z6836,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3822,Z7620,(R u20 Z161 20)⟩,⟨(R Z1143 u88 88),Z5003,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1836,Z5996,Z1836,Z1836⟩,⟨Z2757,(R Z7009 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z362 16),Z4108,(R Z7704 u64 64),(R u16 Z362 16)⟩,⟨Z1327,(R Z5471 u126 126),Z1327,Z1327⟩,⟨Z2043,(R Z6448 u64 64),Z2043,Z2043⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7234 u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z567,(R (R Z4562 u42 42) u106 106),(R (R Z7802 u64 64) u104 104),Z567⟩,⟨(R u60 Z1429 60),(R Z5596 u126 126),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6740 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3298,(R Z7354 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R Z7551 u64 64),(R u65 Z29 65)⟩,⟨(R u20 Z991 20),(R (R Z4884 u42 42) u106 106),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5768 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,Z6853,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R (R Z7644 u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1186,(R Z5027 u126 126),Z1186,Z1186⟩,⟨(R Z1865 u104 104),Z6076,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u103 Z2816 103),Z7086,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4346,Z7727,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1354,(R Z5501 u126 126),Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z6512,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3043,(R Z7266 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4659 u42 42) u106 106),(R Z7822 u64 64),(R u16 Z584 16)⟩,⟨(R u29 Z1470 29),Z5621,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6769,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7383,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7572 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z1007 20),Z4957,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1786 u39 39),(R (R Z5801 u42 42) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z6871,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3994,(R (R Z7665 u88 88) u104 104),(R u78 Z281 78)⟩,⟨(R u20 Z1207 20),Z5421,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1940,Z6224,Z1940,Z1940⟩,⟨Z2843,Z7121,Z2843,Z2843⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4422,Z7748,(R (R Z481 u14 14) u42 42)⟩,⟨Z1385,Z5537,Z1385,Z1385⟩,⟨Z2224,Z6588,Z2224,Z2224⟩,⟨(R u60 Z3068 60),Z7313,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4741,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5654,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6800,Z2435,Z2435⟩,⟨Z3424,Z7497,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7597 u104 104),(R u1 Z103 1)⟩,⟨Z1107,Z4982,Z1107,Z1107⟩,⟨Z1820,(R (R Z5849 u42 42) u106 106),Z1820,Z1820⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6951 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),Z4062,(R Z7685 u88 88),(R u103 Z330 103)⟩,⟨Z1254,Z5445,Z1254,Z1254⟩,⟨(R Z1974 u104 104),Z6384,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,Z7164,Z2871,Z2871⟩⟩,⟨⟨Z536,Z4494,(R Z7773 u104 104),Z536⟩,⟨Z1410,(R (R Z5568 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2260,Z6656,Z2260,Z2260⟩,⟨Z3183,(R Z7337 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4815,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5688 u42 42) u106 106),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2507 113),(R Z6819 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R Z7538 u64 64),(R u1 Z15 1)⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨Z1645,Z5739,Z1645,Z1645⟩,⟨(R u49 Z2530 49),Z6841,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z3826,Z7630,Z176⟩,⟨Z1148,Z5008,Z1148,Z1148⟩,⟨Z1841,Z6012,Z1841,Z1841⟩,⟨Z2773,Z7022,Z2773,Z2773⟩⟩,⟨⟨Z366,Z4120,(R Z7710 u104 104),Z366⟩,⟨Z1333,Z5476,Z1333,Z1333⟩,⟨Z2047,(R (R Z6464 u88 88) u104 104),Z2047,Z2047⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7243,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z572 16),Z4572,(R Z7806 u104 104),(R u16 Z572 16)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5602,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2316 109),Z6746,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7362 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7555,(R u65 Z34 65)⟩,⟨(R u20 Z995 20),Z4889,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1733 u42 42),(R (R Z5773 u42 42) u106 106),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2579 49),(R Z6857 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R Z7649 u88 88),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5038 u42 42) u106 106),Z1193,Z1193⟩,⟨(R Z1869 u104 104),Z6096,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2820,Z7090,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),(R Z4362 u126 126),Z7735,(R u1 Z408 1)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨Z2198,(R Z6540 u104 104),Z2198,Z2198⟩,⟨(R Z3047 u124 124),(R Z7277 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z594,(R (R Z4671 u42 42) u106 106),(R Z7831 u64 64),Z594⟩,⟨(R u29 Z1477 29),(R (R Z5633 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z6773,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3355,Z7390,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z7577 u64 64) u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z1014 20),Z4962,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R Z1791 u39 39),(R Z5809 u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z6875,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z4016,(R Z7670 u88 88),Z286⟩,⟨Z1211,Z5427,Z1211,Z1211⟩,⟨Z1947,Z6276,Z1947,Z1947⟩,⟨Z2850,Z7131,Z2850,Z2850⟩⟩,⟨⟨Z488,(R (R Z4444 u42 42) u106 106),Z7754,Z488⟩,⟨Z1391,(R (R Z5544 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2236,(R Z6604 u104 104),Z2236,Z2236⟩,⟨(R (R u60 Z3075 60) u64 64),Z7317,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4747,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1504 29),(R Z5661 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2467,(R Z6805 u64 64),Z2467,Z2467⟩,⟨Z3460,(R Z7501 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7605 u104 104),(R u65 Z117 65)⟩,⟨Z1117,Z4987,Z1117,Z1117⟩,⟨Z1824,(R Z5858 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6977 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4068,(R Z7689 u104 104),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),Z5455,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),(R Z6400 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7183,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z547,Z4520,Z7779,Z547⟩,⟨(R u20 Z1415 20),Z5573,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2273,(R Z6672 u64 64),Z2273,Z2273⟩,⟨(R Z3234 u64 64),(R Z7341 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4821,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5693,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),(R Z6823 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3515,Z7517,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z7542 u104 104),(R u65 Z21 65)⟩,⟨Z979,(R Z4866 u126 126),Z979,Z979⟩,⟨(R (R Z1656 u80 80) u88 88),Z5746,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),Z6845,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3854,(R Z7636 u88 88),Z185⟩,⟨Z1161,Z5015,Z1161,Z1161⟩,⟨Z1848,(R Z6028 u64 64),Z1848,Z1848⟩,⟨(R Z2784 u126 126),(R Z7033 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u16 Z370 16),Z4319,Z7715,(R u16 Z370 16)⟩,⟨Z1341,(R (R Z5490 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2052 u39 39),(R Z6480 u88 88),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z3006 60),(R Z7249 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z576 16),Z4598,(R Z7810 u104 104),(R u16 Z576 16)⟩,⟨Z1451,Z5611,Z1451,Z1451⟩,⟨(R u109 Z2322 109),Z6757,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7371 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7560 u64 64),(R u1 Z39 1)⟩,⟨(R u20 Z999 20),Z4897,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1750,(R Z5781 u126 126),Z1750,Z1750⟩,⟨(R u49 Z2589 49),(R Z6861 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z263,Z3881,(R Z7654 u88 88),Z263⟩,⟨(R Z1198 u88 88),Z5043,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z1905 109),Z6148,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2827 103),(R Z7094 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R Z7740 u64 64),(R u65 Z440 65)⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2211,Z6556,Z2211,Z2211⟩,⟨(R u60 Z3054 60),Z7285,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z601,(R Z4702 u126 126),(R Z7836 u64 64),Z601⟩,⟨(R u93 Z1486 93),Z5638,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6778 u64 64),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3375,(R Z7489 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,Z7582,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z4968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R (R Z5838 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6887,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u78 Z290 78),Z4030,(R Z7675 u88 88),(R u78 Z290 78)⟩,⟨Z1215,(R (R Z5436 u42 42) u106 106),Z1215,Z1215⟩,⟨Z1960,Z6352,Z1960,Z1960⟩,⟨Z2859,(R Z7146 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z499,Z4468,Z7760,Z499⟩,⟨Z1396,(R Z5549 u126 126),Z1396,Z1396⟩,⟨Z2240,(R Z6620 u104 104),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7323,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4802,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1527 93),Z5667,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2484 u80 80),Z6809,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3465,(R Z7505 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7609 u104 104),(R u65 Z127 65)⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨Z1828,Z5865,Z1828,Z1828⟩,⟨Z2731,(R Z6984 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z354,Z4078,Z7695,Z354⟩,⟨(R u93 Z1299 93),Z5460,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6416,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2921 113),Z7217,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4530,Z7788,(R Z559 u79 79)⟩,⟨(R u60 Z1420 60),(R Z5579 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6708 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3244,(R Z7345 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4831 u42 42) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5701,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3536,(R Z7521 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7546,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),Z4872,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5756,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),Z6849,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3862,(R Z7640 u88 88),(R Z191 u84 84)⟩,⟨Z1171,Z5020,Z1171,Z1171⟩,⟨Z1858,Z6052,Z1858,Z1858⟩,⟨Z2796,Z7082,Z2796,Z2796⟩⟩,⟨⟨Z380,Z4328,Z7720,Z380⟩,⟨Z1347,Z5495,Z1347,Z1347⟩,⟨Z2056,Z6496,Z2056,Z2056⟩,⟨Z3037,(R Z7257 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z580,Z4620,(R (R Z7816 u64 64) u104 104),Z580⟩,⟨(R (R Z1463 u84 84) u124 124),Z5616,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2329,(R Z6763 u64 64),Z2329,Z2329⟩,⟨Z3320,Z7378,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3658,(R Z7567 u88 88),(R u1 Z45 1)⟩,⟨(R u20 Z1003 20),Z4953,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1761,(R (R Z5796 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z6865,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3885,(R (R Z7661 u88 88) u104 104),(R Z273 u14 14)⟩,⟨Z1203,Z5050,Z1203,Z1203⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u103 Z2833 103),(R (R Z7110 u88 88) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4388,(R Z7744 u104 104),(R u65 Z452 65)⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨Z2219,(R Z6572 u104 104),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z7309,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z611,Z4737,(R Z7847 u64 64),Z611⟩,⟨(R u93 Z1492 93),(R Z5645 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6796,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3386,(R Z7493 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3738,(R Z7589 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R Z4977 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),(R (R Z5843 u42 42) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2675 u124 124),Z6918,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z300,(R Z4044 u126 126),(R Z7680 u88 88),Z300⟩,⟨(R u20 Z1219 20),(R Z5441 u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1970,Z6368,Z1970,Z1970⟩,⟨(R Z2865 u64 64),Z7155,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u15 Z518 15),Z4480,(R Z7769 u104 104),(R u15 Z518 15)⟩,⟨Z1406,Z5554,Z1406,Z1406⟩,⟨Z2249,Z6636,Z2249,Z2249⟩,⟨(R Z3179 u64 64),(R Z7332 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4808,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5674,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2490 49),Z6813,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z7509 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3813,Z7615,Z139⟩,⟨Z1138,Z4998,Z1138,Z1138⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨Z2749,Z6994,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4096 u42 42) u106 106),Z7699,(R u16 Z358 16)⟩,⟨Z1321,(R (R Z5466 u42 42) u106 106),Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u104 104),Z6432,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4546 u126 126),(R Z7796 u64 64),(R Z563 u79 79)⟩,⟨(R u20 Z1424 20),Z5589,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6720,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3259,Z7350,Z3259,Z3259⟩⟩,⟨⟨Z908,(R (R Z4842 u42 42) u106 106),Z908,Z908⟩,⟨(R u93 Z1592 93),(R (R Z5718 u42 42) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z6832,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,Z7525,Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7533,(R u1 Z4 1)⟩,⟨(R Z931 u84 84),Z4854,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u16 Z1623 16),(R (R (R Z5736 u42 42) u106 106) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2527 49),(R Z6838 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z163,Z3823,(R Z7622 u64 64),Z163⟩,⟨(R Z1144 u88 88),(R (R Z5005 u42 42) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1837,(R Z6000 u104 104),Z1837,Z1837⟩,⟨Z2763,(R Z7011 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z363,(R Z4115 u126 126),(R Z7706 u104 104),Z363⟩,⟨Z1329,Z5472,Z1329,Z1329⟩,⟨Z2044,(R Z6452 u88 88),Z2044,Z2044⟩,⟨(R (R Z2994 u124 124) u126 126),Z7238,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z569,(R (R Z4563 u42 42) u106 106),(R Z7803 u104 104),Z569⟩,⟨(R u20 Z1430 20),Z5598,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z6742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3299,Z7356,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7552,(R u65 Z30 65)⟩,⟨(R u20 Z992 20),(R (R Z4885 u42 42) u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5769 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2576 49),Z6854,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R Z7645 u88 88),(R u65 Z221 65)⟩,⟨Z1187,Z5028,Z1187,Z1187⟩,⟨(R Z1866 u104 104),Z6080,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2817,(R Z7087 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4350,(R Z7731 u64 64),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z5502,Z1355,Z1355⟩,⟨(R Z2133 u106 106),Z6524,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3044,(R Z7267 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z585,(R (R (R Z4666 u42 42) u106 106) u126 126),Z7824,Z585⟩,⟨(R u29 Z1472 29),(R Z5623 u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6770,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3351,(R Z7387 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7573 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z1008 20),(R (R Z4959 u42 42) u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1787 u39 39),(R Z5805 u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),Z6872,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z282 78),Z4002,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u78 Z282 78)⟩,⟨(R u20 Z1208 20),(R (R Z5424 u42 42) u106 106),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1943,(R Z6232 u64 64),Z1943,Z1943⟩,⟨Z2844,Z7122,Z2844,Z2844⟩⟩,⟨⟨(R Z483 u42 42),Z4426,Z7749,(R Z483 u42 42)⟩,⟨Z1388,Z5538,Z1388,Z1388⟩,⟨Z2225,Z6592,Z2225,Z2225⟩,⟨(R u60 Z3072 60),Z7314,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4742,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z5656 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u16 Z2442 16),Z6801,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3425,Z7498,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7599,(R u1 Z104 1)⟩,⟨Z1108,(R (R Z4984 u42 42) u106 106),Z1108,Z1108⟩,⟨Z1821,(R (R (R Z5852 u42 42) u106 106) u126 126),Z1821,Z1821⟩,⟨(R (R Z2680 u84 84) u124 124),Z6956,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z332,Z4063,(R (R Z7686 u64 64) u88 88),Z332⟩,⟨(R u29 Z1255 29),(R (R Z5447 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1976 u104 104),Z6388,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2877,Z7165,Z2877,Z2877⟩⟩,⟨⟨Z541,Z4510,(R Z7774 u104 104),Z541⟩,⟨Z1411,(R (R (R Z5570 u42 42) u106 106) u126 126),Z1411,Z1411⟩,⟨(R u60 Z2261 60),Z6660,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3211,(R Z7338 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4816,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u29 Z1557 29),(R (R Z5689 u42 42) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),(R Z6820 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3508,(R Z7514 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7539 u104 104),(R u1 Z18 1)⟩,⟨Z936,(R (R Z4861 u42 42) u106 106),Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),Z5742,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6842,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3827,(R Z7631 u64 64),Z178⟩,⟨Z1154,(R Z5010 u126 126),Z1154,Z1154⟩,⟨Z1843,Z6016,Z1843,Z1843⟩,⟨Z2776,Z7028,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z367 16),Z4314,(R (R Z7711 u64 64) u104 104),(R u16 Z367 16)⟩,⟨Z1335,Z5477,Z1335,Z1335⟩,⟨Z2049,(R Z6468 u88 88),Z2049,Z2049⟩,⟨Z2999,Z7245,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4588,(R (R Z7807 u64 64) u104 104),Z573⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R Z6752 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7364,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7556 u64 64),Z35⟩,⟨(R u20 Z996 20),Z4890,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1735,Z5774,Z1735,Z1735⟩,⟨(R u49 Z2586 49),(R Z6858 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7650 u88 88),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5040 u42 42) u106 106) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1870 u104 104),Z6116,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u103 Z2821 103),Z7091,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4363 u126 126),Z7736,(R u1 Z420 1)⟩,⟨Z1359,(R (R Z5514 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2199,Z6544,Z2199,Z2199⟩,⟨(R Z3048 u124 124),Z7278,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z595,(R Z4686 u126 126),Z7833,Z595⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5634 u42 42) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2385 45),Z6774,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,(R Z7391 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7578,(R u65 Z70 65)⟩,⟨(R u20 Z1015 20),(R Z4964 u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1796 103),Z5810,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z6876,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4022 u42 42) u106 106),(R (R Z7672 u64 64) u88 88),(R u78 Z287 78)⟩,⟨(R u20 Z1212 20),Z5432,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,⟨Z2852,Z7132,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z491 78),Z4449,Z7756,(R u78 Z491 78)⟩,⟨Z1393,Z5545,Z1393,Z1393⟩,⟨Z2237,(R Z6608 u104 104),Z2237,Z2237⟩,⟨(R (R u60 Z3077 60) u64 64),Z7318,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4749 u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1505 29),Z5662,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2473,(R Z6806 u88 88),Z2473,Z2473⟩,⟨Z3462,(R Z7502 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7606 u104 104),(R u65 Z118 65)⟩,⟨Z1118,(R Z4989 u126 126),Z1118,Z1118⟩,⟨Z1825,Z5859,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z6979 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4070,Z7691,(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),(R (R Z5457 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),(R Z6404 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7203 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z548,(R (R Z4526 u42 42) u106 106),Z7782,Z548⟩,⟨Z1416,(R Z5575 u126 126),Z1416,Z1416⟩,⟨Z2275,Z6680,Z2275,Z2275⟩,⟨(R Z3235 u64 64),(R (R Z7342 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4822,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5694,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2512 113),(R Z6824 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3527,Z7518,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R Z7543 u104 104),(R u65 Z22 65)⟩,⟨Z980,Z4867,Z980,Z980⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5748 u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6846,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3859,(R Z7637 u88 88),(R Z188 u84 84)⟩,⟨Z1167,Z5016,Z1167,Z1167⟩,⟨Z1852,Z6032,Z1852,Z1852⟩,⟨(R Z2785 u126 126),Z7039,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z371 16),Z4320,Z7716,(R u16 Z371 16)⟩,⟨Z1344,(R (R (R Z5492 u42 42) u106 106) u126 126),Z1344,Z1344⟩,⟨(R Z2053 u39 39),(R Z6484 u88 88),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z3007 60),Z7251,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4602,(R (R Z7811 u64 64) u104 104),(R u16 Z577 16)⟩,⟨(R Z1460 u84 84),Z5612,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R Z7372 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z7564,(R u1 Z40 1)⟩,⟨(R u20 Z1000 20),(R Z4899 u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1751,Z5782,Z1751,Z1751⟩,⟨(R u49 Z2590 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3882,(R Z7655 u88 88),(R Z269 u14 14)⟩,⟨(R Z1199 u88 88),(R Z5045 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1906 109),Z6152,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2829 103),(R Z7095 u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R Z7741 u104 104),(R u65 Z441 65)⟩,⟨Z1370,Z5522,Z1370,Z1370⟩,⟨Z2212,Z6560,Z2212,Z2212⟩,⟨(R u60 Z3055 60),(R Z7286 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z605,(R Z4716 u126 126),(R Z7839 u64 64),Z605⟩,⟨(R u93 Z1488 93),(R Z5641 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6793,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3382,Z7490,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7583,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R (R Z4972 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R (R Z5839 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6889 u88 88),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u78 Z291 78),Z4036,(R (R Z7677 u64 64) u88 88),(R u78 Z291 78)⟩,⟨Z1216,Z5437,Z1216,Z1216⟩,⟨Z1967,(R Z6356 u88 88),Z1967,Z1967⟩,⟨(R Z2861 u64 64),(R Z7147 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z4470,Z7761,(R u78 Z502 78)⟩,⟨Z1401,Z5550,Z1401,Z1401⟩,⟨Z2241,(R Z6624 u104 104),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7325,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4803,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1528 93),Z5668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6810 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3469,(R Z7506 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R (R Z7611 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1127,Z4993,Z1127,Z1127⟩,⟨Z1829,(R Z5868 u126 126),Z1829,Z1829⟩,⟨Z2734,Z6987,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z355 16),Z4080,(R Z7696 u64 64),(R u16 Z355 16)⟩,⟨Z1304,(R Z5462 u126 126),Z1304,Z1304⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6420 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2927 113),Z7222,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z560 u79 79),Z4534,Z7789,(R Z560 u79 79)⟩,⟨(R u20 Z1421 20),Z5580,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6712 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3245,Z7346,Z3245,Z3245⟩⟩,⟨⟨Z883,Z4833,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5704,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6829,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3538,Z7522,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,Z7547,(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4874 u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5757,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3864,(R Z7641 u88 88),(R Z192 u84 84)⟩,⟨Z1172,(R (R Z5022 u42 42) u106 106),Z1172,Z1172⟩,⟨Z1859,(R Z6056 u88 88),Z1859,Z1859⟩,⟨Z2802,(R Z7083 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4336,(R Z7722 u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨Z1348,(R Z5497 u126 126),Z1348,Z1348⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨Z3038,Z7259,Z3038,Z3038⟩⟩,⟨⟨Z581,(R (R Z4651 u42 42) u106 106),(R (R Z7817 u64 64) u104 104),Z581⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5618 u42 42) u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6766,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,Z7380,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3660,(R Z7568 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z1004 20),Z4954,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1762 u106 106),(R (R Z5797 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),(R Z6868 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3886,(R (R Z7662 u88 88) u104 104),(R u78 Z275 78)⟩,⟨Z1204,(R Z5052 u126 126),Z1204,Z1204⟩,⟨Z1928,(R Z6188 u88 88),Z1928,Z1928⟩,⟨Z2835,(R Z7112 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4394 u42 42) u106 106),(R Z7745 u104 104),(R Z455 u77 77)⟩,⟨Z1382,Z5533,Z1382,Z1382⟩,⟨Z2220,Z6576,Z2220,Z2220⟩,⟨(R u60 Z3062 60),Z7310,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4738,(R Z7848 u64 64),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z5646,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6797,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,Z7591,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4979,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,(R (R (R Z5845 u42 42) u106 106) u126 126),Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6931 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4046,(R (R Z7681 u64 64) u88 88),(R u15 Z308 15)⟩,⟨(R u20 Z1220 20),Z5442,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z1971 u104 104),(R Z6372 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2866 u64 64),Z7156,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4487 u42 42) u106 106),(R Z7770 u104 104),(R u15 Z519 15)⟩,⟨Z1407,Z5555,Z1407,Z1407⟩,⟨(R u60 Z2250 60),Z6644,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3180 u64 64),(R Z7334 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4809,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5675,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2495 49),Z6815,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,(R Z7510 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3816,Z7616,Z141⟩,⟨Z1139,(R Z5000 u126 126),Z1139,Z1139⟩,⟨Z1833,(R Z5984 u88 88),Z1833,Z1833⟩,⟨Z2750,(R Z7000 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z359,Z4098,Z7700,Z359⟩,⟨Z1322,Z5467,Z1322,Z1322⟩,⟨(R u103 Z2029 103),Z6436,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,(R Z7231 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z564 u79 79),(R Z4548 u126 126),(R Z7797 u104 104),(R Z564 u79 79)⟩,⟨(R u60 Z1426 60),(R (R Z5591 u42 42) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2297 45),(R Z6723 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3260,Z7351,Z3260,Z3260⟩⟩,⟨⟨Z926,Z4844,Z926,Z926⟩,⟨(R u93 Z1594 93),Z5720,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z6833,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7528,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7536,(R u1 Z5 1)⟩,⟨(R Z932 u84 84),Z4855,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1628 u64 64),(R (R Z5737 u42 42) u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),Z6839,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z172,Z3824,Z7625,Z172⟩,⟨(R Z1145 u88 88),Z5006,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1838,Z6004,Z1838,Z1838⟩,⟨Z2764,(R (R Z7015 u64 64) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z364 16),(R Z4116 u126 126),(R Z7707 u104 104),(R u16 Z364 16)⟩,⟨Z1330,(R (R Z5474 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2045,(R Z6456 u88 88),Z2045,Z2045⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7240 u104 104),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4564 u42 42) u106 106),(R Z7804 u104 104),(R u16 Z570 16)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5599,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2314 109),Z6743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3300,Z7357,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7553,(R u65 Z31 65)⟩,⟨(R u20 Z993 20),(R (R (R Z4887 u42 42) u106 106) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5770 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R Z6855 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R Z7646 u88 88),(R u65 Z226 65)⟩,⟨Z1190,(R (R Z5036 u42 42) u106 106),Z1190,Z1190⟩,⟨(R Z1867 u104 104),Z6084,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2818,Z7088,Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4354,(R Z7733 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1356,Z5505,Z1356,Z1356⟩,⟨Z2189,(R Z6532 u64 64),Z2189,Z2189⟩,⟨Z3045,(R Z7269 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z589,(R (R (R Z4667 u42 42) u106 106) u126 126),Z7825,Z589⟩,⟨(R u29 Z1473 29),Z5624,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6771 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3352,Z7388,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z7575 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z1009 20),Z4960,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1788 u39 39),Z5806,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6873 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z284 78),Z4006,(R Z7667 u88 88),(R u78 Z284 78)⟩,⟨Z1209,Z5425,Z1209,Z1209⟩,⟨Z1945,Z6240,Z1945,Z1945⟩,⟨Z2846,Z7125,Z2846,Z2846⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R (R Z4442 u42 42) u106 106),Z7751,(R (R Z485 u14 14) u42 42)⟩,⟨Z1389,(R Z5540 u126 126),Z1389,Z1389⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨(R (R u60 Z3073 60) u64 64),Z7315,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4744 u42 42) u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1501 29),Z5657,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2453 16),Z6803,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3427,Z7499,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7603,(R u65 Z115 65)⟩,⟨Z1111,Z4985,Z1111,Z1111⟩,⟨Z1822,(R Z5855 u126 126),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6971 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4064,(R (R Z7687 u64 64) u88 88),(R u103 Z333 103)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨(R u103 Z2015 103),Z6392,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2887 u104 104),Z7174,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z542,Z4512,(R (R Z7775 u64 64) u104 104),Z542⟩,⟨Z1412,(R (R Z5571 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u60 Z2262 60),Z6664,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3232 u64 64),(R Z7339 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4817,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R (R Z5691 u42 42) u106 106) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,Z7515,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R Z7540 u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z941 20),Z4863,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1654 u88 88),Z5743,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6843,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,Z3829,(R Z7633 u88 88),Z180⟩,⟨Z1155,Z5012,Z1155,Z1155⟩,⟨Z1846,Z6020,Z1846,Z1846⟩,⟨(R Z2781 u126 126),Z7029,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z368 16),Z4315,Z7712,(R u16 Z368 16)⟩,⟨Z1336,Z5480,Z1336,Z1336⟩,⟨Z2050,(R Z6472 u88 88),Z2050,Z2050⟩,⟨(R u60 Z3000 60),(R Z7247 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z574,(R (R Z4595 u42 42) u106 106),(R Z7808 u104 104),Z574⟩,⟨Z1442,Z5604,Z1442,Z1442⟩,⟨(R u109 Z2319 109),Z6753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7365,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,Z7558,(R u1 Z36 1)⟩,⟨(R u20 Z997 20),Z4894,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1736 u42 42),Z5778,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2587 49),(R Z6859 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3879,(R (R Z7651 u64 64) u88 88),(R Z244 u77 77)⟩,⟨(R Z1196 u88 88),(R (R Z5041 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1871,Z6120,Z1871,Z1871⟩,⟨Z2822,Z7092,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z426 1),(R Z4364 u126 126),Z7738,(R u1 Z426 1)⟩,⟨Z1360,Z5515,Z1360,Z1360⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,⟨(R Z3049 u124 124),(R Z7282 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z599,(R Z4688 u126 126),Z7834,Z599⟩,⟨(R u93 Z1484 93),(R (R (R Z5636 u42 42) u106 106) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6775,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3372,(R Z7394 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7579,(R u65 Z71 65)⟩,⟨Z1042,Z4965,Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z5813,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4023 u42 42) u106 106),(R Z7673 u88 88),(R u78 Z288 78)⟩,⟨(R u20 Z1213 20),Z5433,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1950,Z6288,Z1950,Z1950⟩,⟨Z2853,Z7140,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R Z4463 u126 126),Z7757,(R u78 Z496 78)⟩,⟨Z1394,Z5546,Z1394,Z1394⟩,⟨Z2238,(R Z6612 u104 104),Z2238,Z2238⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7319 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4750,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1507 29),Z5663,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),Z6807,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3463,(R Z7503 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R Z7607 u104 104),(R u65 Z125 65)⟩,⟨Z1119,Z4990,Z1119,Z1119⟩,⟨Z1826,(R Z5862 u126 126),Z1826,Z1826⟩,⟨(R u113 Z2720 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u79 79),Z4072,Z7692,(R Z347 u79 79)⟩,⟨(R u93 Z1292 93),Z5458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),Z6408,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7206,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z554,(R (R Z4527 u42 42) u106 106),Z7784,Z554⟩,⟨(R u60 Z1417 60),Z5576,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2277,Z6684,Z2277,Z2277⟩,⟨Z3237,Z7343,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4827,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5698,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z6825 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3528,Z7519,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7544 u104 104),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R (R Z4869 u42 42) u106 106),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5754 u42 42) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z6847 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3860,(R Z7638 u88 88),Z189⟩,⟨Z1169,Z5017,Z1169,Z1169⟩,⟨Z1853,Z6036,Z1853,Z1853⟩,⟨(R Z2786 u126 126),Z7054,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z372,Z4322,(R Z7717 u64 64),Z372⟩,⟨Z1345,(R (R Z5493 u42 42) u106 106),Z1345,Z1345⟩,⟨(R Z2054 u39 39),(R Z6488 u88 88),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u60 Z3009 60),Z7254,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4608,(R Z7813 u104 104),(R u16 Z578 16)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5613,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),Z6759,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7374 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7565 u64 64),(R u1 Z42 1)⟩,⟨(R u20 Z1001 20),(R Z4903 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1759 u106 106),(R Z5784 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z6863,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3883,(R (R Z7659 u64 64) u88 88),Z270⟩,⟨Z1200,Z5047,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6168 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2830 103),Z7101,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R Z7742 u104 104),(R u65 Z446 65)⟩,⟨Z1376,Z5526,Z1376,Z1376⟩,⟨Z2214,Z6564,Z2214,Z2214⟩,⟨(R u60 Z3056 60),Z7307,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z606,(R Z4732 u126 126),Z7844,Z606⟩,⟨(R u93 Z1489 93),Z5642,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R Z6794 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z7491,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7586,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z4974,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R (R (R Z5841 u42 42) u106 106) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R Z6893 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z293 78),(R Z4042 u126 126),(R Z7678 u88 88),(R u78 Z293 78)⟩,⟨Z1217,Z5438,Z1217,Z1217⟩,⟨Z1968,Z6360,Z1968,Z1968⟩,⟨(R Z2862 u64 64),(R Z7150 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4474,(R Z7762 u64 64),(R Z509 u106 106)⟩,⟨Z1402,(R (R Z5552 u42 42) u106 106),Z1402,Z1402⟩,⟨Z2242,(R (R Z6628 u64 64) u104 104),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7327,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4804,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5670 u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6811,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3495,(R Z7507 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,Z7612,(R u65 Z129 65)⟩,⟨Z1128,(R (R Z4995 u42 42) u106 106),Z1128,Z1128⟩,⟨Z1830,(R Z5871 u126 126),Z1830,Z1830⟩,⟨Z2736,Z6989,Z2736,Z2736⟩⟩,⟨⟨Z356,Z4088,(R Z7697 u104 104),Z356⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R (R u103 Z2026 103) u104 104),Z6424,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2933 113),(R Z7227 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z561 u79 79),Z4536,(R Z7790 u64 64),(R Z561 u79 79)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5587,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6713,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3246,Z7348,Z3246,Z3246⟩⟩,⟨⟨(R u20 Z894 20),Z4839,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1583 93),(R (R Z5710 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6830,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,(R Z7523 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7549,(R u65 Z27 65)⟩,⟨Z988,Z4875,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5759 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3866,(R (R Z7642 u64 64) u88 88),(R Z193 u84 84)⟩,⟨Z1173,Z5024,Z1173,Z1173⟩,⟨Z1860,Z6064,Z1860,Z1860⟩,⟨(R Z2810 u39 39),Z7084,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4343 u42 42) u106 106),Z7725,(R (R Z401 u80 80) u104 104)⟩,⟨Z1349,Z5498,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z6504 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,Z7260,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4655 u42 42) u106 106),Z7818,(R u16 Z582 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5619,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),(R Z6767 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z7381,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R Z7570 u88 88) u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z1005 20),Z4955,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1763 u106 106),(R (R Z5798 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),Z6869,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3974,(R (R Z7663 u88 88) u104 104),Z276⟩,⟨Z1205,(R Z5056 u126 126),Z1205,Z1205⟩,⟨Z1936,Z6192,Z1936,Z1936⟩,⟨Z2840,(R Z7113 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z459,Z4418,(R Z7746 u104 104),Z459⟩,⟨Z1383,(R (R Z5535 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u60 Z3066 60),Z7311,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4739,(R Z7852 u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5648 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R Z6798 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,Z7495,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7594,(R u1 Z101 1)⟩,⟨Z1091,Z4980,Z1091,Z1091⟩,⟨Z1818,(R (R Z5846 u42 42) u106 106),Z1818,Z1818⟩,⟨(R Z2677 u84 84),(R Z6947 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z323 u39 39),Z4047,(R Z7683 u88 88),(R Z323 u39 39)⟩,⟨Z1221,Z5443,Z1221,Z1221⟩,⟨(R Z1972 u104 104),Z6376,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2867,Z7158,Z2867,Z2867⟩⟩,⟨⟨Z522,Z4490,(R Z7771 u104 104),Z522⟩,⟨Z1408,(R (R Z5566 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u60 Z2252 60),Z6648,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3181 u64 64),(R (R Z7335 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z4811 u126 126),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1553,Z5679,Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R Z6817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,(R (R Z7511 u64 64) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3820,(R Z7617 u64 64),(R u20 Z158 20)⟩,⟨Z1140,Z5001,Z1140,Z1140⟩,⟨Z1834,Z5988,Z1834,Z1834⟩,⟨Z2752,Z7004,Z2752,Z2752⟩⟩,⟨⟨Z360,Z4100,Z7702,Z360⟩,⟨Z1323,Z5468,Z1323,Z1323⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,⟨Z2946,(R Z7232 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z565,Z4550,(R Z7798 u104 104),Z565⟩,⟨(R u20 Z1427 20),Z5592,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2299 45),Z6735,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3261,(R Z7352 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z927,(R Z4847 u126 126),Z927,Z927⟩,⟨(R Z1604 u79 79),(R (R Z5732 u42 42) u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2522,Z6834,Z2522,Z2522⟩,⟨Z3566,(R Z7530 u64 64),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7537,(R u1 Z13 1)⟩,⟨(R Z933 u84 84),(R Z4857 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1639,Z5738,Z1639,Z1639⟩,⟨(R u49 Z2529 49),(R Z6840 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z3825,(R Z7626 u64 64),Z174⟩,⟨(R Z1147 u88 88),Z5007,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1839,Z6008,Z1839,Z1839⟩,⟨Z2772,Z7017,Z2772,Z2772⟩⟩,⟨⟨Z365,Z4118,(R Z7709 u104 104),Z365⟩,⟨Z1331,Z5475,Z1331,Z1331⟩,⟨Z2046,(R Z6460 u88 88),Z2046,Z2046⟩,⟨(R (R Z2996 u106 106) u124 124),Z7241,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4566,(R Z7805 u104 104),(R u16 Z571 16)⟩,⟨(R u60 Z1432 60),(R (R Z5601 u42 42) u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2315 109),Z6745,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3310,(R Z7361 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7554,(R u65 Z32 65)⟩,⟨(R u20 Z994 20),(R (R Z4888 u42 42) u106 106),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1712,(R (R (R Z5772 u42 42) u106 106) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R Z6856 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R Z7647 u88 88),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z5037 u42 42) u106 106),Z1192,Z1192⟩,⟨Z1868,Z6092,Z1868,Z1868⟩,⟨(R u103 Z2819 103),Z7089,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z406,Z4356,Z7734,Z406⟩,⟨Z1357,(R Z5508 u126 126),Z1357,Z1357⟩,⟨Z2197,Z6536,Z2197,Z2197⟩,⟨(R Z3046 u124 124),(R (R Z7271 u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z593,(R (R (R Z4668 u42 42) u106 106) u126 126),(R Z7826 u64 64),Z593⟩,⟨(R u29 Z1474 29),(R (R Z5632 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,Z6772,Z2382,Z2382⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R Z7576 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z1013 20),Z4961,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1789,Z5807,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z6874,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,Z4009,(R Z7668 u88 88),Z285⟩,⟨Z1210,Z5426,Z1210,Z1210⟩,⟨Z1946,Z6272,Z1946,Z1946⟩,⟨Z2847,Z7126,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4443 u42 42) u106 106),(R Z7753 u64 64),(R u78 Z486 78)⟩,⟨Z1390,Z5542,Z1390,Z1390⟩,⟨Z2235,(R Z6600 u64 64),Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z7316,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),Z4745,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1502 29),Z5658,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6804,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3434,(R Z7500 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7604 u64 64),(R u65 Z116 65)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1823,Z5856,Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R (R Z6974 u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4066,Z7688,(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),Z5449,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z6396,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7177,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z546,Z4518,Z7776,Z546⟩,⟨Z1413,Z5572,Z1413,Z1413⟩,⟨(R Z2264 u42 42),Z6668,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3233 u64 64),(R Z7340 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4819 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5692 u42 42) u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2510 113),(R Z6822 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3514,Z7516,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z7541 u104 104),(R u65 Z20 65)⟩,⟨Z962,Z4864,Z962,Z962⟩,⟨(R Z1655 u80 80),(R Z5745 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6844,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3830,(R (R Z7635 u88 88) u104 104),Z182⟩,⟨Z1158,(R (R Z5014 u42 42) u106 106),Z1158,Z1158⟩,⟨Z1847,Z6024,Z1847,Z1847⟩,⟨(R Z2782 u126 126),(R Z7030 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z369,Z4318,Z7714,Z369⟩,⟨Z1337,(R (R Z5489 u42 42) u106 106),Z1337,Z1337⟩,⟨(R Z2051 u39 39),(R Z6476 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z3005 60),Z7248,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z575,(R (R Z4596 u42 42) u106 106),(R Z7809 u104 104),Z575⟩,⟨Z1445,(R (R Z5610 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u109 Z2320 109),Z6755,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3314 u126 126),(R Z7369 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,Z7559,(R u1 Z37 1)⟩,⟨(R u20 Z998 20),(R Z4896 u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1737 u42 42),Z5779,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2588 49),(R Z6860 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z3880,(R (R Z7652 u88 88) u104 104),Z247⟩,⟨(R Z1197 u88 88),Z5042,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6124 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2823 103),Z7093,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4366,Z7739,(R u65 Z434 65)⟩,⟨Z1368,Z5516,Z1368,Z1368⟩,⟨Z2210,Z6552,Z2210,Z2210⟩,⟨(R Z3050 u124 124),Z7284,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z600,Z4692,Z7835,Z600⟩,⟨(R u93 Z1485 93),(R (R Z5637 u42 42) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6776,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,(R Z7397 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7581,Z88⟩,⟨(R u29 Z1044 29),Z4967,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),(R Z5816 u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2645 60),(R Z6882 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z289,(R (R Z4024 u42 42) u106 106),(R Z7674 u88 88),Z289⟩,⟨(R u20 Z1214 20),Z5434,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1957,(R Z6292 u64 64),Z1957,Z1957⟩,⟨Z2856,(R Z7144 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z497 78),Z4466,(R Z7758 u64 64),(R u78 Z497 78)⟩,⟨Z1395,Z5547,Z1395,Z1395⟩,⟨Z2239,(R Z6616 u104 104),Z2239,Z2239⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7320 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4799,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1509 29),Z5666,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6808,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3464,(R (R Z7504 u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3771,(R Z7608 u104 104),(R u65 Z126 65)⟩,⟨Z1120,Z4991,Z1120,Z1120⟩,⟨Z1827,(R Z5864 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2726 113),Z6982,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z4074,Z7694,Z353⟩,⟨(R u93 Z1293 93),Z5459,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2023 103),Z6412,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),(R Z7207 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z558,(R (R Z4528 u42 42) u106 106),(R Z7786 u64 64),Z558⟩,⟨(R u20 Z1418 20),Z5577,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2286,Z6704,Z2286,Z2286⟩,⟨Z3242,Z7344,Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4828,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5700 u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2514 113),(R Z6826 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3531,Z7520,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7545 u64 64) u104 104),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),Z4870,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5755,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6848 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3861,(R Z7639 u88 88),(R Z190 u84 84)⟩,⟨Z1170,(R Z5019 u126 126),Z1170,Z1170⟩,⟨Z1854,Z6048,Z1854,Z1854⟩,⟨Z2787,(R Z7067 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z373 16),Z4326,Z7718,(R u16 Z373 16)⟩,⟨Z1346,Z5494,Z1346,Z1346⟩,⟨(R Z2055 u39 39),(R (R Z6492 u64 64) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z3018,(R Z7256 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4616 u126 126),(R Z7815 u104 104),Z579⟩,⟨(R Z1462 u124 124),(R Z5615 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6761,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3319,(R (R Z7376 u64 64) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7566 u64 64),(R u1 Z44 1)⟩,⟨(R u20 Z1002 20),Z4952,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1760 u106 106),(R Z5788 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),Z6864,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3884,(R (R Z7660 u88 88) u104 104),(R Z271 u14 14)⟩,⟨(R u20 Z1202 20),(R Z5049 u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6180,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7107 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R Z7743 u104 104),(R u65 Z447 65)⟩,⟨Z1380,Z5527,Z1380,Z1380⟩,⟨Z2217,(R Z6568 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R Z7308 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z607,Z4736,Z7846,Z607⟩,⟨(R u93 Z1490 93),Z5643,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6795,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,Z7492,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z4975,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),(R (R Z5842 u42 42) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2666,(R Z6916 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z296,(R Z4043 u126 126),(R Z7679 u88 88),Z296⟩,⟨(R u20 Z1218 20),Z5439,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1969,Z6364,Z1969,Z1969⟩,⟨(R Z2864 u64 64),Z7152,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z512,Z4476,(R Z7767 u64 64),Z512⟩,⟨Z1404,Z5553,Z1404,Z1404⟩,⟨(R u60 Z2248 60),Z6632,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7330,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z4806 u42 42) u106 106),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1531 93),(R (R Z5673 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6812,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,(R Z7508 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,Z7613,(R u65 Z130 65)⟩,⟨Z1131,Z4997,Z1131,Z1131⟩,⟨Z1831,Z5976,Z1831,Z1831⟩,⟨Z2748,(R Z6991 u64 64),Z2748,Z2748⟩⟩,⟨⟨Z357,(R (R Z4095 u42 42) u106 106),Z7698,Z357⟩,⟨Z1316,Z5464,Z1316,Z1316⟩,⟨(R (R u103 Z2027 103) u104 104),Z6428,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2934 113),(R Z7228 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z562,Z4538,(R Z7795 u64 64),Z562⟩,⟨(R u60 Z1423 60),Z5588,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2293 u124 124),(R Z6719 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3258,Z7349,Z3258,Z3258⟩⟩,⟨⟨(R u20 Z896 20),Z4840,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1590 93),Z5712,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6831 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3550,Z7524,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7550,(R u65 Z28 65)⟩,⟨(R u20 Z990 20),(R (R Z4883 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5760,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),Z6852,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3868,(R Z7643 u88 88),Z194⟩,⟨Z1174,Z5025,Z1174,Z1174⟩,⟨Z1864,(R Z6072 u104 104),Z1864,Z1864⟩,⟨(R Z2811 u39 39),Z7085,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4344 u42 42) u106 106),(R Z7726 u64 64),(R (R Z402 u88 88) u104 104)⟩,⟨Z1350,Z5499,Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z6508,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,(R Z7264 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4656 u42 42) u106 106),Z7820,(R u16 Z583 16)⟩,⟨(R u29 Z1468 29),Z5620,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z6768,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,(R Z7382 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R Z7571 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1006 20),Z4956,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1765,(R (R (R Z5800 u42 42) u106 106) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6870,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3976,(R (R Z7664 u88 88) u104 104),Z277⟩,⟨(R u20 Z1206 20),Z5420,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1937,Z6212,Z1937,Z1937⟩,⟨Z2841,(R Z7115 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z480 u14 14),Z4420,(R (R Z7747 u64 64) u104 104),(R Z480 u14 14)⟩,⟨Z1384,Z5536,Z1384,Z1384⟩,⟨Z2223,Z6584,Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R Z7312 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4740,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5652 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6799,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3417,Z7496,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7595,(R u1 Z102 1)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1819,(R (R (R Z5848 u42 42) u106 106) u126 126),Z1819,Z1819⟩,⟨(R (R Z2678 u84 84) u124 124),Z6948,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z329,Z4048,(R (R Z7684 u64 64) u88 88),Z329⟩,⟨Z1225,Z5444,Z1225,Z1225⟩,⟨(R Z1973 u104 104),Z6380,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R Z7162 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R Z7772 u104 104),(R u15 Z531 15)⟩,⟨Z1409,(R (R Z5567 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u60 Z2259 60),(R Z6652 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3182 u64 64),(R Z7336 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4812,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5687 u42 42) u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z6818 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z7512,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3821,Z7618,(R u20 Z160 20)⟩,⟨(R Z1142 u88 88),Z5002,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1835,Z5992,Z1835,Z1835⟩,⟨Z2754,(R Z7008 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u16 Z361 16),Z4102,Z7703,(R u16 Z361 16)⟩,⟨Z1325,Z5469,Z1325,Z1325⟩,⟨Z2042,Z6444,Z2042,Z2042⟩,⟨(R u60 Z2959 60),(R Z7233 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4552,(R Z7800 u104 104),(R u16 Z566 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5593,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2303 45),(R Z6736 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3263,Z7353,Z3263,Z3263⟩⟩,⟨⟨Z929,Z4849,Z929,Z929⟩,⟨Z1606,(R (R Z5733 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6835,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3568,(R Z7531 u104 104),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35089 ok35089)
