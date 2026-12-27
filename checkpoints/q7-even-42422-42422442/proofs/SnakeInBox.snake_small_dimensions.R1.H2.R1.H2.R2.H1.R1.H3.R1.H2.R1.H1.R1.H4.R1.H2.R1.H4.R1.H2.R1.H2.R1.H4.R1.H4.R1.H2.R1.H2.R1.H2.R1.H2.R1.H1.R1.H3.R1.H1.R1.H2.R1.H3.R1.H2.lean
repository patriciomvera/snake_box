import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25737 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842204) (lf 57349) (lf 57349)) (node (lf 819750800901554310) (lf 139650057355316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 1130531063107223622) (lf 14430036103) (lf 14430036103)) (node (lf 62129856946225) (lf 7969885242734605287460) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731907719) (lf 8855211853688846254096) (lf 9731907719) (lf 9731907719)) (node (lf 7010555477762724118670) (lf 1008901980485746734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415303) (lf 675614716265152520) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 7969885253729721565240) (lf 7047159865) (lf 7047159865))) (node (node (lf 5435957257) (lf 8264952076524132401176) (lf 5435957257) (lf 5435957257)) (node (lf 103915996881045) (lf 1062934733338279944) (lf 103915996881045) (lf 103915996881045)) (node (lf 8523620447) (lf 675618014800035854) (lf 8523620447) (lf 8523620447)) (lf 3260685)) (node (node (lf 1677893641) (lf 864790088797028380) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 1062934734277804054) (lf 1400987) (lf 1400987)) (node (lf 7986798631) (lf 9076861015148939018260) (lf 7986798631) (lf 7986798631)) (lf 3424597))) (node (node (node (lf 1335443) (lf 1008900885470511148) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 138552156323916) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 138005084799056) (lf 13758980235) (lf 13758980235)) (node (lf 141303419347121) (lf 1153040262869221412) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 24740957888523) (lf 1134986279256752144) (lf 24740957888523) (lf 24740957888523)) (node (lf 11215908654132681342992) (lf 9372080995515052818484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348761) (lf 7969822176946659196936) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852565098911132447113276) (lf 1153051259327840312) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013707411) (lf 7896125281440327368728) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1130500272888872972) (lf 101717107957927) (lf 101717107957927)) (node (lf 141302345490649) (lf 828740402130911246) (lf 141302345490649) (lf 141302345490649)) (lf 3178789)) (node (node (lf 119309428007061) (lf 105558753935388) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 1107975678689460260) (lf 16980123837) (lf 16980123837)) (node (lf 16175145189) (lf 9076545764274534137878) (lf 16175145189) (lf 16175145189)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 684626313834856464) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 7527055302971760164908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 140753058881640) (lf 14966907023) (lf 14966907023)) (node (lf 68727329169461) (lf 9076861025044543668262) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7527046280383705464964) (lf 1143997876691763224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 8265105227498765598796) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1007699) (lf 6493893502061884063756) (lf 1007699) (lf 1007699)) (node (lf 9408965512754617893054) (lf 1044953867785797712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810731505810817156) (lf 9372080980121890029592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 140747891376140) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 675621313334919188) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 794653) (lf 139646433132572) (lf 794653) (lf 794653)) (node (lf 12953575599) (lf 1130537658029604902) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 1107967979624726550) (lf 132507057823917) (lf 132507057823917)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 94567664025616) (lf 13355786375) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 9298077842039919706156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 6493884492663606050824) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323383) (lf 140749300170800) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1140973581) (lf 7895981166252251250712) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 129752774959212) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 9076626823570268815372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 9003056061838852423768) (lf 3187075) (lf 3187075))) (node (node (lf 819738705199775878) (lf 918828887084204060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105565532881048) (lf 1130500273425743892) (lf 105565532881048) (lf 105565532881048)) (node (lf 1908965) (lf 828743700665794580) (lf 1908965) (lf 1908965)) (lf 3408193)) (node (node (lf 1466531) (lf 131952938975276) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151792) (lf 1098975076504469552) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13503521126143666995246) (lf 7305703376888051138596) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 89619861569552)))) (node (node (node (node (lf 548869) (lf 12080930868) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630345) (lf 1130534361642156102) (lf 1630345) (lf 1630345)) (node (lf 62129722695761) (lf 1153030367264423972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268778629) (lf 9297969740255699828752) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715618958) (lf 864790090139303988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804116066455) (lf 1153003977105915912) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693417238545760312) (lf 1044936275599687736) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 97316511015053) (lf 7896026202248525037592) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 1130537656016338952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1040479) (lf 7305649321597894688782) (lf 1040479) (lf 1040479)) (lf 3162391)) (node (node (lf 48929945329673) (lf 1008905279020367900) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 828752501791981604) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 1153055654958497812) (lf 15638257863) (lf 15638257863)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 1008905283517022260) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 16107044948) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1062968269717995608) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 9076843009546522525732) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 42334217707533) (lf 10200776728) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 1008906378532257846) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973385241) (lf 972852292208951304) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513899808129212) (lf 1153055657374416952) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1220629) (lf 963853888913047576) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1130512367516958732) (lf 101717107859607) (lf 101717107859607)) (node (lf 1153045214564942040) (lf 9076626824669780443150) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162407)) (node (node (lf 972878684850667668) (lf 1135012667535654940) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 1130504672680280102) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 8560081966206000955414) (lf 15906726059) (lf 15906726059)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 9371630615761105649680) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 7527082324569524437036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855441318030) (lf 1130537662727225452) (lf 130855441318030) (lf 130855441318030)) (node (lf 1135041812513980596) (lf 8781478938181588418608) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 9372026965513663807564) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 9076473701182937939980) (lf 1810635) (lf 1810635)) (node (lf 141304358904033) (lf 1108004263508508752) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3691192343) (lf 12214255644) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 792718756098211854) (lf 3825655833) (lf 3825655833)) (node (lf 1990891) (lf 1153003977911222292) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 532497) (lf 1144031961552699420) (lf 532497) (lf 532497)) (node (lf 17114325167) (lf 1130504673351368752) (lf 17114325167) (lf 17114325167)) (node (lf 139104127590573) (lf 8707908120375079010326) (lf 139104127590573) (lf 139104127590573)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 8855446056262632734764) (lf 97318524510351) (lf 97318524510351)) (node (lf 64327403610133) (lf 1152999579059339272) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050111280234678) (lf 9076770958549554233392) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 26939175854089) (lf 9371720692151699734552) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337380) (lf 738675560167014408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8389402717) (lf 1107962482066587660) (lf 8389402717) (lf 8389402717)) (node (lf 3449251) (lf 9076870059731589120088) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198214) (lf 1080958476085461020) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104751533025017898) (lf 1130531059751780372) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15906676901) (lf 891794095449096212) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 10773348927598900822020) (lf 105564793733166) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1876173) (lf 140749300785200) (lf 1876173) (lf 1876173)) (node (lf 16175194343) (lf 8707655926492527198244) (lf 16175194343) (lf 16175194343)) (lf 819744752043212816)))) (node (node (node (node (lf 1138821) (lf 1335380) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 12885590080) (lf 11611234443) (lf 11611234443)) (node (lf 1908953) (lf 140750777180230) (lf 1908953) (lf 1908953)) (node (lf 13577312605488510795824) (lf 1071946878650286116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9814001136676590682123) (lf 864770298930003984) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 62125695688749) (lf 8855355988668131672116) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 6789194527430081380360) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 8560262128882793775160) (lf 2089211) (lf 2089211))) (node (node (lf 79724123619464) (lf 9371765728147973521432) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 698136016963354636) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 8707601871202370748430) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 48932092846089) (lf 864791188308672540) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 137999715794980) (lf 4094074925) (lf 4094074925)) (node (lf 16040911015) (lf 738672807629848598) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 1135007172595253302) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 131955757547606) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 1130538760896692312) (lf 15906480331) (lf 15906480331)) (node (lf 16443662547) (lf 1153055656032239652) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 819738698689249304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 9372026953419035902006) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622509721) (lf 1107960283043332104) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544902398014) (lf 1071965570347958342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46731190542357) (lf 1143997876692221976) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 1130531059214909452) (lf 135802505322663) (lf 135802505322663)) (node (lf 843877) (lf 8560262105793049591822) (lf 843877) (lf 843877)) (lf 3375405)) (node (node (lf 1269899) (lf 1008918473160097820) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 137999850012710) (lf 8523358271) (lf 8523358271)) (node (lf 1941613) (lf 828744800177422358) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 810727101253779472) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 9297969755648862617644) (lf 61026184060971) (lf 61026184060971)) (node (lf 62128917192781) (lf 140753327317100) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554908639412) (lf 891809488611885104) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9731956875) (lf 131951596797976) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 1135039055815114836) (lf 12282388627) (lf 12282388627)) (node (lf 1827019) (lf 792710505600253964) (lf 1827019) (lf 1827019)) (node (lf 141304224686273) (lf 1099005860212703312) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 84023517546404981246148614) (lf 14362001436) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 972862741193359374) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876069) (lf 747678907372978196) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 4362313753) (lf 1135039055815114780) (lf 4362313753) (lf 4362313753)) (node (lf 11806208975238779568176) (lf 138000521101360) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8855504637150434525356) (lf 9076861016248450646038) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879316) (lf 666607517010395144) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913369) (lf 8781713125362212110384) (lf 7986913369) (lf 7986913369))) (node (node (lf 44533509398543) (lf 783709903683698712) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025331) (lf 1130500272620437512) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241820701) (lf 9002983962463372509196) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9076897090125446414440) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 819750793317302300) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1130538756333289492) (lf 1548443) (lf 1548443)) (node (lf 1892455) (lf 1062930883168305172) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 1026919682161262724) (lf 131953073193006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 1130531062167699512) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 1153018272636338212) (lf 17114718443) (lf 17114718443)) (lf 1144003925214478352)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557845958792) (lf 138004279394384) (lf 127557845958792) (lf 127557845958792)) (node (lf 141303419363561) (lf 8560262117887677497380) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476787339) (lf 8855355968876922372112) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605713) (lf 8265105214304626065460) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287348821) (lf 8781442887394336833544) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347548) (lf 9003056044246666379320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 96766755176584) (lf 8855301930079440338968) (lf 96766755176584) (lf 96766755176584)) (node (lf 65424767508503) (lf 738675560435449868) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338129) (lf 1153011674090078222) (lf 6510338129) (lf 6510338129)) (lf 3440927)) (node (node (lf 101715094462601) (lf 1008906378532012060) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1062939682415673380) (lf 8389107757) (lf 8389107757)) (node (lf 9076870068535266164902) (lf 8781388851895389683734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 1122437) (lf 83572547584016) (lf 1122437) (lf 1122437)) (node (lf 103915728511117) (lf 139653010145376) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 1130534363923857512) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 972868784883367974) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 963853888912588824) (lf 112709673787525) (lf 112709673787525)) (node (lf 132503030833297) (lf 8265105220901695832128) (lf 132503030833297) (lf 132503030833297)) (node (lf 778333) (lf 9003074032256896827400) (lf 778333) (lf 778333)) (node (lf 141304358887647) (lf 9002983994349209714758) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99516071190661) (lf 9371909843336049639448) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 1098963530625744908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843843) (lf 9076842997451894620174) (lf 843843) (lf 843843)) (lf 3359023)) (node (node (lf 1288081174635397134) (lf 117653516222492) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 516143) (lf 1130533259983028262) (lf 516143) (lf 516143)) (node (lf 68726792233005) (lf 1153030366324899862) (lf 68726792233005) (lf 68726792233005)) (lf 3424633))) (node (node (node (lf 4765048839) (lf 79170474573840) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 918828887621337132) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271052884082704) (lf 140753461534830) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7986798679) (lf 1044931877553176624) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222795) (lf 6641602569237720039448) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 9298240000213807661152) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 7969822179145682452492) (lf 2056403) (lf 2056403)) (node (lf 1157564759124345024) (lf 1108015258624950352) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 118207768879239) (lf 17046683676) (lf 118207768879239) (lf 118207768879239)) (node (lf 105565532897460) (lf 1107970730014720014) (lf 105565532897460) (lf 105565532897460)) (node (lf 7315693605) (lf 8560081965106489327636) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 319523) (lf 105564659515436) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 1130531061630828592) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 6494001601647080685604) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 1188963496369373188) (lf 6420241635954756255760) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384971407) (lf 9371765740242601426990) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254295) (lf 1153002877594271752) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 1153052358302613552) (lf 7986683961) (lf 7986683961))) (node (node (lf 3288473613) (lf 9371729699350954491928) (lf 3288473613) (lf 3288473613)) (node (lf 134702859493557) (lf 85221278613512) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101305037) (lf 9076861010750892507148) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1153056760375722092) (lf 3326217) (lf 3326217))) (node (node (lf 5972893719) (lf 1008901980485435420) (lf 5972893719) (lf 5972893719)) (node (lf 1564827) (lf 792718756635082774) (lf 1564827) (lf 1564827)) (node (lf 7047274535) (lf 9002983966861419020308) (lf 7047274535) (lf 7047274535)) (lf 3293521)) (node (node (lf 10847144907794593103878) (lf 12080283700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 1130537659237564472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9372026984762366017710) (lf 8560118002699601379364) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 95668450738204))))) (node (node (node (node (node (lf 90117) (lf 131952334995484) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 105565330604086) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430036103) (lf 1062958374113345606) (lf 14430036103) (lf 14430036103)) (node (lf 62129856913489) (lf 8560181053094384680996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268778631) (lf 9297933711458680799248) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715651750) (lf 1080959575597416494) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 7969669054559328321544) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 8560181064089500958776) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 44533509398537) (lf 9297969744653746339864) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 1071941932593037320) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 6125057700878335901710) (lf 794719) (lf 794719)) (lf 3162383)) (node (node (lf 3825410069) (lf 918833285130780700) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 1071941933532561430) (lf 2056363) (lf 2056363)) (node (lf 6912794663) (lf 1153051256911921172) (lf 6912794663) (lf 6912794663)) (lf 3539285))) (node (node (node (lf 729663413244969092) (lf 1080958479508570156) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925323) (lf 138005219033168) (lf 1925323) (lf 1925323)) (node (lf 141303419314353) (lf 8707908128071660404772) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42333143932939) (lf 8265105194513416765456) (lf 42333143932939) (lf 42333143932939)) (node (lf 11216124826914795126800) (lf 7896071254737473241142) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973401625) (lf 8707691939896383438856) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719085) (lf 9003083065844430651448) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 8855355973274968883224) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 828747552983023628) (lf 101717107957911) (lf 101717107957911)) (node (lf 141302345474265) (lf 7969822180245194080270) (lf 141302345474265) (lf 141302345474265)) (lf 3195173)) (node (node (lf 119309428007049) (lf 963875879145439260) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 140748495478820) (lf 12685058221) (lf 12685058221)) (node (lf 131957033582820) (lf 7305703369191469744150) (lf 131957033582820) (lf 131957033582820)) (lf 3342697))) (node (node (node (lf 1220741) (lf 7895891089861657165840) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 783720898799976492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 1071986464089030764) (lf 16040648847) (lf 16040648847)) (node (lf 139104664576181) (lf 7969822198936891752496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918828891648401546) (lf 95667712540696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080969475564880016) (lf 8855446073854818779212) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765696389844770111562) (lf 639588118269378572) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141304359002353) (lf 1062968266563715152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 98966046916740) (lf 11543085084) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813337) (lf 698140415144149006) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925351) (lf 7969669061156398088212) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 204817) (lf 1008923970718318620) (lf 204817) (lf 204817)) (node (lf 17114341567) (lf 1130538757541249062) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091597) (lf 140747555340310) (lf 139104396091597) (lf 139104396091597)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 9371864818334892130348) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 630578719991365640) (lf 14430134419) (lf 14430134419)) (node (lf 140204310192311) (lf 8560262124484747264048) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26939175854093) (lf 8264916047727113371672) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638464533) (lf 698134917183275016) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 9076689873965052117004) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 9076843038133824847960) (lf 3195139) (lf 3195139))) (node (node (lf 963853893275631750) (lf 94563637493788) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499755) (lf 1130512368053829652) (lf 499755) (lf 499755)) (node (lf 15638241445) (lf 7969822183543728963604) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 1130537658700693552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140203907735787) (lf 792723699739787300) (lf 140203907735787) (lf 140203907735787)) (lf 10939924496)))) (node (node (node (node (lf 90119) (lf 12215148598) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 15638143175) (lf 1130537660177088582) (lf 15638143175) (lf 15638143175)) (node (lf 62129722695729) (lf 972867685371740196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268844169) (lf 9297978747454954586128) (lf 10268844169) (lf 10268844169)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 6493992579054663139336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1098979471933440056) (lf 1024123) (lf 1024123))) (node (node (lf 97316511015049) (lf 8264961083723387158552) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002839869819446395028) (lf 1107970729612066824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321431) (lf 738668409583337486) (lf 15101321431) (lf 15101321431)) (lf 3277079)) (node (node (lf 3825410057) (lf 1080962874132037660) (lf 3825410057) (lf 3825410057)) (node (lf 4362575925) (lf 891802896575283236) (lf 4362575925) (lf 4362575925)) (node (lf 15638257831) (lf 6493992586751244533782) (lf 15638257831) (lf 15638257831)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 1080962877555081268) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 16912449620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 1130533263338471512) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011731804336) (lf 1153049058962374692) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 42334217805837) (lf 774702701744455704) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524526737) (lf 8265105215404137693238) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510288921) (lf 1062924286098538504) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 972886377069412422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15944596496403) (lf 1008889885857841176) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 85221547048972) (lf 135802102669479) (lf 135802102669479)) (node (lf 140752589668572) (lf 891790796914212878) (lf 140752589668572) (lf 140752589668572)) (lf 3227943)) (node (node (lf 972878684850667656) (lf 1144019866924613660) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592311) (lf 891803996086911014) (lf 4362592311) (lf 4362592311)) (node (lf 16040943819) (lf 8707655918795945803798) (lf 16040943819) (lf 16040943819)) (lf 3342703))) (node (node (node (lf 1543577607) (lf 9663905808) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 810742496564248620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130856783528078) (lf 1108015261108060268) (lf 130856783528078) (lf 130856783528078)) (node (lf 138554908754100) (lf 9002839867066505691184) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 3154255887) (lf 10201235480) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 9372081008709192351820) (lf 12282405043) (lf 12282405043)) (node (lf 2056413) (lf 6493992581253686394892) (lf 2056413) (lf 2056413)) (node (lf 141304358904001) (lf 140751984590928) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 5838675991) (lf 12885426204) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 891797947900542990) (lf 4362543157) (lf 4362543157)) (node (lf 1925283) (lf 6493992585651732906004) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 794641) (lf 1080987063388209180) (lf 794641) (lf 794641)) (node (lf 1144019871287656622) (lf 891809493645049904) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 139104127393965) (lf 8781695096670051434518) (lf 139104127393965) (lf 139104127393965)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 112159850332176) (lf 13355901063) (lf 13355901063)) (node (lf 131403519221931) (lf 9298167914032467279916) (lf 131403519221931) (lf 131403519221931)) (node (lf 12544308438262711230546) (lf 5534689829625983565832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1112522164304265398) (lf 8707908134668730171440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361898505) (lf 6641611576436974796824) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 747682759421771784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321693) (lf 140746884251660) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 9076897081329353392216) (lf 3514795) (lf 3514795))) (node (node (lf 963870385950048390) (lf 1135001672419213340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1062934734143586324) (lf 1564861) (lf 1564861)) (node (lf 2007269) (lf 8560181044298291658772) (lf 2007269) (lf 2007269)) (lf 3227975)) (node (node (lf 99517413499013) (lf 112161863598126) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679493) (lf 1130512370469748792) (lf 1679493) (lf 1679493)) (node (lf 17114734831) (lf 8781442902787499622436) (lf 17114734831) (lf 17114734831)) (lf 864780748316999696)))) (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 117660629778496) (lf 15772000427) (lf 15772000427)) (node (lf 1777801) (lf 118757658394704) (lf 1777801) (lf 1777801)) (node (lf 132507192107241) (lf 1098968476817162276) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 8265006115321614434320) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 9298077846437966217268) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061472918) (lf 792708306576998408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 8707836081472738623544) (lf 2056435) (lf 2056435))) (node (node (lf 792713258540826760) (lf 864774696976515096) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339772796967) (lf 698139315498287116) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114587351) (lf 8781388847497343172622) (lf 17114587351) (lf 17114587351)) (lf 3522845)) (node (node (lf 84122774184073) (lf 918834384642424860) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074909) (lf 972867689868099620) (lf 4094074909) (lf 4094074909)) (node (lf 16577781959) (lf 7969732112650693017622) (lf 16577781959) (lf 16577781959)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1008911880586788928) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511141) (lf 139652339056726) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980237) (lf 1062977065811017832) (lf 13758980237) (lf 13758980237)) (node (lf 16577880275) (lf 9076590809066900946982) (lf 16577880275) (lf 16577880275))) (node (node (lf 95117487743115) (lf 864774695634042904) (lf 95117487743115) (lf 95117487743115)) (node (lf 132503030849681) (lf 963875879145603136) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564384921) (lf 140746615816200) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 1098987168514834502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801155093) (lf 8265105198911463276568) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 1062934733606715404) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 9002983963562884136974) (lf 876645) (lf 876645)) (lf 3391789)) (node (node (lf 1946329101) (lf 1080976068271767580) (lf 1946329101) (lf 1946329101)) (node (lf 4228309039) (lf 1044926383417786406) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930637) (lf 7969822184643240591382) (lf 68727060930637) (lf 68727060930637)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 819734300642738192) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 9371756731943835041836) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 1099009161364930670) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 7969885249331675054128) (lf 2023543) (lf 2023543))) (node (node (lf 96216999387271) (lf 138548666662936) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308953267) (lf 9298167937122211463254) (lf 16308953267) (lf 16308953267)) (node (lf 2056415) (lf 7969786150348663422988) (lf 2056415) (lf 2056415)) (node (lf 141304224555201) (lf 1108013059601662032) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100615582834835) (lf 15033171996) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1044920335231418382) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315726437) (lf 9002758786880050085908) (lf 7315726437) (lf 7315726437)) (lf 3522871)) (node (node (lf 4362313745) (lf 1144046255204073500) (lf 4362313745) (lf 4362313745)) (node (lf 141300197744817) (lf 972874286937866288) (lf 141300197744817) (lf 141300197744817)) (node (lf 9298240007368015970476) (lf 1153051257046138902) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 131951059927056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015240155279) (lf 8264952088618760306734) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 7969660047360073564168) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 9003074054247129382960) (lf 7986913337) (lf 7986913337))) (node (node (lf 1140957193) (lf 7895990173451506008088) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573477) (lf 1130504670667014152) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 9076770938758344933388) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 9076870070726705397868) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 918829986595848220) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 738675561106538518) (lf 2056381) (lf 2056381)) (node (lf 7449944167) (lf 1071938082557263892) (lf 7449944167) (lf 7449944167)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 138550143057966) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387742274) (lf 1130533261190987832) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 17114718439) (lf 7305739405685070168100) (lf 17114718439) (lf 17114718439)) (lf 10939990040)))) (node (node (node (node (lf 1335431) (lf 17046986878) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 129752774836304) (lf 1663051) (lf 1663051)) (node (lf 132507192074417) (lf 8781623046772594769956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 9298077826646756917264) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446957) (lf 9298167918430513791028) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401685) (lf 9076590792574226530312) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050675347516) (lf 9076843020541638803512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 9298023787849274884120) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 747682759690207244) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321753) (lf 747675608838094862) (lf 6510321753) (lf 6510321753)) (lf 3490079)) (node (node (lf 119307280507017) (lf 1135007169977434140) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 1071946881670430756) (lf 8389107741) (lf 8389107741)) (node (lf 1908841) (lf 9076536757075279380502) (lf 1908841) (lf 1908841)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 6641512492847125954576) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097464460) (lf 1130537662458789992) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389566549) (lf 1107976775717748774) (lf 8389566549) (lf 8389566549))) (node (node (lf 112711552868493) (lf 1008889885857382424) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607889) (lf 9371909865326282195008) (lf 132504104607889) (lf 132504104607889)) (node (lf 761939) (lf 9076861008551869251592) (lf 761939) (lf 761939)) (node (lf 9445881521099734106334) (lf 9003056051943247773766) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810731505810817156) (lf 9371954879332323426328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076626847213796245654) (lf 1130537656284774412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892581) (lf 9076861011850404134926) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 237593) (lf 123151745450012) (lf 237593) (lf 237593)) (node (lf 8523341871) (lf 1071947981182058534) (lf 8523341871) (lf 8523341871)) (node (lf 110016382146554406048989228) (lf 972859988790345750) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251))) (node (node (node (lf 9597689991) (lf 1008885487810871312) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 7896125292435443646508) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890756624) (lf 1130538762775740532) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7986667575) (lf 1062946276331094064) (lf 7986667575) (lf 7986667575))) (node (node (lf 783705509597364358) (lf 7084324427007554584600) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 9372081019704308629600) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728667) (lf 8560117989505461846028) (lf 1728667) (lf 1728667)) (node (lf 1157564759124213952) (lf 1108016358136594512) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 118209782161559) (lf 783720896249823260) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 738675560972320788) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7852564517) (lf 8707655917696434176020) (lf 7852564517) (lf 7852564517)) (lf 3473723)) (node (node (lf 1351843) (lf 112161729380396) (lf 1351843) (lf 1351843)) (node (lf 869299194305118384) (lf 1062946279485440048) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69826572574767) (lf 747687703466000420) (lf 69826572574767) (lf 69826572574767)) (lf 3506559))) (node (node (node (lf 1188963496839159814) (lf 7527046280379342618640) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 131404458746023) (lf 9371810776238875213870) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426780905495) (lf 6124994647185017716744) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597337) (lf 1153055656837546032) (lf 7852597337) (lf 7852597337))) (node (node (lf 5435957261) (lf 7084360455804573614104) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1130522262853320712) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980386013) (lf 1153052355886694412) (lf 16980386013) (lf 16980386013)) (node (lf 3522827) (lf 1153056760509939822) (lf 3522827) (lf 3522827))) (node (node (lf 31337759301641) (lf 1080959575597105180) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 891797948437413910) (lf 2056383) (lf 2056383)) (node (lf 7449927751) (lf 8707908119275567382548) (lf 7449927751) (lf 7449927751)) (lf 3342673)) (node (node (lf 10847144912192639614982) (lf 123157382692916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1761479) (lf 108862053679174) (lf 1761479) (lf 1761479)) (node (lf 1974385) (lf 9002839860469435924516) (lf 1974385) (lf 1974385)) (lf 98966985670684))))) (node (node (node (node (node (lf 155653) (lf 11544059948) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1777863) (lf 1130533262130511942) (lf 1777863) (lf 1777863)) (node (lf 62129856913457) (lf 9002902910864219226148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122371432581) (lf 9371720687753653223440) (lf 84122371432581) (lf 84122371432581)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 8707538817509052563464) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 9002902921859335503928) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5436219409) (lf 9371756720948718764056) (lf 5436219409) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523604055) (lf 6493992582353198022670) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 5972893717) (lf 98961684070428) (lf 5972893717) (lf 5972893717)) (node (lf 2056347) (lf 747687708499165220) (lf 2056347) (lf 2056347)) (node (lf 16040927463) (lf 1153052356423565332) (lf 16040927463) (lf 16040927463)) (lf 3359063))) (node (node (node (lf 1089541) (lf 1135001675037114412) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 14362001492) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663115) (lf 1044953871208480856) (lf 1663115) (lf 1663115)) (node (lf 1153054011731837160) (lf 8781695104366632828964) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 24740957921293) (lf 8855446040869469945872) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124835161333678096) (lf 9371810780636921724982) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510288981) (lf 9002839845076273135624) (lf 6510288981) (lf 6510288981)) (node (lf 9445872513900345131196) (lf 1153052358839484472) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161207443) (lf 9298077831044803428376) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 1130504670935449612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564942040) (lf 8560117990604973473806) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227941)) (node (node (lf 828746454143238280) (lf 1008911876090232860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 792724804284579878) (lf 16980091061) (lf 16980091061)) (node (lf 7449976939) (lf 792716003158392854) (lf 7449976939) (lf 7449976939)) (lf 3244397))) (node (node (node (lf 1351813) (lf 8264825971336519286800) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 7895990184446622285868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783528134) (lf 1130534364192292972) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104664461493) (lf 8560118009296671146032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918828891447050372) (lf 98966247473176) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564863632) (lf 9298167931624653324364) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1827037) (lf 666609716033650700) (lf 1827037) (lf 1827037)) (node (lf 141304359002337) (lf 1071975465952673872) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 98966248267908) (lf 11677319196) (lf 98966248267908) (lf 98966248267908)) (node (lf 3825655861) (lf 738675560569667598) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 8707538824106122330132) (lf 1990887) (lf 1990887)) (lf 3309873)) (node (node (lf 532505) (lf 1080981565829988380) (lf 532505) (lf 532505)) (node (lf 12819292335) (lf 140748629696550) (lf 12819292335) (lf 12819292335)) (node (lf 139104396091565) (lf 8707836062781040951318) (lf 139104396091565) (lf 139104396091565)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 98965710602256) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 1008900880974118956) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309182611) (lf 6493893499862860808200) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280365782) (lf 8707836077074692112432) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 44531361898509) (lf 8855211858086892765208) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 698136016694919176) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 972854491232206860) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 9003074076237361938520) (lf 3219847) (lf 3219847))) (node (node (lf 963870386017198226) (lf 963864884028997660) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516147) (lf 85222083919892) (lf 516147) (lf 516147)) (node (lf 16443613413) (lf 8707691946493453205524) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 10773132750418740527108) (lf 139649520484396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620096901296) (lf 1107982275759226928) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175194347) (lf 7969786163542802956324) (lf 16175194347) (lf 16175194347)) (lf 774698305241579536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12886237248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 14564253833) (lf 1107994370387132486) (lf 14564253833) (lf 14564253833)) (node (lf 62129722499121) (lf 1044925280483409956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 684626317392527492) (lf 9371765723749927010320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416622125) (lf 9298023803242437673012) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 738665111048454152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1107986671322398776) (lf 1040507) (lf 1040507))) (node (node (lf 97316510998665) (lf 8855256894083166552088) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857884217955877012) (lf 1130538755527983112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843423) (lf 7969732108252646506510) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 5972893705) (lf 1135006070465789980) (lf 5972893705) (lf 5972893705)) (node (lf 4362575917) (lf 1130512369127571492) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 6789140491931134230550) (lf 16577847527) (lf 16577847527)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 1135006073083625524) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 17046683732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 1071975468972752984) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011597586608) (lf 9003074047650059616292) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 80999653353768227677749252) (lf 783709901133414424) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030849709) (lf 8855401025763917086774) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210438565912) (lf 1071931485487497224) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2089087) (lf 1044943972181082182) (lf 2089087) (lf 2089087))) (node (node (lf 46731190509587) (lf 1080947480969510936) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 972862741059141644) (lf 135802102669463) (lf 135802102669463)) (node (lf 140752589668568) (lf 972855590743834638) (lf 140752589668568) (lf 140752589668568)) (lf 3309863)) (node (node (lf 972878684850651272) (lf 112155823800348) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592303) (lf 1130512369261789222) (lf 4362592303) (lf 4362592303)) (node (lf 16040943787) (lf 8781442895090918227990) (lf 16040943787) (lf 16040943787)) (lf 3375473))) (node (node (node (lf 2617319431) (lf 774698303697944592) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 8264952087519248678956) (lf 1433647) (lf 1433647)) (node (lf 130856783495310) (lf 1108015258960576620) (lf 130856783495310) (lf 130856783495310)) (node (lf 134706416615604) (lf 9076626843361478115376) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9961448974183116652550) (lf 117657945423896) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 1135030259721961556) (lf 12148170899) (lf 12148170899)) (node (lf 1810587) (lf 738667310071709708) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 1062977062656868432) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3691175955) (lf 13690830876) (lf 3691175955) (lf 3691175955)) (node (lf 3825639449) (lf 1130512367651176462) (lf 3825639449) (lf 3825639449)) (node (lf 1990819) (lf 738671708118220820) (lf 1990819) (lf 1990819)) (lf 3408183)) (node (node (lf 794689) (lf 1135030259721961500) (lf 794689) (lf 794689)) (node (lf 1581121) (lf 1130512369932877872) (lf 1581121) (lf 1581121)) (node (lf 9298240007368016167116) (lf 1153049058022850582) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 9664364560) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155303) (lf 9371954890327439704108) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544200349672429731860) (lf 6493920521460625080328) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144050110474928310) (lf 8781695110963702595632) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 3288473615) (lf 7084333434206809341976) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1130494775062216712) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241820749) (lf 8560262104693537964044) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 8781713156148537688168) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 1144008871808172060) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1130533258775068692) (lf 1548467) (lf 1548467)) (node (lf 16443547813) (lf 972858889278717972) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 810742502000967812) (lf 117659421818926) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1876101) (lf 138001057972280) (lf 1876101) (lf 1876101)) (node (lf 140203907735727) (lf 9002803831672416895012) (lf 140203907735727) (lf 140203907735727)) (lf 1008895936393117712)))) (node (node (node (node (lf 1335429) (lf 15033720928) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 1908873) (lf 138003205521488) (lf 1908873) (lf 1908873)) (node (lf 141303419363565) (lf 1107975676206120996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11476770955) (lf 9371810759746200797200) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446959) (lf 1008905279020630068) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 8560081958509419560968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 9002983986652628320312) (lf 2056427) (lf 2056427))) (node (node (lf 96766755192972) (lf 7896071238244798824472) (lf 96766755192972) (lf 96766755192972)) (node (lf 31339772698647) (lf 1130484879725854732) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089183) (lf 9002749776382260445198) (lf 2089183) (lf 2089183)) (lf 3359007)) (node (node (lf 101715094462613) (lf 100061195714588) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 1044925283906158628) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 8560027923010472411158) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 1080987066810892384) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 131956428636256) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 1130533264412213352) (lf 15906611405) (lf 15906611405)) (node (lf 16577880243) (lf 9002839861568947552294) (lf 16577880243) (lf 16577880243))) (node (node (lf 112709673787531) (lf 918817891967795224) (lf 112709673787531) (lf 112709673787531)) (node (lf 106114751766673) (lf 1008911876090396736) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272217) (lf 8707908112678497615880) (lf 15101272217) (lf 15101272217)) (node (lf 115457101795695841518534718) (lf 1107994367903793222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 46732801187861) (lf 8855401009271242670104) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1071941932861472780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827459) (lf 9076770939857856561166) (lf 827459) (lf 827459)) (lf 3457325)) (node (node (lf 10478164998020038557708) (lf 1135019264605519900) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516151) (lf 1130531060959739942) (lf 516151) (lf 516151)) (node (lf 68727060930605) (lf 9002839852772854530070) (lf 68727060930605) (lf 68727060930605)) (lf 3375481))) (node (node (node (lf 2617434119) (lf 864770297587531792) (lf 2617434119) (lf 2617434119)) (node (lf 61026184060967) (lf 8264961094718503436332) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513271053890756684) (lf 1108016360619688046) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 8523800663) (lf 9076689893756261417008) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956871) (lf 139648178307096) (lf 9731956871) (lf 9731956871)) (node (lf 16308920467) (lf 9371954913417183887446) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 9076590794773249785868) (lf 1826971) (lf 1826971)) (node (lf 141303419248833) (lf 1071986461069115472) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118207768879251) (lf 16107044892) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 1062934733740933134) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852597349) (lf 6789194534027151147028) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 10625756967207180632080) (lf 1144052852273938460) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 141300197728441) (lf 1130522265537675312) (lf 141300197728441) (lf 141300197728441)) (node (lf 9298226494919463764140) (lf 9076870023447705403414) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3408255))) (node (node (node (lf 9739988966106397196292) (lf 138548129792016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403519221903) (lf 7084369475098456277038) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254343) (lf 8707529810309797806088) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815065) (lf 9076861030542101807152) (lf 7986815065) (lf 7986815065))) (node (node (lf 26939175837705) (lf 8855220865286147522584) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447589) (lf 891797947497889800) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241755165) (lf 9003056020057410568204) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 9076897092324469669996) (lf 3260681) (lf 3260681))) (node (node (lf 1677910025) (lf 95663149137948) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 747682760361295894) (lf 1564851) (lf 1564851)) (node (lf 7986815079) (lf 1098959680724140052) (lf 7986815079) (lf 7986815079)) (lf 3178833)) (node (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 1468220762288046086) (lf 1130534360702631992) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040911023) (lf 828752496758816804) (lf 16040911023) (lf 16040911023)) (lf 864780748853870616)))) (node (node (node (node (lf 1204363) (lf 783720904101576748) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996939) (lf 130852286480464) (lf 5167996939) (lf 5167996939)) (node (lf 141303419363505) (lf 9002983975657512042532) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7453250302387237781643) (lf 9371864802941729341456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 9371954894725486215220) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106603545) (lf 1153018270757289992) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675216444) (lf 9003074058645175894072) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 9371810764144247308312) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1130494775330652172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288977) (lf 792711605111881742) (lf 6510288977) (lf 6510288977)) (lf 3244321)) (node (node (lf 119309428007063) (lf 1144014369366392860) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 1098968479434702884) (lf 12953559221) (lf 12953559221)) (node (lf 1621357445551800420) (lf 1153011674626949142) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 6715299469142098378768) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 13624729743) (lf 1108013062084804712) (lf 13624729743) (lf 13624729743)) (node (lf 8389566517) (lf 140748629082150) (lf 8389566517) (lf 8389566517))) (node (node (lf 774698310208405636) (lf 1080947480969052184) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 9371954901322555981888) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 761931) (lf 1153051256106614792) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 9003074066341757288518) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 83572884127876) (lf 9298239960631389061144) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 1107970729880502284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925349) (lf 1153052356020912142) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 237585) (lf 131948912214044) (lf 237585) (lf 237585)) (node (lf 1040447) (lf 1130534359494672422) (lf 1040447) (lf 1040447)) (node (lf 139104396091627) (lf 1044917583902015510) (lf 139104396091627) (lf 139104396091627)) (lf 3539321))) (node (node (node (lf 10134560903) (lf 1134986279256293392) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 8265060173910305767468) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078755344) (lf 140753998405750) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826975031351) (lf 1071953475720052784) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1187857) (lf 7527046284777389129752) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 9372081028500401651824) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056395) (lf 8707691942095406694412) (lf 2056395) (lf 2056395)) (node (lf 1157563658807279808) (lf 1108019656671526992) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 118209782145171) (lf 819749693805658140) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 1130494775867523092) (lf 101717040857240) (lf 101717040857240)) (node (lf 15906709733) (lf 8781442893991406600212) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 1368227) (lf 11543412780) (lf 1368227) (lf 1368227)) (node (lf 9445602264933595545776) (lf 1130533260654116912) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13503584177088541573222) (lf 7969741127546529169444) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539327))) (node (node (node (lf 1188963496839159812) (lf 774698306382430224) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 131403384938639) (lf 8265060175009817395246) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 6493929528659879837704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852597305) (lf 1153056756349190192) (lf 7852597305) (lf 7852597305))) (node (node (lf 44533509398541) (lf 810731501447970840) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 1044920334828765192) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353229) (lf 6051198666989325418510) (lf 16980353229) (lf 16980353229)) (lf 3195149)) (node (node (lf 48929945346057) (lf 1144009971319816220) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 1130512368188047382) (lf 1466539) (lf 1466539)) (node (lf 7449927719) (lf 9003056024455457079316) (lf 7449927719) (lf 7449927719)) (lf 3375445)) (node (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892551) (lf 138001997496390) (lf 1892551) (lf 1892551)) (node (lf 62129856946281) (lf 9076626836764408348708) (lf 62129856946281) (lf 62129856946281)) (lf 100066497314844))))) (node (node (node (node (node (lf 286725) (lf 11678277678) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1908935) (lf 1071965573368102982) (lf 1908935) (lf 1908935)) (node (lf 62129856716849) (lf 9076689887159191650340) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9731907717) (lf 810727103401459728) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959783715651726) (lf 8264961099116549947444) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 135804116164759) (lf 9002686722688942260232) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338057388088) (lf 972878680488017976) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 79724190736521) (lf 819738700702728216) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 1098963530357309448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778327) (lf 6789140487533087719438) (lf 778327) (lf 778327)) (lf 3293455)) (node (node (lf 31337759285257) (lf 963869282075574300) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 792723704772952100) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577798375) (lf 9076897043945958047764) (lf 16577798375) (lf 16577798375)) (lf 3424599))) (node (node (node (lf 872488965) (lf 819754099167117364) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 15033172052) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1130531064315183192) (lf 1679437) (lf 1679437)) (node (lf 1085498367919587504) (lf 9003056033251550101540) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 42333143965709) (lf 9298239956233342550032) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835161333661712) (lf 8265060179407863906358) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287332377) (lf 891787498379329544) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345000124) (lf 9076897063737167347768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7748434236364146507923) (lf 9371864807339775852568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 891797947766325260) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095064) (lf 9002839848374808018958) (lf 123709958095064) (lf 123709958095064)) (lf 3309861)) (node (node (lf 972861642219094152) (lf 1080969471201902620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091053) (lf 1130500274633703462) (lf 16980091053) (lf 16980091053)) (node (lf 16040960235) (lf 7969786155846221561878) (lf 16040960235) (lf 16040960235)) (lf 3162479))) (node (node (node (lf 1105927) (lf 8855121781696298680336) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 8855220876281263800364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122059348295822) (lf 1099008061853302892) (lf 122059348295822) (lf 122059348295822)) (node (lf 138554908754148) (lf 8707691961886615994416) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 918828891648401540) (lf 100065759117336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 9371954907919625748556) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 675616915288408076) (lf 1810643) (lf 1810643)) (node (lf 141304359002305) (lf 1098997064119550032) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1237015) (lf 12080021532) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 1130493675953225742) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 9002686729286012026900) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 794649) (lf 1135024762163740700) (lf 794649) (lf 794649)) (node (lf 17114325175) (lf 828759098861748272) (lf 17114325175) (lf 17114325175)) (node (lf 132507057627309) (lf 9076770944255903072278) (lf 132507057627309) (lf 132507057627309)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 8265105209906579554348) (lf 97318524510375) (lf 97318524510375)) (node (lf 133055269986450) (lf 639585919246123016) (lf 133055269986450) (lf 133055269986450)) (node (lf 1144050111280365750) (lf 9002983982254581809200) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1140973577) (lf 9297933715856727310360) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 698140414741495816) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321741) (lf 1098955282677628940) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 9076861052532334362712) (lf 3227907) (lf 3227907))) (node (node (lf 7896026202252887867526) (lf 1008900880973791260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 1044920335634071572) (lf 417835) (lf 417835)) (node (lf 1941733) (lf 9002839851673342902292) (lf 1941733) (lf 1941733)) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 100067235512366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 1130538758212337712) (lf 581699) (lf 581699)) (node (lf 132507192090799) (lf 8560081973902582349860) (lf 132507192090799) (lf 132507192090799)) (lf 783715955024183312)))) (node (node (node (node (lf 1106053) (lf 13691543628) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 112163071557696) (lf 11745468587) (lf 11745468587)) (node (lf 15637995657) (lf 1130538759688732742) (lf 15637995657) (lf 15637995657)) (node (lf 62129454063665) (lf 1062939679261327396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1006739467) (lf 7527136352371890192400) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 918833285667848244) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571222) (lf 7305658325498614562824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 140749837041720) (lf 2072827) (lf 2072827))) (node (node (lf 792713258540826760) (lf 9297978751853001097240) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424645268) (lf 140747891343368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603743) (lf 8560027918612425900046) (lf 17114603743) (lf 17114603743)) (lf 3440925)) (node (node (lf 5973155865) (lf 1144013269854748700) (lf 5973155865) (lf 5973155865)) (node (lf 8389140541) (lf 90170356006948) (lf 8389140541) (lf 8389140541)) (node (lf 16040911047) (lf 7305649325995941199894) (lf 16040911047) (lf 16040911047)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1008906383028650038) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 123159664394326) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601153036) (lf 1130537661385048152) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 810731499300290584) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783057) (lf 9371954895824997842998) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101272279) (lf 1098953083654373384) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529086) (lf 1062958370958999622) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139004497941) (lf 1134990677303263256) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 1044920335097200652) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589652184) (lf 140747018469390) (lf 140752589652184) (lf 140752589652184)) (lf 3326247)) (node (node (lf 1269907) (lf 963882476215304220) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 91269867634726) (lf 532543) (lf 532543)) (node (lf 9224444023324234301610) (lf 9076590800270807924758) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241))) (node (node (node (lf 4764803079) (lf 783705503086903312) (lf 4764803079) (lf 4764803079)) (node (lf 26941189349415) (lf 8855247897879028072492) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978770662473870) (lf 1130538762238869612) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135041812513980596) (lf 1153022671488221232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 96216999387275) (lf 123155503644696) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308936883) (lf 1144037459110920276) (lf 16308936883) (lf 16308936883)) (node (lf 1827027) (lf 6789194529629104635916) (lf 1827027) (lf 1827027)) (node (lf 141304224686305) (lf 1071984262045827152) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5838921751) (lf 688156) (lf 5838921751) (lf 5838921751)) (node (lf 4362543129) (lf 85221681266702) (lf 4362543129) (lf 4362543129)) (node (lf 1089999768121016482) (lf 9002749779680795328532) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3424567)) (node (node (lf 1946361873) (lf 1144037459110920220) (lf 1946361873) (lf 1946361873)) (node (lf 4362543153) (lf 96767425773616) (lf 4362543153) (lf 4362543153)) (node (lf 9298240007368016167084) (lf 9003074039953478221846) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 9372026947921477763116) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400632852) (lf 6789068426640514777096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913385) (lf 9076843016143592292400) (lf 7986913385) (lf 7986913385))) (node (node (lf 5435957263) (lf 7527055291976643887128) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 792718755695558664) (lf 101716973740197) (lf 101716973740197)) (node (lf 8389369941) (lf 8707836057283482812428) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 9076861061328427384936) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 810743593928343580) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 1071941933398343700) (lf 1548459) (lf 1548459)) (node (lf 1876133) (lf 1044916484390387732) (lf 1876133) (lf 1876133)) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 123156980039726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15302492292) (lf 1044936279022436408) (lf 15302492292) (lf 15302492292)) (node (lf 16175194287) (lf 9076590807967389319204) (lf 16175194287) (lf 16175194287)) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 16107462768) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 15638143113) (lf 127553751547984) (lf 15638143113) (lf 15638143113)) (node (lf 132507192107185) (lf 140748494864420) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624254603) (lf 8265060158517142978576) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688721) (lf 1144013269855010868) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 8707655911099364409352) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9076770962947600744504) (lf 2072701) (lf 2072701))) (node (node (lf 96766755192968) (lf 8265006119719660945432) (lf 96766755192968) (lf 96766755192968)) (node (lf 65424767508519) (lf 698140415009931276) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843297) (lf 9076536752677232869390) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 119307280507029) (lf 963870381587218460) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094009373) (lf 1130531060825522212) (lf 4094009373) (lf 4094009373)) (node (lf 15503777959) (lf 8707601875600417259542) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 684626310076760080) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 138553498501216) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 1071984265065775208) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056519836713138) (lf 891803991053746214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743109) (lf 83568521084952) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 1135012667535818816) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159866687640) (lf 8781713103371979554824) (lf 123159866687640) (lf 123159866687640)) (node (lf 141304358953199) (lf 8560262136579375169606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516071190675) (lf 9298122867041077215256) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1130534357749841932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827427) (lf 9003056021156922195982) (lf 827427) (lf 827427)) (lf 3506477)) (node (node (lf 188431) (lf 1144026463994478620) (lf 188431) (lf 188431)) (node (lf 8523341879) (lf 1062940781927301158) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 891795194960723990) (lf 62129722466349) (lf 62129722466349)) (lf 3408249))) (node (node (node (lf 4764917767) (lf 918813493921284112) (lf 4764917767) (lf 4764917767)) (node (lf 61027123601455) (lf 8265006130714777223212) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791060496) (lf 1130538762373087342) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8523800631) (lf 972874282441506864) (lf 8523800631) (lf 8523800631))) (node (node (lf 11745239183) (lf 6420241640352802766872) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 9372026971011221946454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 828739302619283468) (lf 1728715) (lf 1728715)) (node (lf 1157564759124345056) (lf 1099008059235991632) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 100615582834823) (lf 16912449564) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 1098963530759962638) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047258149) (lf 792714903646765076) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 1044931880975925296) (lf 141300197728433) (lf 141300197728433)) (node (lf 9298240007367613317292) (lf 1153052356557783062) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3441023))) (node (node (node (lf 1188959098322862084) (lf 139647641436176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971431) (lf 8264961095818015064110) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 9002677715489687502856) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815033) (lf 9076870037741356564528) (lf 7986815033) (lf 7986815033))) (node (node (lf 44531361882121) (lf 9297942723055982067736) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447573) (lf 1130512367248523272) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369885) (lf 9076842996352382992396) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 1153055660864077932) (lf 3293449) (lf 3293449))) (node (node (lf 3825410071) (lf 963865983540641820) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 1130494776001740822) (lf 1564843) (lf 1564843)) (node (lf 7047274567) (lf 8707836061681529323540) (lf 7047274567) (lf 7047274567)) (lf 3244369)) (node (node (lf 10846928735012479320070) (lf 105565196386356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1468229558381068294) (lf 1098979474550980664) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 17114718383) (lf 7969822192339821985828) (lf 17114718383) (lf 17114718383)) (lf 1335324)))) (node (node (node (node (lf 1335435) (lf 918828892922937388) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 131955086458956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 138004682096720) (lf 1679563) (lf 1679563)) (node (lf 141303419347177) (lf 9076770951952484466724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 1080943082922999824) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 9298239976024551850036) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288983) (lf 828737103596027912) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050138345532) (lf 9076861034940148318264) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10134659219) (lf 918817892505059352) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 792718755963994124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12986944728738600517712) (lf 1153018271159943182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277089)) (node (node (lf 101715094446217) (lf 918839882200645660) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 1130537657895387172) (lf 12953559213) (lf 12953559213)) (node (lf 16175145191) (lf 7305658333195195957270) (lf 16175145191) (lf 16175145191)) (lf 3228009))) (node (node (node (lf 1155205) (lf 7084234350616960499728) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 139654889193596) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 1130538761970434152) (lf 16040681615) (lf 16040681615)) (node (lf 7852433461) (lf 9003074048749571244070) (lf 7852433461) (lf 7852433461))) (node (node (lf 918813498284261508) (lf 1134990677302804504) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080969475564880044) (lf 1008918473160163404) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 680011) (lf 9076897037348888281096) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 9076861042636729712710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 98966248267922) (lf 9372026936926361485336) (lf 98966248267922) (lf 98966248267922)) (node (lf 9076653868811560468630) (lf 1130538755796418572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990885) (lf 6493929535256949604372) (lf 1990885) (lf 1990885)) (lf 3178801)) (node (node (lf 532509) (lf 138546787287068) (lf 532509) (lf 532509)) (node (lf 12953575607) (lf 1098969578946330662) (lf 12953575607) (lf 12953575607)) (node (lf 132507057873069) (lf 1062931982679932950) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 1143993478645252112) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 8855355984270085161004) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 5239505895649074839560) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421687) (lf 1107982273275887664) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9346855575561) (lf 774702704428941336) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 96767426125872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 9002839847275296391180) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 140753863868496) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145159) (lf 864785690750451740) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897432) (lf 792718756500865044) (lf 105565532897432) (lf 105565532897432)) (node (lf 16443580645) (lf 9002803822876323872788) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 1400995) (lf 123156845821996) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 1130534360165761072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110621361578709332567834670) (lf 6789194542823244169252) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 734170311808974864))) (node (node (node (lf 84122371432583) (lf 8264916043329066860560) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458745999) (lf 8855355985369596788782) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852466233) (lf 891813886658396216) (lf 7852466233) (lf 7852466233))) (node (node (lf 3288473609) (lf 7896017195049270280216) (lf 3288473609) (lf 3288473609)) (node (lf 134702591025301) (lf 1130531058946473992) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 6051207674188580175886) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 48932092846103) (lf 819754091852234780) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 1044920335768289302) (lf 2056371) (lf 2056371)) (node (lf 7986798663) (lf 9003074038853966594068) (lf 7986798663) (lf 7986798663)) (lf 3391829)) (node (node (lf 100617059360903) (lf 138550545711156) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630343) (lf 1044943975603830854) (lf 1630343) (lf 1630343)) (node (lf 62129856946257) (lf 891802891542118436) (lf 62129856946257) (lf 62129856946257)) (lf 105564055535644))))))
set_option maxRecDepth 524288 in
private def p25737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34408a500d809605440028078a0170c6c7fd50098056009c6665007861e1db2802c57f08f60fe219ec7910ded0cee19d837506793de60eb8f789ff707647fd50038e561c163d98704a003004c00781609fff003c0b14ffd9f7e01e27fdc57900aa07ea187c7a90e150c2e187836d06153fe628883fb09153cee0368f3a9fef14342954f458a2a17ac35d416987923d120b2c16900320592328c1db007a07b2325c41f088d175e328853f0c95174e2eb853d0ba53c1e27d86cf0a553b461158d378f961cd63d88734956f18f431f8ab681371134222809b01b534ce10682649a63024c05e4d238c5e1922676c3c50669337e6988d2299b7047c0b14cd999da336466f8cda9a4f14ec692c53d0bf1348e6918d250cf6349a698cd310d0219f46994d319a6219fc69b4e8b84ca1a347834cf5831e06146b04cf18ebe1e8a676ccf519e219f46764cf58d0219fc67a4cdf8cf6337a744ce8b1da23b0433f8e889c6f15dc2bc8e3683cf075c017822703cd3a2e7458ec70cfa3a1a745c6810cf63a2a7efc62f1fd1397608f81409c8b39147ef8cc301f2347272dc09301b519b6317864c8cd319a42a2866c9cb3396c72e85fd1cb13fd62b38ff388720fba104c59504113d9627c8f7c839f3d940e781bd11793dce1e08f729fdf13147f74ff18a1a149c7f7c4c908893f9627c83ee8a5f072c7f2452d8a5e13142964fed8fba1d761b487650eb93fae18f87d70e9f1eec3a74fe98b1a1adc3334fe78ad60fba7f2c1c3037a22ea7f1c32d09193f860e481c3037a22ca7efc0ed01c233427eec093017d3f6e0d880be9c8b03bc07d81051981390e7218e449fb3077c10880229faf3a9c7d6807a9f63013c7d84fd5862e07ea7e9c3c107b53f4606a81169f9f013c0158fb09f9b1bbc370c6e11f971d9c7534eeb8b063a9e1f383f69d2f3a9c33e867b1d2d3a9e75386811dd53f261f3805907f13f1e16583869d2319cc3388e909f8b010c09e4fc383ba16442a74fc183f63efe78686ee9f7b14342234fbb8b22017c1024fb98dde1b843b383f69f530a2c7d448899f72222431d88869f7318f431f88a09f6f01dc391c7230f821bc23a1c7b30e853ed62ce81f91f673c343cd47798f221de239fc7bf0e7d339e08280f919cd3eae7cc8fab00ed1dd67c587749f630f9c1fb8faf80ee3eb63b38fab8f7e1bba7d4c105108632c23e8c7d10fa61df27d3c1c110953e966108fa38cde308a7d0c20f05013e7e2358f9d8f921e063dd8780913f26f40de889e9f37153c349863309c13e661f381d90e521d9c0fd865b07f13e5e4258f95837e21a27c9c5850b453e461d683d08f731f2434286e98dd21ee27c7c4e90d313e360e388a887e70f9c1f94f8b8f7e1d9a7c4c1bb12f13e1e0eb81e69f0b03e4674469b8d161a6a421c0f3020203fc668483f837e20fa34cc68b0d3120f6421814f10793e0e0328f7e9f031a2c1ca869a9eff01b42234f7b8d263dea0f2c1d703c93df628685269ef718c42704f7985c6155c01881e8818f047c09e40c3818600440634f778d22144c33186bc9eeb0e642dc869e9ee3143c7b84f73841e0aa414347af89e616cc3d74f718d221b347b7c3c30d7d1c663c387189ecb070c45e46a989fa1aa2372c4230d2a14542f886bf06ee16ba0a2c68f0d4e1aa431785650a9d04fe09f801302890f960ed80370ada0bf40f843e387ca0dac1f146e3801a1b943714f539e021e4a737c2a91e5134a62cd85971ea634a469a8d2309120ccc335867d0c5e34ca694c5970d0219ec6948d271cc712247b24e459cc6391433c8e6e9c873dbc72186771cd13dbe34086751c993db61e486c09ed7155c0f34f6983ba0ca41034f6783ba162c1024f65866609b27b1c55f0b453d862c98f5f8c5e0cb433542d385a60e1a7aec2cb066d3d6e02181409eb33d647438e890cea3a327accf591d8219e47694f598d0219dc7644f57803a058a7aac11f02cd34e67a98d391a6a1a046944f539ea634c433b8d229ea719e433a8d248d831a443604f5183b6011401144358ace10d41f747a78f7e1e9a7a7c7c10e4509b6317866a824304841c3409d83620272133c26d04ce0e1a3c5c7a90f153d3600e816a9e9716541034f4983ba08227a3c5490c913d1634885150bee1afa7a1c1dd0b2e082237fc7b30dfd3d061d083e08f4b1ecc3d24f3f8c5e191a79ec68f0d513cee2cb82068f0b1f4c3c247338f8e1cca79cc7850fa61f0a3c4c7990f111e1e37487868ea31e243cc87509e470e7c791470f8e921eec3874f378c7a0e5434e47ad8b4e173a308c7ad0c213cd610782829e6714ec3334f318dd61f32797c58d0ccd1eb63e887d30f593c661cb8f189e5b3c043e14f2b8faa1f147904f29873e0f6a790c3931e413c9e1ab87109e4b077c0f083869e47083c1234f0f8d163c3a790c68b09ee18f434e470d8f8e1c32789cf1307a13c7e24d845f08dd3c7622f847e9e3716d41154f1989ee16d434f4f178596083c1d183869e2b1a2c1a5863d07a21a6c789c7c50ec13c46164831e9e1f13dc34e4f0d8f7e1ca23b1c7dd07a21bb637687629e0f3c1c3594f0b82ae06aa784c2651e0f1f6439ec7b10e791ce63e987389e0b047c01147af8c221a7c3d787c58f8e1f1238ac7d30e293c0e3ed871b8f321c6a780c7d30fa13bfe1b683368e230e741ed46eb8dd61c4277ec4230889) (q (ReplayFast.packedGroup 6 0x10c62ca905682cf40c46fa8dff191a10c40b38d90886332340ba90311bea37fc81d8c8d009e00141f3902d200a38542ca832b06ba0d7c334826d0cd60e74709853f0c6a18cc1868555086140c66ff8c8d206236440c5804f000a40b433e86771c26385470b862f0b2a0ccc8245031809e00142bb83e702f640c281dcc8d009e00142bb83e702da40c20b3d033065206740348166a067013c002857707ce40c681683f682cf059c08f905a886300142bb83e7205a0fe42398b91171e068402184b707de143c7f284e1086610c48048e0f00f2182c678c6f919e21672817ccf10df13db62fb8f6ca05b1d9c815c7bf0dde421a0b9c11d02e60542220c44109c101f612a807c889b107c2704449889213442264703819a1efc38150298e7e0a8a80ec19d20f93ff63648e0d8a1e14aa3aac7d30eaa0da2666c70b0f521bd2002ce0d080e0012191c1d901d2094c0008fbf03ed001666690310009001e1e186cb07c100167068ccd203a32348178ddb1bfe160c81d8005000e378c7fe8063008e003c00c81811a9a40a41888327064640ac1a88140a057160c0ec902d1a162e445c7824d04be384430d82c3057e08bc088400780c6342c02380e903fa1ca43df86ef00ee10440038e0a9ffb00140318d0b207637fc8178ddb0b06323480e80470822382c7fe8de31c1637fc2b08e1707b2188c1af8f93206640aa7fec0631a16011c0038ffd03fb07648234005991a36440ba902f1b2237fc6ed858303b240741f380470822382c23b83f90ede1d9c3c887bf0e5a1bbc84a8de3000a03740fe40059bfe160c7058c8d000a0c6c82f8e14a12b3234843c0ff0001412e3178664a07705b46ff8c8d203a011c8438063033a05640ab81951a16382c6a680e7005201d437c875f0ee240ec8358e151c22412c33450879bfe40bc6ed858303b2323480e83e7008e36442088e0b08ee0fe43b787910e5a421c06e80ff1bc607f682f8e15063607f470b824d07b2188c1615087991a37fc2c183e71c1611dc1fc87670f7e1bbc0b68000a0bf161c82f906ca03b37d46ff80470822382c8178ddb210e364480e8e0aa10f11dc843502f80d240bc6c843f587ce0fd2843c3e7210d40be032902ea127160c7e050878b06421c848c315209d40fe02c903f209d423e0ee8f3aa0f3016483c503fa07e1cba846c059209d33367068ccd082a3232845c55f0c323e4a844c15102360502815c58303b20c4419681fd1c2a1cbc815903aa10f409c1fc50858c46157c2f3c5870b45085e2d1854f042e179c14350839cb6342a39fc73f0e5142060ad8664a07b0efc19a836d07b51c263df8708999b3834666903ca0ff135c245507d890a0cb40b2507b84d20e1a83cd03b20ef409c03d5041a08201e283ac41f089501ee0ec807aa0db15842d1506988e619a2666cccd20d9418e1378f66999b013c6668e1520d2376c8398d912036013c8348ddb01fe378c8208079031637d4775876f0f221cb4827831120c541ce1f3831b200a413c813d0270edd41a68348f6704de039c6854ccd8b0e037420880ff1bc6039c0798d0b199a15842d181c90396188c72d852d05622852838c07900523532837c58307ce0c44196904f1b221cbc23b875f0ee20fe2836c4071bfd41ae2bd8ea6a0d303fc6f15067809e40ea298c5311f6141960c68000a0c705b4814506185fe193282fc6231c2d001602783e708ee0fe43b3876d0f7e1ea4377870b000940a6814835ea0bb0bfc82dc1811a99001603a800502a1416600e80c49fab15742d1407d9c22110c685407b8b023f52000c07b000201f282bc32b040d3d560ca8f54a0ab160c7d85013a0261732829c62f0d46191a81ece0d080e40f2828c0d7022d40f6706903d08223832827c1d90b0607ea826c58b1ed1412e35b8e16a08707741034fc183b205ec18a8fc100f540f66ff804f1c1640f46fa90431bb607742c58f69040e3644195817d1c2a01ec7d6903aa087382c8218dfea08f094c0fc503d809e0f9c0c886790cfe01ec70b8e151c261be437b85870c5e1d7c3c887710e5a411c6ed9049066640f46c8504987ce19ac7f484731c2215ec1fc504787ce07642c181fb07f20c44239866aa087013c0c69042a08b1dbc81381f8a08701ec820c6f9207f1d7c3b88eeaa07b11dc1fa503b87ce15fc23a83f8a06f09c47b35025808e4094646806100ba017c02d8dff1b22376c71b8d0b206e40e62098e0aa04b383c02380e71a16019403380631bb638dc6ff8d911f961efc3cd859d0bf617f47088e170926409281bc1d907ce11dc1fc876f0f221cb43d081f90b3a097c2fd8e11204a385a117c239045e0e1a81ac26d1c2540ce12f8e10a063017402d8d91205f06dc685502d83fa124e249872ea0571d7c3b8502987b2385a813c7910e5940960ec81fb201607e41888e15049a408e2c686b71fd240862a485f8a03f003c00b85531c1e08ee11d8439018140760348ddb00d637fc2c1805d191a018c6858047031a039c7eb40099f161e6a003c0691bb601ac6ff858300c6342c00080070012094c0fc872f0ebe1dc41fc847308ea05941968e14a03703740148d4d023e40240128b91171e03fc0738de31a16024c01181e103be40641c382731cb5406611c8d30a02f09540fc50158b9e404e2a4864689271d7c3b88ea6892312442678492a02318bc2b5854ea01f) (ReplayFast.packedGroup 6 0x382a3d5c4c50eff1324223472f878a3c5a103c05f03ba3eec2c8827704f6081a11dcdff00fa001411d8e0f1c161a0433a867b1bea38547098e17033e18843178ddb20de1eaa310c05f0861177e3af872e890b1adc33442f187b20d82139c6771c2a165424283332069081e103824986420e1a11dc0051bfe01f45c88b8f1a9a08ec3bf8ddb1f3219d433d8e151c26385c3178fb91fd21eac70881990bbe36446f181b707b2342c1ac805b02160be4178824904e641ea124c0db057a396c16180990c4209227dcc0050aee0f9c188832d1b2211dc0b9900707f11eae0028fe91c22177c7e58de28bbf07642bb83e70c0a09547ad81f90a661cbc3af87710f560fe42ef847320493ed620f843a9f67163483b4f5b83b23d6a7ccd03900f93d6e12a86051f693d567d9859c9e97169c77e477f8476001403e805f08623854707877e8477383c11d4f3b83ba0ccc7a5400980121672707c41300f9323626b84948f470ca40b2477f8cea382a3b3c41f08891bde0ee8207040a0c84133443183ba10c2152c7c70efd01f66468e0f1bb601343b382a50dee01f47058c8d08e6001433a867b1c2a384c70b84891b221e8c7ad4e0f8ece0a9403e8f3b1c151e8e317800520fa333437c83110ebe3fa43d18e110ae6414c70785530bfa16723b3c2a50dee11cc03e8e0b191a00146ff83e70aee013c1fc87670f7e1bbc33d8e1320fa353400286752062385237bc2a500fa382c64680050cea19ec70a8e131c2e18bc1fb8ddb0af2013437b8d91065a09b47f485931c2237fc39483e71a16018c7aa8d4d1f7241f237bc0050cea385433d8e1307ee376c02686f720fa3d6e8188d4c8def00141fb8ddb0af21be437b875f0f221dc43968ffb062209b42c98dff0e170f9c82f43f78b2a0cac13642a580fa08ee8168e0a845f408433241fb83b207ea03ec405191a37fc027822f000a15dc1f3823b08e60fe43b387bf0dde3d6c3b787910e5a01f46f182a5090a0fdc70a866f1c26385c1ec901b1bb607640fd831120ba0d6a152cc8d1bfe013c11780050aee0f9c11d847307f21d9c3df86ef1eb61db43d4870b00fa378c6c882a51c2a19bc7098e1707b20d841af82ff062235340b8900c854b36446468dff009e08bc002857707ce08ec23983f90ede1e4439682a51bb607640fc8175049a00142bb83e7191a013c1fc87670f7e1bbc000807901ba0094804901f0196420a7adc16d034241c2152c07d054a378a11dcdff045e3f346c8819d04763854646804f000a15dc03e8de30cde385c70983d92036376c7cc87bf0dde0fdc0c08d4d05fe047c7ad501b86520d7a7e6c23b1c2a37fc1178c8d009e0f9c802847b0ece1efc377817500f2233401481a11a9908ee6ff823b203a08ba7e5c3d906bd1ca60ec906b04be411211dcdff1b2232340ba9057045e323402780050aee01f46f18b91000201e406e8025005240246a681a1206212dc70985551c2e0f6429180e71a163f2c80c80930f7e1e6c11d859d1c1e1aac2fd85fd0db21adc70842a583ba0cac2ca8207040601941388448845f3234027902b1bea32340c58df5045e376c1528d9107ef3234027901b000201e4007901f20110cc62bb8fcc854b323402780050aee0f9c848872f0ebe0fda117cdf5000a0a94002857707ce3234027822f08e60fe43b687a90e161d9c3df86ef03ba37d424285951b2205ec806800100f20c440129009203e081a117cdf5191a013c11790611b2108be6fa8c8d000a05ec1528df5191a013c03e8de30e521d7c37c800100f203748048595000a2e445c7867d206a384c70b8331065e18bc2b58647045e199436386c3058941de35b8664a0c301a4394875f0df2062c80d505b81be01da80dc04f20354096356866887ef1dc41fb420980d207741998208a03f037403e8de3000a005c80f823b204940d6002867d2069414e2b29052a0af3234027902b8df21d7c394c771000a059e2bb8ea680fb32340b3807d20b640ac6c8800508e61ca46ff848920ed40ae2398729205637fa823d077000940b682b8004999b012c83e8ccd02e51ca600283e70aee013c1fc818d205901f60028c8d02ce418482d904720563644035903b1bb601f439487bf0dde41f46a68f55065a41da81dc1dd207540ae823817d1e76376c03e902b0e5101f6002857903b207e4819807c9e7700140ee8f3b065641da83ec029031201e283bc6751c29406e000901b00f141860028167092e166c20c505f88ee0fe282dc00502ce415e3408df4a02f076480b5047809a411c0ee8ddaa09307741998f3aa08f01340258ddb1b2240ee1948f3aa06715e40fe416782ce101470542a58cee38520b3ce0b054a37d40b38ddb1bfe32348198d91208e416c8198d91054a37d46ff903b000a047c021814105fe384c80e866f1c29411e843804f000a15dc37787bf1f32407470a50339bfe32340ba9032a06318bc31ac56b20c10a960b38ddb191a37fc02780050aee0f9c1528d910c6a12142398e1520ee0fe231acc8d1bfe40ec0c580050cfa19dc7098e151c2e18bc2b590530c8e12dc70786cf0c162342152c04f01fe424a0b3cdff2076323402780050aee0f9c0ee90311bea059c23983f90ede1e443a286351b2201a4194820706be08042c883cd049a03fc7088605054918d60028dff0aee0f9c646804f02ce11cc1fc81752059))) (q (q (ReplayFast.packedGroup 6 0x1dac75383f50cb2401423b8e1e8f8f376c07787591b2e2e5a17cc005033e37dc10b805f05f2068c6ee8d8f0b22410c1948fcb01de014c0db8d950f8e3d8217ccdf7033e0be45cbc1b71b261e8e0cc87a285f3377400280ef033e37dc310821700a60fc428e8e1b172e2e547148df30ce211d41038e271c1238ac17c83d501160d826f9cdf31bcd37de20a819f082637e46fb8e190cee387c6fa8f429bf337e46fa8f749c373d8470d4e0789aa137c2234dfd84b217826f9ce251bfa3d6c7374ddd842e0fc40cf8d9b80be3c5a6c7c3f1089136362a185cc842f085c6ee4d118892081c394c2f907aa0d8210bc19f0e5234446c68e030b16017c8218205078a0a2c0ee8d8f0cfe19e47028e070abe18bc10b4d8f9be6376c6c74d8d833e103c6c6903b1f3136366fc90491f311ca60cf859b1b1a1ca433a86211c0d36360cf859b0d0219d40db8d8d207618846cd4d8d9bf241246c64d119bba067c6888de1081e379c70dc6810cea377c3108dee9a23067c02f8e911a07102422444ab8d02377a0cfc005033e1efc2558e1b000a12ac681819f1a0a10246848d110a3a3db2688c60f0c1a181c6878d111c42344a6cbcd971b33147422d4d978c1a181c6cc81b71c42365a6ccc1b71b313f2e0db8d8a9eeb3dd43408f989c4316142ae86130b453876045901e833f12ac0cf8e1b88263432125c6770cfa345c68a8fb31a31067e2558d03000a125c28e84091a12092c70d8d07033e387467f847702f224cc29683d9122b24540df88b89c3b387420a8d0e9c3b386c68386751a2e3f2c68c419f8b0605b40448199033e33fc67e847707f21dac3b68759061e1e2c0b984ad06220c6c2348d171a2a10542b5826d1a1e0fbc2c684271a26180c22a4e1b8d0219fc33c8d0f1a2a345c8428d18895710542554e098efe228a3e3c517096d1ca670186811be512ae255872908263d0a394c4ab0e5237741f884130f8d37762098e088e53066c0cc8e191bba37dc33e80510cee38747108e1f1f66386c3948e0988123802255c4ab1c11407e437849b10d912ae80f849707e2409425584a30efe28ba812c00507e2125c28e9024a03f00141f88497011603bc28e901e9c13102470186750cf638247034fcb865a3f2a819ce150eea115a816c61b1f2540ae1e38386a04f10dc1f750258efe233a80fc77f10e138267028e091f66112280ecea70c06002280dc79b20333e2c70a47c79c021f1c6ee4fb38c5e3eca80acde508f237ba806c4d10a5540261298f3aa00f17bc10250059b2611d46cd4d8f836e363a801c315207d3fa604b80be9f9b07740114fbb85a2049a7dcc4d10a4d3eae02f8e909e8706dc6c94df99e8637e25c6cb8b171a13827ccc1b71b293dde33b8d069eeb06dc6c64f6f80ba058a7b6cf5b1c293dae02890329ed315e40fc47c78f8e40fa7b0c5770c1e3a9c7adc77508b537f630786071c4937e66fe86751bf13d16813908c9e373c6c70a4f438cf21a047144e238c1e183471144cf899e135c223471f8daa0f8a380c7d50f8a1dca057c08f036600b405781d50e3e1c0279dc0cd200607e279bc0531c2a160c1298f1b8ee2177c0fc4f199efa14347074f1788923a4613889178b2208123e9c50d0c951f1e18881648f83245c0df88ba8f7f03bc0828d048eff3df4286877e8f7716047d547af8d161eba3d9c5791eb508be2c6822e8e5315ec39447b187323c6a3d4c04920651e6602681fc8f2f042480c479180b241ca1f3c3e720091e3e3378e908f1b075c7b547778d163dd2350c68b0d4107a60eb81e883ef07640fb43f987ce0fe20fcc1d903f11abe34686ae8d6b1a3435a46b18d1a1ac23b9c68b1e311d963458f368d3b1a2c34e469f8d161a7a359c68d0d6502463b280908ea71d943a947138eca1c4a3afc7990f2d1be63af86f88edf1e443b747078f221c1a3adc7b10ee51d263dd87488eaf1f1c3ab46e78f8e1b9a261c7d309851d2e3e9874a8e3f1ea438f47598f661dda38ec7b30e391bf63e086fc8dbf1efc36f44c38f1a130a3abc78f09850da63ac83688df71d6c1b446e78eae0da2048c6fb01210036373800c8dbf1b7c0064f0f8d46159480a4e6f80a641aa0f3c55903cd385e3488f449c2b016477546a98d1e1aa2709c3c11cdd38463488f6e9c1701a47b44127835e049a31bc6930c6d08660ef82188d771a4435d46bd8d221af235fc6910d7d08160ee82048407077410141f383b607ca0f8c1db03e107be0ed81ee8403077410045af8d2a16ba353c68f0d4d1a9634786a485af078416b41ed83b607b2355c68f0d5537fe1cd8f0e9beb01a479d4de38a2a3db26edc0692099364603290629a170f1c7bb4b9180da3d0a125c05300b2340a11dc37d06ee0cda03ec35d073a0d7a002cb911bc637fc11d80591bb607740298d0b00fa092c02e80051b22023406880d7040205740114d91807201f2002cb911bc637fc11d80591bb6092c0b2832900092e466f18dff047601646ed824b00fa0664002c0051be912262448f60849701f46c88e0b00ae2e446ff4245848a0dbc1254e0f8992112a705c23b00fa2e465c8840d1c152e468168b9100fa383c7058d9100ae10346ff4b9180fa383c5c88e0a9c1f01f47078621208d383e6c88ddb00aa08ec6f1c40900f9353608580da9723103411d4b8f8b4e1732139c493209d0016002868104e6) (ReplayFast.packedGroup 6 0x3b9c0c880010dde3e2c73782c5880e3afa11ccef3005a32ec026857d047234ec075825f03f21cac38280cd00063c5a11ccef30afa042474f802d197604040c58093005a32ec0268e9f1f8200046e886ef00c63c340fc824d01b508ce6c78ed91de600b465d8c4f189608cc11a82391c5e00ac1628e410b1636446ed86f71a76374475f80eb1c3a3862162c02d19763b6411982351c5e00ac10d8ef3009a15f43cb802d1976013401586f10dde3d3c78681e503f60b641888358846708cc1628e291c3e34547204e29805a32ec012802b03de38ba68acef30afa00b465d804d1e2e34ec08482bd049a07e4396833d0f2f040403b42c584663bcc0168cbb189e312c29d85631c5e00ac7148ebf0dee390478b8d3b02120b143118ef88def01b437b4233805a32ec01f82331c5e00ac3cb8e411b22376c68a47979de600b465d8f170f2e34ea78bc57d009a03ac12f8e2b80ee3efc0fc4e299de600b465d804f0af63ec475380dd01d61dc415e8d3b0bbe09346c881f91c81389e0168cbb0312102c773423384660bd40f64e258b2e081270fcddb1ba2364469d858b1de600b465d8c4f18961bdc0368ebf1c3a039c69d802d197638660248e189c3b00b40ba8cba9c3708f411a81ef0ca214ec29e82ef0dee099c00b820304320c941c34e199cde3eb403a423d85ea08f2704c60f0b3900260048ea6805b104c0164df9a03239026fbc02f043e3e1a6fac56d03e137ce16583c50671344e262848e9a1b055409343cf8ac607ba0eac3cf119100b620a8eef005a38bc773867b1dea1a041f28e9e805b07540168e751a1a041c76c8cf9005e087c2048ebf082a3bbc2ab860f0f1a15dc687cf4f0f3a1672686ced91a26374469d8ee70a3a3b9c687805100a639046868ebe9a1f075406e8d0e9b2740ec74f4d0f805a39d420484151d7e3d8477741d59dce075468780391b2537763078d99a03616726c9c6811b263a7a686d03b1d3e103c686423d847a07b20eac1d51a2b344c6e841d59a2a33e46e88ee700b60754720805508123afc23b858307f21dc42ef8e5b049a07e20eac1d500b6067c6e88ee707e211dc2488d991a1d366e2138fdc9b333bcc0168e750b3618143138a309a2b07547738dd11a2a0fc423b849110dd345601680f91ce91cbe2c58563208608140f8872f03dd228e2b781f08ed30e7c1ed874d86ee091a38ecfed0d5d003637f800c81df15bc0f740ad81de3662016c0ad114600b46cd8e40815b00b472088a31a76423c206840f1dce3bbc3408e9f06521db2016c8a31a761d3406e8ed9021a33e42098ee71a2a36040c281b30a3a00b405681d588123afa056c08f00a238543b4876b1eda1bf4382871d0bf602b406681d5043609341e682be8e9b1d346874d97846a07ba6c9c05d033202323a6c4131dce1efc4518d3b1a2a36042098d931c5e1d347734d938af23b9c02880310aae364c7bc878d1d3e086c6cb879b1e1a07e4126825f05823bcc30e8ef89b2f16742fd8d8f0589364e2bc87211e9e3c343ce81f90b3a09342fd868105863a7c6c7c3d91df134a674f90031ba1346610d82350f1a38ba68acd1508263b9a68ac0351a2a374402e8193011a228c69d8d151ba2102475f805300ba03740868ed919f214740478d191c823eac7798e6f0ed61c143ac80cd08b609343018f671ddd3466029811f032601742c18e150ee2177c0b0831103f5345e288848a9a2b228c689c1b71a753446046801101b5228e20988a31a1f105477748a39dce042c4518cf91a123a7c6878dd108123b6475f849101f611dc4374d0f8216016c0cc8039011934363408eee86770d0419d8315140934263408ee699ff19f477a48a39db2228c049810b00b633fc717855708123afc2bb859d0f3640647208d0784de036a67fc033021633f604980c1846a03041f481ee9147183c73a805b11452d1e0838e5a9147041c3018ef304ea396a3dfc6811d3d1db60db8dd08e9b0f9433d8ef48e171d3418f457f809a41f2187c58300b2095478d424b8b2e035c102421784fa16447a4419f84fa245a0b9c21702e61024684417382e6067c00283f108923eac3df417f80ae1c2a0b9c217033e228c6848d290afe33fc02b824b1a1a11dc0bf86211a2e0f9c3b6830f08922d1c5a2805f0b22081c821831102e633f401a82f702f242220bfc217114634242bf8cff0496343423b8d291a0e05fc466424b833e085c4518d29168e2d1420b8d0f0496341c3108d170cde34546888d188497085c4518449082e092c687457f9a52085c4518d09033e017c0028df51a2e15fc68684171a1e344c2c8904306523dda689c8a3089115fe6fa8d170afe343c6ed86791a0d15fe6fa8d1708ea14742bf805f1a26164482183291a0e063c4664d139a26180c7ad83f29a53085c4518e1d1a1a105c0d18d0f1a0e092c224493386aa0f6a451c8a3033e017c2cb8217081e343c2068d0d000a34a467f8179040a24cc7d585ef1a0a183c46849339a1a05e4002851d1e32364c4994d29a07634a2451c19f00be165c102808b042e103c687840d000a363c67f88a31f5617bc6828d958c1e21ca451c0051a1a147478c88a31b2711e468b86810862341a6c7c1991a512e5e21385cc8f8f0efc1ee46598c1e180c6f542f98b2a081210bc19f1bee188410b8053000a017c17c84171bb6363c81b8fcb0f8e)) (q (ReplayFast.packedGroup 6 0x14d429b47518ea211fa30dc0911c8200b465d80291a760124074876d1ed514660168cbb005202447208d3b0092186c7138ebf0b06146473a80e90f4d186e0168cbb005234ec024807903fb1bbc78680911c8200b465d8d3b0092146473a81fd0b060b1228cc0030c361462678ce151d7d1e9e3cc876d8e5a0cf403b417b80820642048c0911dde05ec28cc5610a311cbe01d8142812334ec048817b005a32ec73a80e91db2045c6ca430180820c0472e46e3880a342229ac0291f610b5e2ab8df684f715bc02283ee847b0efc793417b9a76024473a800302f63bbc30c8ef882f700b465d80e90006164411e9007005a32ec024806d00d23afc6e8857702f63f5a11ec02d197617ec07480030b2201246278c4b1d3e14d4101908f208609ec13b8ebf0032003c37b8e2f047a0e1c17782d70a7e07c229ace9f005a32ec2fd80e9000617bc29a423d805a32ec02486f71c5e08f43718cf88def15dc37b453586420c940018591005a32ec0248205002e003c0368ebf0aee14d471786f7805607ce2ab81f28a6b313c62585350dc633e411e876c8dc715dc0168e1f197514d60f681ef05ea14f410c83868a6716b410c45199f26000a048c00304e2164469d80911dde186c10185190de23d3c7c980030c3600b465d85510a7a158c2af85f91c5e3bd428a83c700563e1c0f482e50d7a086c74f83d9057d024669d80910a3300b465d80490bba33e412b8e2f005638a212bc23501df00f40774091805a32ec69d80490dde3e2c00182710b22081403681671d7d000e77980031dde146471780910aae15cc12b4091812233e40168cbb0f420cf429a802d1976024467c87a1067a14ca2f0c5570ae618146878df68bbb009c024905a8283047c17d81408a331464773809119f23bcc0018eef0ae600b465d8ed91a2a14de2028ebe8a6b03cc02780011d7e101437b4533804e1476079807688830114220430380820c0c6fa451980063bbc2b780450d0219ec74f8ef508830bf40f8441d804e15cc07b860303e733c403b4091805a32ec2208ebf083a012c0268dd11c8240ec0168cbb083a012469d81f300063bbc0488e2f0aae147477985731d3e146473a86050b3a1e743d08f4f067a1e347bc80010436360406e803b1a6114660168cbb083a012469d8093009a390402381091a0d10760f980031dde024471785570a3a3bcc2b9802d197601e419e87a104af16743018ed883e7000c77780911c5e155c28e8ef30ae605b412b81f30de20cf47a787a103d2167416c8605069a39d477c82f11d3d095e2208ebf005a32ec025804d1ba239040c58d9283e714740168cbb1c3601da048c51d005a32ec0488d3b009207cc128c07701d63b620f9c0911a763bcc0018eef0ae61bbc19e872f0f4e1e8473a86050b3a14cc6fe411b805a060465d4091812200f408d8cfd1ce9046e77980031dde3b64301802d19760a2c0818f42812300f42208ebf03b6019c0498023019207cc6c0851d013e3bcc0018eef0ae600b465d8c4f189603740848ed91cea180c0c08001067a1e842ce85510122012c6e881251e2d024677980031dde180c2b9802d197636040c08001067a1e842ce85370a6a14cc37987590dde1e9c378811b0dc6178422c845b0bba095c128841d0a321ac404887dc83e700f40ed851d08823afc77980031dde15cc0168cbb1e9234ec04980670046047c6e8804b1c3601dc19e87a11b363b64301859d0aaa07cc77a4d9b805a32ec01e84411d7e076c7a48d3b00ce024c011811f1ba2012c28e8e1b00ee1bcc3ac80031dde3bcc76c86031b36116270dce1b1db13d2601e851d1ec23d2473a4f61805a32ec0248ef300063bbc2b9860504b203a403b86f3067a1d0c3d082a30b3a086c2aa81ed06063bd27a4c02d1976012428e872f1c53039c03b472f805a32ec024803d00063bbc77986ef1e1a1cbc720825f1ed114760168cbb005638bc2b78ed90a3a386c7a482351c513d2677980031dde3b643018f438c4e21ca78bd0270879386e016810119751db611883868a3b3b640018eef004a00b465d802b1c5e00a46c081f31dea155406e84411d7e3bcc2b986030b3a1e7c3ac845b080a147477341f38ade0c0c1f780bb03e5110601f84408e5f000c7778c4f189608d40f78e1b0ada33fc74f44419db200b465d804f1de6000c77785730c0608cc0808ea70aa21dac3ac8459084e0fba119c5732039000e0168cbb046639d407f8ef3080e3afc1198e7500060c3c72040039de6101c75f857b005a32ec0018c4f189601942208fcf1c5d1106022872e887b10f422047038afa405a001c2331cea3bcc0168cbb1a76000c74f87031e1a3d0c7208ddb0ed939be3ac86f28e07000c74f8703005a32ec1198e7501d2012437780768e0700b465d8025005600a47178d810323158c056c2fb03e1000e0168cbb046639d40748ef3015a000c2088ee703221c0c37780008e0700b465d80e904b2012438140ad805a32ec1198e7501d23bcc0248f170dde3e2c73780ad1d7d3d0e2be8798815b00b465d8049046639d40748f171de61bcc3ac840b1db23b9c30380ac9e2f00b403b8cba9c3f009c7d84233846633e4779802d19763b642038ebf1c3315ec68ac02701ee3ec2382c2cb06711bde0c68ee6847300b40c58cba84673b64779802d197608cc74f82391c82364469d80eb0822) (ReplayFast.packedGroup 6 0x1096212809ca0830f0415783da8c2311443084fcf8ad207ba7dbc3c11f9d1c4e1cb84ed0c821c4c3e78fb6a0731b4c79e50218a8a408281bc4f30d3d0b1610682c4a06b1a3432b82c91fda1ac2819c4fb0da63fda813c7b91bfd40963428c4f0d61407e0a786b58d6a3c0c0dc4e0d8d9a383280ec7550e6208a280cc74f06d1405e16f81b49e633edc79881b4a00f13e47fe50058bb61aba174c2c9068a0ba239bc7370dd606d2801c7cb0e6a3f2a7ecc4e5094a147a7ebc3c105620f827e7c2af1e4d3f2e106829104553ede2dc84f30d413e6627987769ef3117c24d847e9eef1b3c7fb4f758f0211ba7b6c14708fd3bbe2128eee9ecf197c3308f618b8216fc2a74e1f8a0a387a499c3bf12653d2606b82809e8714043cc4f17856e001a3e8c45f0936195423787d10d613c162f586288df7141c1de86550df633c26c0c3a71b013bee27c85269de702dc7794ef9841e0aac06b85f707920a1a77ac5db0d653bce05980229ddf034404e4ee78a5a149c28786d89db33c4c34e4e1b8c82386a75fc5090f311b8e27786850dc61a7274fc6c90a5939d628786c50a51386e1ca8e1a9c83050c0d34d8189f63602717c59104051e36284878c9c5307fc06982808f071c4c3c14d818d9e3602713c6cf0a59387e32a86b09c3b3dc41e1850f0d7a16341364e1b85d61d243e4869c8f7f0e7c15487be9bfb18fc3424df98c720c226e8c4fb1fed367e24b8f7c9b37131c7be4d9389623df22d6c53f0b59363e28685289b03171479e4d3b8f9a1d7c28f4d2989de1d9268cc2ff0bad184630886b29a2b34dc1144d0987423132683c7d50f8a1d9267fc30d06fa090a67ec3c30d9a0f8267cc4ef0c761a72678c63b1bfd32ee32b8efa991f16e44e84c7f9e5a1a7263dc685189f1ba43eb4c4d855e1efe1e083e08f530f0414347a78cba1ac23ccc3b70f1b195c35842ed843a0bb23c4c2c90ea913b61c884ed01561c4609a81b48df73cb435846e38dd21f2235cc7890fb5186e31d8ee48b5b15242e6457f877e0d443884551877e0d541ef45198a32154402c805718f5154628c8c8f00aa31fa28cc04b009a013c6cf44418326336a21bc04901d201ca180c0631e0909fe2c181f8847337dc07a8fb683fb155c01586f10dde3d3c786878d03d23da41c8820d0059067e01580f51f6e0b5a048c0f3000100b62bc804d1ed2067c0fd40038122000c221802c833f0b241d9819184ca1cf437d411b8af2155c704402d9d7e3b6408d8e2f000602440738e410b0600b465d802b02ff04047d8411b8006024408d84431d7d046e0fe80030122046c7778563033e05fc0c882f5008a07bc7a88fd9012640b4123419182363bbc2b1804503e105fe0cf802d197606446c0802902363bbc2b180030b0a02440738e410b0607f40ed804d189e312c00981f105de0bf417a82391ba205c403c86ef1f1605fc2088ee68473007409286370a9e16b41c3827f0602036a0cfc02d197606446c08029000602440738e41009a3a7c0c390408323046c777800303fa00b465d809101ce3904026804103223a7c0cf811f086e1bbc11c844100f110de001809101ce37e208dc43702363604128c04105f6228a08dc11b000602440738e41005a32ec0268250886f046c001809101ce39040168cbb009a3a7c21b830319fd11060138cf901263d4208dc02d1976046c0c58e9e823700b465d811b05f606046c0430181ba3ec208dc16d1c3a3744180811b1b010c060fe81db0122010408f830103da008c7ec8093048e363c1b041fd805a32ec04880631ba205d4048806300ce3afc0cf800301ce39040fe802d1976013417d84379b020946014904083fb003c451419f800602440738d291c81039e032819e81230244720802d197634ec0248c4d0a32039c77384111dde07f4717802b04a209762ab802b0af2012437886ef1e9e3c343c681e90f523da40fd82c90722096c12e82c58eaa1cc411541fd812239040738ee7005a32ec69d827b080a109c75f8ed91c2a03ac3b890330df2071c00040e7805a32ec69d80e703fa00b48328cba83fb07f477782c508821efa162c33d0f421bbc786851919f20b1402180911c8200b465d8d3b0092000c62585791ed2167412686810cf617ec74f8ef51df215ac31a83ef0a8a152421b84330bf21ae47bd4519812239040168cbb1a7617743778f8b0a323b9c2028cf08a33146477786811d3e0244720802d197634ec02485191dde15e42ee86ef1e1a1e6473a81f9049a0cf43d0809f088216742fd8ef907b2044416145199a7600b465d80df004e0244720840720aa3afa162c5511dde00b465d8d810052024472085191d3e34ec02481871db203ac03982c50ddd15460168cbb1b0200a40488e410a323a7c69d8049030e3b6407580730dde3e2c70a86e31d7d14de2b7804503dd14d617181e4858b3e2c70a82c48a3300b465d8d810122390469d80490a323bbc2bc861b1cea14d4773857f0dde0cf478687a11ed20934220859d0bf63be41ec82c31b021464777861b1cea024472085351dce00b465d857f067a1e842bc84410b3a3be41ec85fb012239040168cbb1a7601246c085191dde14d4773857f0dde3c347b4824d0de23d3c30d8e750052044468c82be8a6b00b465d8d3b01ce14d2220c5510aae155471784411de914d628c8eef005a32ec0488e410af2)))) (q (q (ReplayFast.packedGroup 6 0x67c2f0804f00923154606844316b105c60d881af1ea2414c5a08ba3033e1784026817082570004048812a82e31594317905318b22f142d38fc2814706bc09e402d805a028c5eb800b0cea2f9433d81e4805f06bc2418162805b00b401c80a317ae00b4112802f004a2f4c58f800b15de05c40f3851c844b155c0228b8683cf1bc47a781e717ca00940228043170e2d7c0f482d905ce19b45f041e7867a1e842ba859d0bf619bc5f08be90d460e041b88f0f0bae07ac12041e597c2414c5f44171835e013c026804b17962e945bc848302d60ccc1948be50cee2f1a017c567001500b65e980a317ae2b7c58f81af03622f3c01181db03ba2e1c5d2802f0aae15e40b8859d0f3a1e6c3d08f4f1e1a0cf47c381e9044a0874209840515de2f2c70c85dd005905c605181b1035e008c5e78bd70c06076c5c381dd174a2c7c0178adf08262bbc07b804d0fc601dc08980c903f902c60df88328147002c058855d0146168a058c4df09aa16142c484448147187c5f4400b8dc2028c5ed8b1f008a2e1c113803915de00940f387250e4e1bfc19e8bcf085a03dc058800b00ed028e05186e11666011484981e480e7012c0b8807283cb00e458080f5008a2e640218b6b004a0fb421b86f10dde3d3c7c58f8703ca0b5c2ad82d91866311c2038411180630a4833864d0c5e312a21bc00100ee06240278c29080a300a0e8c08f01c602c2051c3710702091c37080a30e82088c26f84cd007210ec57c842d01fa1bf20c3c1b31285028e0d781b11ea2028c59581030c1a1cfc5938071030e1b8401283710702091c8498b190ab2169439287270e860cf415384431622044c21b81d110991cfe05181870dc21cfc588802501d2013c03b86f11e9e427c58c85590b491cfe012812b1f62160c0738b1a8b4b424c7c38b188257040c59540a3825603d41118071030e1b8401283710702091c26f84cd0876169439f842d182e2fec022800503ae0b5c3908727067a110c0898b4f0092028c21b473f89be133421d80f5044601c41b88381048e1bf22d2c4df099a10ec09580f5044601c437083710702091c2d286fd823221ea2d2c04f01ea10b460b80450c161bdc002412b830e1b8401285a50ab204ac02782388257009437e40a3804a21ec42687e5085a028c02186df02562d9237ec5591bee1c9c19e87250dfe03d411182390bba002c058842d169e110c5fd45a58446061c1b88381048e427c5d1861913c2183400241878b4a093437081870dfa00e457180fd15f11bf637e873f0e8300e4571473f8c02088c15187411e9e079c022803915d11bf601c8b02830f0e041bc85a5050609343708025213e424c0c385591f0e1c943a185bb054618043068c1c8b77040c07a8b2a830f00948498b19173603d430082a30e821d1437e833d00862d6c0c38073001602c42168004830f06bc0b6818702e22e245b9832902c1169637083710702091c84f909316de180484a909b0b4a2ba407a85bb0e7e2e122ddd09f06e20e0412386e116de18048498fcd13c116962ac909b212a0dc41c082470dc2427c5b786010b4a424c0f387250f4a16ec2168af921360dc41c082470dc2427c5b785a5212618042ac81e70e4a1e942dd842d0e8603d41518255175e137c26a8e250889426e1b88381048e1b8484f8b6f0c02424c1b88381048e207c4f08b1b1f9b3f34102509580721b8212cc25901c60a8a5b7d093128642540218b6ea12b06cc59a4fcd8b16189a40fc25513ad1cfe12a857d009a0a8c39f81f88dc3427437083710702091c0d783790362426c851881f1f9a0a0a40fd093035e06c484a90a1103e310c12a8fcd176d207e84a881f035e06c42168c1d04aa3f345d750a1a12a06bc0d88b3504aa3f3458d5093a142424c59950a389be133421d50a1843e088c5cc509b86e20e041238bdb21362c7a370c3710702091c3708bdb163e427484dcb87044e42660d781b121411b8684e837906e20e0412390990dc20a0484d81af036242948518022a14b2c6c5888b1904a6088484a50a3a136088c1b88381048e201284ec1af03624272370d09b06e20e04123909909be133421d8443035e06c48518223103e10b47a88baf17f600142c1805903ce1b8439050a3835e06c484f8b19044242864028022a13f06bc0d88f50a13b076c011481f835e06c440f8022a1370dc41c08247035e06c4599802303b62e6410f8804a13306bc0d88fcca12f15dc7d85095835e06c440e8022a127088458c45ab8d2a16ac2704c8d842a0a1a227c511191a113a848c1cb03822152847c0d508061122844c38d051a42227a3c5651e8e173a144c4bf08d90a161448377050934ee06b85ef05660a1a3bbc4e71a761dda844c20d0455420e0db847e8bdb1b242f69082a093198c824508782b206aa6fec6b1189e0d2c6fe50858caa3de2841c3c90d7d41f63e28cf08d8b13ec28786c50a553dde27d8f76a0f70aec38f50778daa14b281cc4fb207141ce285852884071654101507189d21d92837c64105d541ae231812685830f0416050658806192a70ec6cd074213ec3538e7520c612c470e506387421b4c2a8506187423cf280fc509077a197480f505f873a0d5c1ef505d80ca080282dc291041a16dc82bc0ab0455413e84784489eeb3dd43e4504d8bb6411a824c15b0671411e1de85090d6541161e186c707bd) (q (ReplayFast.packedGroup 6 0x2c040238113176e002c599838106f203bc11a8bdb0502094c2028401185227b40be814f0645044e26f84d51f06002c599808f807a4272005c09f011e2d54089800b176d067e2c485a28227067c0898b0101ee023c5aa81af03623d44013804d00ee1bbc7c58f0d00ce018c6018b810b0642340a783f8833f044c580802701ee023c5708b9903ee30cc2ab826f176e013420e8077033e07f2137c08f16aa027c005c065001609bc0328e91054107de0478b55013e07dc5db8d9100ca00320fbc1131602013401380f700ee1bbc7c581f3880e385460141d9809a01da089c08f16aa137c04f84d500b614c4005827508121112047c4df011e2c0426a80c90812111a047c0c909be027c26a808f02263dfc006414d8086050a089c08f0192137c26a844b0192137c26a82710226111a047c5dd1f7e023c0728049176e076462181f71702009c2ee86ef1f16053470a8c0303e63fec0fc41f3849a009c26f84cd013e10ec188831b0006101c619827b173207cc2fd902318a107de5db80490bba1bbc7c58e15180614d478681fb062207da29ac57903f3101c61941f78dde3e2c0d78e15180601ac1fd816a83b3097c2be8f3a829b076478681f903ee14e40a686de83e715e40f945318362016c6a6800a8543137c26a81130889089650a80f3837e254a017c0f3005d079e27b839b0d3d061e0dd87f4822701b471240f3837e073442d40cd801a2bbc0668ae500ca03cc1b883810226091c5808ae30446061c0f38ae31602088c26f84cd15f210ec306842d14bd079e30c8b0e830f2bac577838106f22c0c141881e822703cc00680cd15ca019c089412d84aa40a438140f3801a0334572806715ea0194575858300c62b9c5718aef0142006c57e80f304aa2c0c57c87911616163409685a720222c1c2aa8ddc825b2be45778ae30142137c1c08371099a091c580843b044610b437e40f395ca2bbc57e806515d6011c0338af50b0607e43958743030e2c0400780f3054204b406981bf109504b60df8944819b00340668af500d604b20c3c2230c160a8a066c00d019a01a4096c1b715cd03ce10d80f2819b033457540f3843e3f3c57440cd801a2bbc2c18ae3011e02840239008814300340508b1f01e60384577805b1691028607f80f901da2b8c02d8b1080a306ec3ef402fa122224a012c54100450036006802503ba0892012c00d07020de40d88051019a009414180db035e06c40178807004500be0428945005b06ec461402580a2002c016800d004a00bc1b88381048204b40c380a0819b01440968371070200bc1208025001a00b400581870142079c0668b8504aa2e6a0f3cb1b04aa2cd2050c4df09aa133426d8443164e2e345ff821f0c1e30441128615104501461b88381005e0904006802d03ce014405080cd843e00e484c40a1970a094c5a24051804a00b40f380fd06f20e04140812d06e200bc1208531103a1fe410f80a117162e145a28051019a1c1c3968407170a3dac5ca4531801a08960d781b10449079e00681af0362079c112c0390045079e012837907020a040168b1b162203c412981150fcd04b626f84d507e2111c1f88371070200bc1208025001a00b40968225030e079a11cc84b10d602ac43041e7835e06c401c802303ce087c84c41e781fa06c45ca860f03ce036c2f787ee83cf022c0ebc7f303a306ec3fb4187882a0032096cb1b163204b420a8b2e825b406c08d402f801a06bc0d8802e8257093478d4025801a06bc0d88025005f076c01b8022804b2cac006802d07020dc41208005043e426401a818716c90036016802f001a0094005811389be13547108444804b2cbc57e8bff0b7606bc0d880251ea22e52012c04f004e14c411c400d805e00b40d781b103ce07740118025080e2cbc57e8c170b76003461b86071ea2010c5ca8b67043e1014612818902561bc43798f4f0e8614d41518bef049a2e44188832906562dfc61e84791999003600585a7005e101c59781b1035e079c0ee8023005a0e041b885671ea209045ca81d7043e00342e88615188100360218b6715fa16ec5978025084e110c0898b5310fa21343f28049011e0744096800c83cf101c017802d070206bc1b881b1165e2bf45d980f50ab630dc7a88241172a087c0f388608ab7013407a851d804e06863b68702827706bc02082fb034204ea241ca570382257a21bc57b1f610fb62c585a285af00ac0138b1883cb013c7d7906682e302ac43c402f805a07940b885bb005e2cb4595860f07d900be0d781b11ea200b40f285bb02e210dc241851d005e0b5a28ec02d02e22e4c0f285bb086e1014241c4df09aa133426d8b8d033e17840268049180e2eac0738b4a85af067c2f08049185a110c5a840918a921752017c2d7033e1784393804900960cf4048816d005e2e0c2218b4287db10140d781b11ea20fb221bc027212d0fb658c8b2705cf013c37b422589be1354222421780b21eca0f3c44302250796571802d00160e040d7837103623d441208ae9043e178458185a703ca185458741e58ace06bc0d885d115f2183c41183eb004505c6016800b070206bc1b881b102e22b8c2b38f5104822ba42f08b030b4e19ec5838b0f0d4618542e74171805a002c0d781b10d0219ec33a8f5103ca05c459c8bf7173a067c2f0804d0092314c5df8b570656085a0f2cb3d1742) (ReplayFast.packedGroup 6 0x29761d983bb155d295e32d845f0936053c23f49b18d961cb2189c5850625230e72d800f1fb90df62fa904305010bce1be82f304851e9e1d987a68b930e8c32285c90d49224e36883e28e3b161c38e86668cc33d84330854e90fb1b5c1f148798caa2aaa26fc5f71bc6165426f485185960cd2046c033011920fe6328cc101ee3472072cc6518c2039464943138b0e1b0212dc31304b520ee1fd8511088920de1be82408bbb14442ee483580b63442419c3bb1c3d1c7629f85a284b70ecc18b825b0e39208e2c690210ccd207e14382810b22207602f90428ff3052418f47f58bd618aa227c069089d1f961c7869c8f673afc50347a78cae40123d2c5c7048917762ee848c8847108c2f885ae8f3b194c7b6472d8bd61cb23c8c14703491aa62e186a888930fec224474183c2178239fc69504260e1a397c5b5041a08a2396c5150d7d1cae25981aa8dc707ac09c830a895318ec25486e28e4f191c18347258c8e0c22383c56d0c8d1bfe1be836f060d1bf609b8022859f0b3c31b46f7860e0c24378c04103dd1b8641a854e8dbf16d452e466d89e613dc4d84661884616ba2f0c2cd004514e633085388bbb135c22244df850601941434113899a137c089843a879f00f41e7406580ca410a2ddc5eb0a2a0f1c7b386c08b4b0b3c1c3457d8a7e14ec335457b8bd618922bac6330a9d086604c82188ab707ac12242ef85de0e1a29cc65f0a9d14d639a90888a6316cc81b44bd8bca17a42a740e187f61242057c0e1015d0a2625e82888a4b15dc704451d87763bd211ac4ff0469092e1e3904880e700a4039406d80da092a156c50905590a861db82a088b31434138444189f23ed2017c517005d07e62c681f884ff016413f441d87424112200c05d08810fe627d8e7487cf015c1f34323871e3c5218dce970cde19dc33a8e94819b15ac06642d7874240e2156c3bd0d610a8628287a684eb143c1e386bc84e313e4292426f852a3e4212ec2b507c108de3688f40846b126478e41f7871e33e209dc5cb0d51034e01d90590e5d033602183ee81431594809406180c605aa023c047019a018404081f7035e06c4045813a80c307dc0058061046e0032030c1f701a6002c26a84db00c2017c041805b00ba123411a80a1046f10e47ed423586f20e041408863107221bc0a58b7916ea094c5a141fd81761732069c41301a507de00780330019034e02380cd81a60332023c4df09aa011c0fb8444808f101c02341f78016388402341f383e620ec098885083e704d4099883682fb159c01f8ff28277075c0114047808e034e01f8ff50015028e01f80c4808f00340f981f700ca028c0238b1b17562eec70c8bae808f00340fb8065014607cc0698063008e02842bc813b004e00a458f8b27162e07f459a8b13042e3f042aa8b2320622ce209dc579001a011c05080770dde3c347b4813b04aa3ec45e5413b8af202847d88c0681a7003402380a117ae2cbc5d9851d186d028e00681f700ca07cc05080a317fe2cbc5d9802720a9028e0068047001e0284069872d067a01dc0008027005205b40518b1281a707cc0fb813b01a6002c2d3800d00c60194023801b01420dc4266817d0aee3ec475380270ed6159c58f8b2b03fa1d64307858d03f205145cb845882fb07cc0fb813b01a6002c006806300ca2eac5bd900b181a16340fc8c1081a700340318065008e0934069823517fe2eac0be8f68846b003402380a1046a2cbc5d980270b0638aa11ac00d008e028411a817d1ed236545d2417d801a011c050872d067a01dc000802702f908d65958baf004e1db47b441fd962e2c6c3c88b3c8277002c30a800d03ee018c03281f3008e02840388c1103fa009c01482d7165e2c5c58d8b130aee3f04591813b083107f6050800d03e607dc032800b0c2a30440fe9055176507f62bb80a11f6107e62d386b70c2a17e20fbce0703e70ffc0064109807a04220bfc045018105f60ba8b168237064c04641098ad208fc0f7402f839600ba077cfe1107e20da012c1af03620092060c2371f9d01261c08371036202fc061803d0485002e60d84df09aa03bc223840900162ccc01f80ef16aa03045cc8ae1160200ac0758049023604245db807704ba07e208dc0ef1c0d04260d781b103ba01b401140ef8236002c59980ef17b604240be8065176e300c0778bdb00162ccc084817d00b62c040608b990056160c0bf417d89be13540d880db04ea111208dc00b166600fc0778bdb0212044c0d781b100ce036c0118275055a310c2038c330c06205a077c0c100162ccc1c081af06e206c414582430226041c58080ef00ce05f401181dd176e01340608b990056002c599838106e20a2c121811301ba01dc203833d18661e8408d417d801600fc59940ef80162ccc0d781b1180603bc5db81dd00ca00fc01140ef80162ccc1c080c106e20a2c12180ef022706c401f80bc81df03045cc800b166603740838b0100564152060c1af03623d440058b33007a15bc0608b8102fa365c5ed40c181de137c26a844700162ccc01e81b102262f6c08480c08227016c5808113176e03bc60181030f22312c0f98175000107ce0898bb701de300c1878c430b1a160c02386ef067a3c347c587a103f60fe40f9831108e630cc136860f0b3a1554623417d81de300c0898bb700c63cdc5aa40ef80d62e040338b5500c2))) (q (q (ReplayFast.packedGroup 6 0xd5c1ed811701aa03241d480931f6e1b445c684df0966140c07481470dfa0692074c1c103721c6c3ed8bbe80d301a466d40e381be03a407180f118c52efe5df895897ef144424646ff819a1bfa5f7c10301fa317a5f4c84b10ea21b437d887697cb165c2a74be190d20d3c41c46618a9e084c3304bdb86ea0dac1834bcf83b62f3a5ebc3e90a9d2f4e26984dd08890bce1ce8fd283d70e8c0f586e305e60c125e7c1df04850b3623182cc9797072c7d3485182b621425e3c65b1b8d2f1632b899685e70e8c1794bbf928a20cc4a84b898396071c41c48439712210c07d810518c12eee27584e510b1024629f809096172c2c0624bb78172008a5d9c2cb078e0cd22eac5410a961752166c2cd1a192ebe0b281269743004400780da83df0c2c18483a303dd2e6e0e087fe971b1b2c431c1cd10c52cae27484eb09ca26fa37ec03b0df92a160e681c1133d29a61d18cfe93af41fc22248638382252a17ac2cd06190bbe17a82ee90b71a44165902a868f231c1a388c88ec715ac323470f859a04dc093428f8e1e0a3a392c1cd038e23222f0cf250bc20e1a147c9e9051e2762387c7250e1d1c9e2a2853b0c8d137e0ed81e10e4d0f261e484de8e4f15342a08726851f0a3c434456d861218bc2b6470f8e1e218a392c2990526275a2b6c56d0e491c3e146886085cb141c0a781b884bb0ec43b18e1e849f2a147e5419193f6093c1e1885b04ba29a451a824f02d2145470885f10be617641e186bd0ca620544a98a0713be27bc1c982c905220d140c883a1028a13f45138a1d026a18fc38784ec8323254c50389df13de28dc16483b3041a0b940c84a69849e216c1e1825d049e05a428a8e110be217cc1e186bd0cbe28d440a895313be27bc1dc854f07260a441068ba106aa10745cd8a3684bb0e7c12e47b381562b9223fc47f0ec9093e4fd8a39049e254a13cc35d07c5093e1c98a3504f229a45038b7f0a120b2459583e30f7e0d044f787b30bb6195c1274b2b90b614245348b7f140e0e4c4ef8b13206a28dc10683a1189a27ba13cca3910b629a415a82af146a09e434689df13de281c1648ad90faa1e9a534c9fb10b62cac1a08b8d0aa20f8c1d0839f05160abc51a8a3913be28dc4f783bd0a1229a43ea851c971b2e34595cb2b17462eae1aa83e291c706ec4714ba5877e0f82595ca3910b60ad41578ba306aa15441d08b2b14692e8e5d08952950b2a143984ba18376233a595c9df13de28dc2da8b2a90b72e14438484590b606ec4224b9d9f2616146924369920206ec4c442e587261a2c27b85b50eaa40743e182e515850646148820d07260ecc164868b06d206443a781b7063d2e6e345863d09ee1dcc2da8b9b0f962b9439a8b2d0e5d2e6e31e85b51d5215947504b998a3a3cb42984b979e5a14725a2c93b0376273a127d0350fae1d3c18e824f16892e56796869e97270b2456c432f870e0c841404267865e099a5c6c9fb069a233a5b7c5d71cf62dae5b58b6f15352dae31e8b6a80c300640304b8b865a0d6a0c4cc6319ca06246624b899086318c07c8c928033007400c80da8aeb15d42704b87828e06e2388c39309e21c42343cc4f0d0d2e160de8952965f053c5974b2b96561eb47504b55825e2d52160c2c107bd2cb61c8821d05ca0b6c59647f98b6a1fe2191c5b50645100e6948a6480df100c0374b838b263e6a5c0c4d9024d2dfe1da83bd155d2b6610683910dcd1fe631e869a86870b241a187f895870e5435042e18f8a1a6c39986e705c208a23d6c7ad0b4e2d2a534c20d07321a2c39986e705b61cba36fc6df158a29ac2db8ad88dbf29a42d986de94d32b0c534413b874e04ea5bdc12509c12de62b5864c96eb007c00d80da96e7196c24d868484c30d9c1638aef04c11e261d9878896df18fc5664b6b8c762a525b3c5150a9e14e42f986c09623171458886a496bf3cb475f4b5b898a383a31bc4650c6d2d666978e6101d232ca43cc65710f102fe00e8013017d2d5e1fd841896ab04cc4dd4b53872a14c2599c367058e2cca5a8c1350e1d2d3e01980be969714ec2fc4b4985a20ce25a2ce79104639f25a1c50715a92d063ea8e1e967b18bc33342eb826a18fc1754b398b12153a542cf010a3909e652e8a77076e2a12072c27901c92cd67258f471c8d2cce19b81f504c52cbe1db865d1fd60a82596c75d0f9e1a6a0f8c569006e07c2595c5db1d492c9e7908b239e5a387a58fc13520dd2c6e2f78628963313dc09a8e1a89bf083c26f4b178a76192226fc4df0bee3cd2589c4f71a0e3afa451c04511450f761e082a907b91c3e38782ea9623091c121803d1be92c3e00f8015017d2c2e01e803b06092c1e5838879155d2c1e32b865b15a92c0e1e082b1046d2c0632b8c7a8def0e9437b86aa907f20fc01b8304958716e4561447f897611fa57ed04f0509150e2a485430cd51ef62da8ae48ea71d4c3de4425842a109257ccd370d3520fe182856d03dd08b669b822c8b87150c2e745a58d2616921bec37d050d14ce27e85c31f69039604c853281bf039441f80df01d6334257ac62f1e66191a577c1f506692bae3e28cf895d31f0c67c4ae78cae12a22b6c3050ada0c22572c399045634dc35046f7860e15a437b4ae3873233e2570c4fd0b861aaa4d8c3c313612b7e01f8d3095570f0c365905e94bf176c1dd8f090a3909961dd85db04c9) (ReplayFast.packedGroup 6 0x30e2039c43b0ade0504096804103b201cc12c8b39178205fc61a425998a615c46028c0116c604240bf85850b1600a45948bcd18122bec5d6407383b215bc096804111460bf40a0843b18a615c429b821b0d2a1a4c0ed8317180a302c5b1810902fe15540148b29166e2f343078c6518aa2eb43cf87a11f861d0c19e8c0905460964039824d169a2df4194905c862f14bc0ed856f0e0e04b41f38c53114607640ed856f166e134c265869509ba0e145c1812d05fa050421d8571009a2d1c03b833d0f42101461741d9914604b417e814115ee2c2459c848115fd04b60a08c530ade1a5426e838509a60dec265837f03b607640968af715e61c1c5c1858f15da0cdc586831713cd04b60a08c53025a162c2cb8b5c825b076459b81410a6e086c629812d178230045e68bad0b0a01346258c08825b076459b81410876314c2b88331021204b45948bcd17d62eb40138c590cee0954607858d181104b62cd8b3718a615c429b821b0ade1a5426e838509a6132c0ed8b830b1e193c3cd8b15025a2f245fa8afb175104b6628804d0cee2f9c0968c56866314dc10d8c53180a2f745f98bb90b1e1f04026812d188907660a0843b0ade1a5426e838509a6132c0ed817f180a2fcc59c8b8303b10506297814083b3317c61a414187e21a54349856f171210ec62981410b3207645ee8bd9021216145908e1917bd076662981410b322cdc21d857103b216142c68c3502122c547d841d983b22cdc21d8c53061e311461c81090b0e0cc462b80270f7516661f88bf915fd05060a0859915e22bb41878b048b33166c1f88c530b3210ec348804f03b22c7459b8077004e0cc4084884517b92cde21d810301ee2f740848b20963b1bbc6218c4086632c841878b3683b310ec5dc8bbd0212386458e414198a6163459f81d9174e2f0c0a0867717510766629858d07e210ec5a381d917ce19dc6608bc883b3013c081833103b12d1e2cd856f00522c54084800316da19dc0208bf2962b15bc0138b1500821e6a59fcc530b1a228c586867715e60bf45bb443b98a615c42b784dd09a6076c2d8843b0a5e2cfc5a38aff0c12154c5f28af7088a16446cc8aec97cb2bc41c1837b0e0e163c5768627160a0a0c5f24b478a6e16c41c183730a5e091c659840918a6137426984470bea016c5a34cb388122f4a59fcc53164b2ce45fc479b96622cfc33b8b24887710ec0388c530f3614bc5e08bf908311e6e2cd843b00e2314c1fe8418887710ec297c25704f510ee629852f0b2210142b8843b0c12154c2ce879b1f1632cc0818bcd1c2a2e9a659c43b0c1232cc29b85b107060dcc1238873017609ea21dccb318a614bc2c68591080a104421d869118022f645da8c3f0c1a28f4518865d207d32ce297856f0d26076c25e452f880a2f4a21dc27b095e12cc29b84dd099616c421d80bb0a5d31962bc81030c1e32ca57dc25518b11206337867b161a120457d411b80ba046a62cc0f5009a38aa029c05302cd2fe62c28bd297133f0c5e94845861e3112056c67b0d022fe2020c0410159081610283368a5f14bc5c4884497cb09544f84bc19672076c2b78707176a319429b425789ba132c0bf825708752dde3378b0893cf2c14576838306f60a0c4f38af09673076c2b18b3893cf09544f34b5d8b2a2fac62c8c008e0f1a543498be48c9f183c3018bde8a4b1a4c347870689031a4c348848087cf134c0ed856f09961a5426e838517062f0c327866f178105065d8864f178215540278c53008a08cc2928103177a1e6c3d0858d1f160cf45e183e700ee00045bb802902da05045ae44818b2612043324c2f98a615bc34a84dd070a134c26581db18aa15546058c2f170619d462d4c55998a16743078c54998b1a5426e838509a6132c5fe8c2117063e8a660cc53009a2f34660864f17c533062aa866f17ce16345ef823317a1193e2b786930d1e0bf43274cb38b3a40bc0ec4c418dde3e2c8348c4098cb086c629804d17b2163c61c8c65166208fc61a8c190c02040c0964c6598a6163c61c821b009a2f6407a812d0c0e3062631c3111e8a310259cc6950d262ce258ac02700522c52630c67d1841317e33b80028f83314c2b7869509ba0e1426984cb03b62e0c2c7867718ae17f400147258e4a1f040e281bb1349316633b8c0e98ab180c5e6858f17bd314e34a869303b615bc2a74c518cee2f0a353c3a10d4d229e1108f869133314445385b9113131462db85b51135313e27c8ff6989b0e7c15b83e09897181c0964c4788d227e2621c3111e1a4232620c5831f9130f649188e5015622f261bc05f040930ce2db89e28d4f1b4c3534c2d87421b4c1f04c2986ae3c9c612c3e307861b5a60ec7b90fc9306e1d086d10d51305e2f98515088930461a5825c981b0ef470f4c078d1a08347f6851c980734a43208f7494af0ef40dc466d8a0e295a172c3b505c918de274866c884b036421242d585aa18da5ffc381008e16c41b8824697f700ac00247d18a0a1f425dfc3b720690cee0a3833a971b018c66d47bb80b21eea53cc3b11bf929d61db8a7481d303a45cd49d78a22275a1d6cb8d01890eae1d883ad075629e25cdc1c11f191a761cc869c971b007409e46fd839a2e6a00bc017001e0312166c137059903a64318bcb073a1b441ab82bb0232045c04980d501d206b426f86fc81d30e745e582bb0232)) (q (ReplayFast.packedGroup 6 0x87a056c01f0786206c00f83c1100e02b4346801f077e0ea426f85bd206613422ded0331059137e2de84df105116f600f83bf0752202c34682c915b22012268c825172620c2056c01f077e1f54056882d104e3d0c3d38829114e20aa056c01f077e0ea42a0854d09a202b43ea878c815b20c432680ac89a31f5428484d103823d0c3fe44d19042134441744df83821fea268c20d04430e445df421f841a2efa00fc5410a9a007c34784df0c922014268868f03b62e7c5f1821f04422cec62484390ba9137e00f857f06e61a3c26f835706821a3c34888191022206c40287f310160e64573434d8a821534323401f83be078400f83a1070e011c2d882d70507075c3fb401f803e0a0c1a6839d09a215042a681db0c92201473d82211c610d361f08283803e1fdc40c8805038216d440a86d5102d075e0e08814803f011c792839d0712007c1ea82830682075c5d587f71032202c27b82c90c7a1a843e48749163e2042141c39d1011007e00f83e30a9615040ee81df0a9a202440c86490c7a38d47258e9d0b9e18541418ea304aa201a00fc3e30a96151c2a081dd0a9a07843fb8809103220140f387cd0dd616f41a683450b9e1fcc40586cb003e420419b45bd903213dc40485410a9a076c31e86491ce638b417186a68b5f1b5462740b18dfa02c4400452f8a5e06140c6818f18dd14be2978ca1030631ca297c18b0302358a09dc13b0a5e05d40c08d428a5f04ec639816f190504ee0c2818d02f231aa05ecfe51ef9007e0ee81e10a5d005600a801f017a04ec58744d1901218f440c40f5896a3d92071c5bd01c61afc26284d11e7a0dbc2d740e386d60ddc79e84c90b5d037e06f80e317de319c07a8cc2910302a4053896c8ce719cc74986711d3919ce33986791dc921ee44c887b110216cc4414b478a220fec3254b3f829e0d1432d83b51e212ce61c58c10966f0a347c84b0d8abe3cfa35ecb0d0d792cc61fd8bf69653143c36683c30d792c9631e834b18390c662f985f10a9d0c5618c83151c652c86044808300451dd62678ff882cf11543ba8166963b024c01d8300961b163479e85a702892a7e27c852a90b7054c0ab84a68cd719ac42d866480a73d6c0294a93964607da548c45f149f13bc60142f985f20ce41004a499e5a0ab2512ca25152229242d98a4e952316e42da8a90944b2a4c52885b7153d20762c5881c91c72c34471896692bf14ec33248c9873602ac798448392be120c0df8966918b1a3c34886d8894f02d45db425784ae23241a588c484af0d341a789f6842f095c10b44a1919206fc454449d963a127451384a114491276253849d145d2c7646588cf09322332047c08f00192c560098ffe92bf07040e6895e961b07040e388aa96130d4c6f94a798caa29e23e8c63b09de1f42143c20f05560a1a35dc50f0d75134e26584d30a552c161e386be96030e6c0da4705877e1c1257fc3511eb92bee280851c95ef0f041548f3495e71b1c708470586a21c12578cf531fb10b0616083e295db0eec603428581ae0a12541c3c105620f6a4f3cf2d1f31229e36a8dd090a30d5c1c2464f873a193a422cb95208d1f1e3638f408f830ad43cfc39f19f91e6e045811687cf0aa41f3474386a20f7a383c4f10c7e3c7a352c3a70b8a1a92353c21f036919de15d80068c9f0d443e34565873a15922e3c6551e560ab22d4c38f1db116661ca8f131a5115c604581ac8acb0b2c1a883088ab30b2c1a8852f877e0cd2292cf530a3d13761548f2289b33cb40fb42a38546394a240c50b091911ee1bb83da88770d5c17943e787823e821c2c2bb07c50e0e27d907286ff0e7c78b433185762eaa192cb010f310c5e28684e0861f0d4c4284303855e15fa17ec39d07c10a8e734847b1b4d0926192824884b3169c2d4828684af04cc097894e842f27e44a38131118907661cc85b509d21a7a0bfc5650d46348a0a0c559114d04b643182248213169c5a585cc815b13ec3534073815a01cc60a8c53114604b45f682fd184219ec3388108825b19e434081099846161c60c40ad882201cc60c80ad00e62fb42928c60815b01cc62988a305fa02b42ca8fa518a602b42c58108815b01cc62980ad164a3062056c0ad00e6308c45182fd0cde3082084c073183102b645182fd0a5e314c2c685870b2601cc5e88bfd18422ec460c8c1f0aaa085a039c0730ade1a543498409171201cc2048bd304f6095c03984130812042421d8c530a6e134c34884d90b1a122c0568c2b17aa30c42e3860f1462195451e40ad89a615bc039840908261364629858d091609ec12b8109087614dc09681d902fe0c0c02080ac825b15bc039840918a6163413d8257021210ec29b869303b605041f28259097a04b20ecc4d30ade01cc204841309b2122c13d8257021210ec29b86930d1e11a432381d884b32f345e48ba720f22f9a0bfcb6316c22db40bf8b7083b3302c6248be318b605fe2e3860f08ea28c20a0c67b18922f8c2e3812d8c1e28a2084c0730876314c2b7853709a613642048415082630d46008c27021205fc598812d07ca010461d8b6904f611a42e3814103b2163461f848b08ea06cc4dc41d9976a2f641c1837b050630e430382551505050634a8693171104b60398415087630d40bf8bd90826309c2048c0118a615bc34a869317e204b45c48bb4825b41e41878c3f0b1a) (ReplayFast.packedGroup 6 0x161430985f88ff32d643fc810301e231a2403c39f1749201620c88038ac23e4a189c3fb0a221064189906c8dff09ec37f46678a7e3cca230c4610ccd0826104848c85a30fec3d5415d82ba0b42400c0391fcd173629d8d8c889f113c72c42598782083c1cf84dd0ad209642e6444f84063b343028ed4840718043058ece824306bc09041d78bd2075a100cb9120ba38bc1008203089d16ae2d585f88ad3091c2b482408fff12cc59847fd8b26161c20c4293853e0a4c4f847fb89d613944d047f99cc2347c0758c9c813712cc04d47f78072010c0d341f383e62164420812f110d1fce20c856107dd1fc62f58fee81370fec04d415f82be057401147ef956e2a3431d8a8886930d2450147ed898e344a237c63b08dd12561d883bb14e910f621e84948fd7056c58447e782b21f9a3f4c8231c911f9e0aa80228fc718fc3f0cf430cae0d1463d47df95e22bea2eec4b300461504843409b813605642ee46338cae3fac7a144678c66049423347c79576195c55147b195ae195c55647a5940a195c519405d80ba05aa3cfc951037a21ba3c6c4b51df51dd63ba81c910dd1dd643781bd13451a963b985bf9a6e1ec22c5cf2d1a5110ee154843a88b32f144e443dd8b6616d452d4065855217bc31480650c550b4e34982d2849317bc22c854f081618aa032c2b10b62011c2ae839f07ba083c7b98af70b7e162c03281610d260922335c4ef0c822b0a312c6cd189d16a61e386c90e5916962d2866a8a8f18f42d440698e0a01a42a345c987861f1a268c6a50b8a1724321826509a2167c31246c78d9a05a232fc3c70cbe1b02071c5e301c51ace3638d0888e33e7423846a78d621acc32985d90d4d1d9e106801a8eaf051c1b24707862a1d3c38341fd8a2a07f2397c74d18991c1e3eb82ac8a5313ec36985288dfb19047cf46e1895e094c29686c389f61b6235ec75716811ad62638b308d571b5462646a787f6275a350c4c315d11a1e04581188ba320ec35b8ff88b9f022c08845bd8b66079a2ddc6cd0a5915d61ce8fc680e708c403944e989d2341c7a141fd87860e8427e81fc8a9f14343b3419d833a0cb41ae408d820e023200ac0150b7907f600a81fc8a97005458e4541802a2c8229cc01510b50c6600a8318894f00542534301802a0c02268c01509a112f600a8bd6868700542ba4283802a0d0a132c0150979087e00a853883bb00542dd41d7802a3d820e8c0151de506ce00a9010828b00540a24161802a153a011c015004503d644781bf10ad02c62968ff7081a1eaa00dc3bb1d1500560ee821f0506005400d879f1036058440c839f03661fdc0e886d50fe614b425888110df6204a028c20d04c900560ee80510d42087c14582af056a005440b88051032201c1cc820d0162203c29887cb0e6a1ec405587f68163313c14140518d42150400a81d7016203d4028454183ba075c350821f0516152c2a082af056a0f5c1e98817100a206440385cf0d0e1fdc2da8399041a3ed40f3809f1da1075e350821f0ba2077415782b507ae005440b880f100a20643538807073214c400587c303ae3c04826881a8ba3087c2a585410ba20ad40ee46a7902e203c2db88048d43087c15d81dc8d1f0e647cc85b91a291a1e26584cd1e49198663f8c0c8c9b12d47be45a9869616a210fc21f0fc5192627e86aa8bdb195470f84a30d0d028635180a085a30b4483545d589d218f43dc87648b7b06bc7798bfe8b4712840dd81c51295153627a88c885df04d438341db85220bba08dc2b903b5038e36180e2806b00d408d43dd873e0f722a3c3bf15fd0d962848a5684bf089c596425b84be096a197c3c5065d09861b2826089bf0d94599433b83ea0cea0f5c13903d5134625e8660869b0e443fc432385360c8a1a1c3c716cd0bbe1cc872e80e701cc1774315876a0d0a182c3bf046d07f636386bd15e5078636186a883bf0b440a98cec82c305841d3830483b702ec3d241d783be078434883c3070d06ce2a5854103be076c12081fd179d065e1648b2e82c300540ee405182c201420c3c4b50a5901460c387fe802b00543698282802b0e8400a868f0a9615040ef81e100a20e1c1f084cd09aa0ad483085d10fee2a7c0eb405180a20054684854b0a8e0f0c2fc83bf0a9a206c403880b0bb60c52028c8030a96151c2a0854d038237443704015843e00543f581bf0fc1005610f87e1002a07043f640158da6005410f83a10fc21a3c2a381df0a9a078402887f103761f7c83187e90cce195c62e838707822dd40cb87e680a3087c70e8050832f09343f7854b0a8e1ab42ed85f919f634f40d981bb036e361429687df032e375a18ac66719750c162e28bce81c312bc070425587f61dd2129c4af1ef9087e0de87f683bb1fdc0df880c82c306fc3fb40218a1e0082056c50f0bd900863648270803f12bc296401b803e0f0c40d854d003e0f0c1df85470cce087c05683c10752077400d8021060a0d5c0b083150a12201c3f986570292368412982550d690c563f98657029236ba182c54d003e0f0c1df85470cce087c056836b03c2076c183830509a2151c2a081dd0cae393418a83491b5e1fcc0cb8e4307c6168c368834c89a3076c00f836b015a078418383c1100e2014148881711260d3210fc01f077e202a056c01f077e202c00f83c3103602b400f83c1100e201440485090732))))) (q (q (q (ReplayFast.packedGroup 6 0x6f4454407d909201060de88c0802b1284467801500821b5400f404180fa233c250801520661ab402080b104b1010615d86d50a5a20847fb84c707c60e7c355837506ee0efc02081650cd20744093813f05fe0bec167824303ae20b2058c6d51fee0aec1f183410a5a125c0b4847d105a02c42ec80c90a120c8449b8929064a2422190c5f3203e243a0b4c5bd120624dc47388bf015e24ba03ec4a100fa0052057c2ef0f0613b203ec9b111a9005625088cf015e01f40b48014841313ec369852a802b24b4819893d0412005445e8cf10f861c541904209877a142449183dd102905a603e80af0942233c0b49033124a142448f820911ba005445a88ef172e33c2104d033124a247c27785b50732256a0b4c07d015e1284467903304120ad400a81690b66234a190c6ad0a1612bc1fd82530922131c0648757091905a60b483210d4e202a1eec8990f850c8627985db209a21143ea839b0d3105a6356850b125e12bc1fd816904a6093c31f84c72042240c245857f1e5d093e1fd8fef04a5082603e84a1119e40cc057850b04120abc06b81151036025c1fd84468413082412786a70a61093e1cd83991155082640988e7117e23dc0ffc39701561424127407d815e1284467903300fa1f0400a8927127e250449885b30c7605a62858473095e0fec1298fef098e349c81081091ff208243238f2f1c7e318c75e407da06601f4491893f127a1b340b4852d187a125c26b407d80fa224c493407da06601f41e082af0d8e035c4158115103615fc00b809506f901f6819832103fe1b346858cfd00fa0f8a0ffc813128223a447c829103fd0c86819828b1026234c44981ff89e624c447488f9118218ec10687b2815f128446780af07ba40cc0ff8259924222d449286fb123d07fe00a81ff11a1005681982b50782384c06b8f7304b20f9c08b85f5016e02cc02f8e0b2086008c2bf8015064204fc5c041ffa066143415a841b089207fc2d984f30d5a1764117800310620e6c4224449926e22fc60687d50fae0a943c3892f0cda0bbc487857f1205106e81986ad0212143415a81ff83fe1ab42848449105e15fc0b286690836053c32e8dc11baa181c6d7482f8a1213cc4178b9911d618f4330482f872a0e6c45744499172112447948279e060b9220dc8b10df6241a0ffc82f126e22fc49782ad0a0a0ef427a849b08be1af43eb841b0f0e07fc22246e5877624621eec0af0942233c81983dd124223744928399181a209c3ea43dd894202bc467903311a616f405784a10be624d447083dd11721dcc05583990a121f0c1278f0111e63afc157857f121117ce1de8c0d12321f5446f907d115516f61de85bd164623d22dec8e1117224a438988fe815f128446780af0f82230449f8927056a24e481989410b7a1f0c3e487850f0224c433682ef122215fc48240af919e12841e690330be6248c490892711ba22d44928f7107862ca436681690ee613dc2ec86530a5a23bc3e187c9123e125c1dc82910e721e04456846f015e34ca2f9c9e711aa1b3429684971ee217cc81985d30dca05a45948a0309af135c49688b711be23c440985bd0736400a26bcb290ca61b341e1863b09ae22b631d85d3204e33c41a087cd07be1bac1ce87110bae289477b44d7915a13cc45e88ab1026135a501c5d3187a204c0d98ef70c76232a4f3d033127a22fc49b894111ce204c05583971ee22ca436681690a0e176432988f7125e0ee41488fcb0e621ce43c28d33036e3de2237c45f08dd1a8622f86a08d4f1f0c7808509077a1a9a4adc253099220ec2ec88449233279c70f48f589e63e643b288d891b70ec454948c985721b247fe8e9f114f17ac41645358b723e6429a87ca91333c04353489384a612bc26384c90ba214b2447c49b08be11aa443c1bf118122160df88ac9103175c74e485b8bb62112406c85b101a246242dc2950522236a420c8db037e22aa137d04d07160d2c13747dd923206fc45e44d989b23afa137c26f0fb90c9631d83248083090408c81150ad23bbc01b805b0082008c2578bae816302c408b48318caa22e2417c655126d20b6315840b1fdd20ae4748941120a230438989308d4f12bc353421f843e09d235ec68d08be1af2414c8b3122604d447d46998f8a1a6431d88b6904f1f1467c891e8bab196c2ea48258ca6137a327c64f130604cc4d6464f825e04c454743ad80760eb223ec2bb0c9d0cbe1bb8b1083ff0fc423e401585520e7c1078281065e07fc00a48238bb22d6a410c0d50102045a3bbc4510eed206e08a81170066031226bc20d05222b92072c0e5070d11261cd8b98887b14441fd883b08923fbc21e40e58a220fec0728448887b135c0648b87087920662db8c8e902f16e456e4677874219da072c0e51dfa08623dec20d05221ef240ac8e51f3224f2409c5b30b6e239a104c209091505c60b880a70152256a0b8c171109d2046440885f01562212319c3b70c65080e306820280cb1b540324051852201422bac3bf0ae9023602d808c84bf1a2c12f425b8d1a096a10bc16d042d124622484910b1a0952407c63b1341203614688e4901722b447b85bd11e920260988a888f5f0e3459b426f8dda09ba3a1c39905221eba309ca6f0b6629c22d5c31b1dc1133e1df874289230fec70383fb0a22112416884cf0b55118623084908bf31f9c3ff45858b4e) (q (ReplayFast.packedGroup 6 0x25341808bca8c87045c08a807f094d184615a83e28bbb0ad443e441b810a106a2e5c54b035516fe10682910b7e0762167c305059d17162da839910b516f606884468ae32d1c06a850181a214022adc4eb09ca26f22a2c51120c914ce05d86868a4b1b2c198450187d6008a180c08b06ae14045a384b3027203441804501896615c227ec2a5111d13c60e0894489bf1494606447f8536235a235c3a50d5110ee2a28b168847240c67888fc877726f423789d0876f33c44ee43a98caa1f1a1b4c29106d10e9e32d888c872b18ec4a7437d9f3a33e21b4c5010bb616dc30842e1852a255216ec4a70b9d0a860198d30846b197415086b90469046e451811a84bf0e441dc825e845b13dc3458391015608b47cc87c30f9a1d543759016858b0b241d98ad90e15098631e86850f6a1edc3c287c508fd092e59f875316e508b62dc80ab045a3e62112c2c5044a0aec00a86d7032108964fd82e1058a0f0c15d82af056a0a2c00a8225019206441ec8a3713be254c4f7868b072a0ee410685b50ee60b745d187c30e2e1cec3aa82c70fd209841258147145e141c0dc4225844a0b1417083c305760ad4145801506d2064420f851507b2112c2ec86b7146e277c4a9868b072a0ee410685b50ee60b743e1873b0eaa137c3f44369858a0abc4f742e1858a0aec51a42c5858a285216ec3950d160b8216dc15316910b162de82c505160ebc00a8a9b071e0f443b087c513122dac6ff42c5802a0da451b425f841a16d434582dd05b6097c16243698b7a0ebc145836885bb1a2c80e82dd04510da62cc8a2684532be411443358a122e62197c013001e05aa192cca303023592112c015044a0ad415782bb064a0a2c36f85d3146e277c4fd8a1d13de28d43458b53073208341dc863d0f861a3c3aa82db11010c9611282bb0d310c760358162862b021c040802285f3047c7e242cf8422008a0f5c0b70ab503ce17c833480a328541678a34802b1cac02881eb0b8a03cc02881eb05720e9c00a82250da2098c19783e0861f022c0d2425b83560bfc0d341f582ae054c0e841eb80a202e40288225056a00540f583e306ae06420f5c225002a07d412d835700a20ad4793837508760e9c0f0823f0ed207ac1828879140e0ab435c830e860b0b34182807f03a10c3e513866d145d0c1605982cd0fce080403781d0847f0e9c35186e3060e0c2411f81370422008c03f80d5021d096e02883a7044a00540f082b504b6017e10783c101ae0f9c1be805f022d096e12d809f146a089402883a7002a07840fa8305209a1f54386895313f61c44513430592f229dc539879d05921e0a12dc015044a014415a868683eb089402882b50b9228e20f0c2b5126503ce05d86a6817302ec2e586a680a302e41d2825b00a22b8432186450c72078460d872503ea03cc4d28ab5077a13c41828ab9059a14cc132908f094d0c1624d845f1c3e0bae3ea82a508d5098e368885084b7014411280b90da2214439580b0817302e44ef4237819e323205cc0b900a204b415d86d107420e1460d82371fae17244998341075227ec4a98a3904b629f453b8a8101560b24211425b841a1a341c88a0705921d543a382eb144d08860df89c283eb0c9455e40b991c607d4028872518360e843688677168a0da41db868d01620e447eb86571f12083405c41f580a21c9460d80b10e72014439282bb060901460288a3481730b2480c831480a3277c1128051074241041a082af0b922e8c49983c11f6e281c51c8657055a1f5c3a78a0714720edc32b87e9063a07d4110820b1e9101464ef89ef044a2e8c1dd8357083a014411e83a107b60ea41488a390bb6083450389530cae1e9c1cb85090ead01464ef89ef044a0eec5d18357083a1c64106830f044a2e8c1dd8357083a29741458a071472254c34687a7072e1f543eb87d90e661b9c374873d0d5e0b1c0288263143a032412d84fd144e1bdc31c8b73145e173c16680b9016a1772187c9ef17460eec1128357083a0a2c1df83b913be28e4513820d0bb61424826801b0fae1f640db87870e7a42141318a2f03ea0c3a1ddc9df13de08943f585c917460eec1aa87b28fd7089434c83bb974608941d0841d077624cc4ef89ef0f67083451c822193f6281c28482208777277c4f783bb0f66254c1cb850915da1fa64fd82c9140d0eee1dd89de8d4f13f47da43bb93de08945d183bf0f660a2c3538953072e022c10685db077614248268aed00361f6416380c90e7a0444131853915dd1a9e10685db0776254c1cb86a70e621abc50e47b3844a107451c479d94e60d1453b478388462a023abc01b0fb21cf4131825b0fd2393239cc1bb13311cae0dd89528e33176c51c46af872e416a162c29105891aae41f81a48d4f1a3478087390eaa2094357469987b206421e3c3c70e721e1413181f517661e747ae46898ca61faa2fac509168517ce1e6812c89af145406b84d68b7b0d2c4fd44d78bee41d2248c66d0e320b9223ec08b0e55112632a8c7b10650e4e06a802286030c040d542eb87260baa211c3930e2218fc5a842ef8e221e0c17742138426108a20dc07f00450f760df89cc864b06fc4e7406f81aa01ba190c1370272008a167c29513dd08461088eee84b31a2423c86828163005405841d78a0a19547bc8f3919f1073e1de87d082d318f41ca8660824f073c42340b19072) (ReplayFast.packedGroup 6 0x19cc00140078382001c4a1401b80364102125c503093e137a003c0071795028e2e581ac805f022c3cd81190126028a003c1c1000e253a00dc36f0035001e252802f10c626c4431802f0786001c114c08b09660c4a10ec1170a9604620fec3991f3233e454741a5930a263c5248cf8805f001c18f82890382253c431802f06aa053e0ad847c805f18fc3f081c11291006e06b87a8800f218c0a789b10036218c003814f005e07040d282bb09ce109c0fe863d01161e6c08c80c90126031401d821d137205a44e0421d9f321f243c087c30e2a0b140e3821d1392265c1b283550f2107f627389c7137e275431f82cf1819071e31d888e829f001c01784270ba6006c0a78503038220640fe81c708a2175c31f8ed683fb26f43bb89be838f139c4e882c508be27120a7c503038226343bb898a800f218c1d0814f05762c0c368800712660e141a0801b038e07040fe89b913921f8c4cb41fd884218fc125899d089225c20e3c1c10469053e431802f003607041878951038225540e0850309ce114428f87931e021d2c6068b3f051210741aa8948805f070400d8863029e00bc0d28b2b038e26fc4dc81cb02d2265429289c0838f254400d8863029e00bc0d28b2b038e0cc4365895908be18fc17541c784962cac4cd81691362071a0d2cb2b038226344c28987073233e431d86610f86263c3c286cb0cda0cc44bf402f8382253c4a88863029e006c0d281fd05ba255431f839112ae25143459071005e16d41dc820d0f9e1d7416f829104510b7626b894c83fb07f44ac41a58382140c595898d130626144c3839919f218ec3e187c90cc2022c38a87850f02263c336846f12fe04a41aa84d7034a13c40a3815702a60ee40dc80c905b9053e0e0831f10c6053c1aa841d129e25644a881fd8c7e139422f82ea829f07f44ca89b9068a0b240a78b2f12ea1acc4e041fd86fa07f4125895083fb07f44c9437d8c7e0df44e487e1132d0df631f84e508be092c4ce82eb85d630321bdc3c1055e035c1bd431f80360c3e0e0894685d30abc8284235931e26144c3823512fd087625f8f990f961d6c3e487490f8616e41cc868b076a0b241748755043a10ba125c63f068a092a162c6fd1f310b062da8aca845b0ef41dc8a7a829f053c116426390222272116c3b3059213fc1a2849f0cb60b1418f84c10ea10816106822c83d70d1416486328397127c0e541d98caa196c4ce41cb868a17520e3c9c913aa267432083450cb602d2017c4991521006e017801b09ca13ac0e388b6803700bc00d81cb1775006e017801b039a2cac18787fa803707640e680e509e200bc28d84e509d612ec25c8b2b0ff6258c4e08263041a20cc2ad86550fae0a442ed87872106006a0ecc02f1f6e07343fd41b7865e005c7a680c4805f00bc43140b58f721a72017cb9b08422f2c7db84f101ca00bc1e18f2705162aac1ab81b7038212640f58205016a04a4160839903b20df41dd41d988be12640ec87c90f0211b2160c45f09320ee401781b70382140c4b4843d0c761df415287810f2a1f247ec8f8f19f217fc1b183c6840b07044a18949038225540ec85bf0f86027c38a82c10b9d07ae0db81ea816b0b2c7db8357073a1aac2b2856d02ae1c9c102402f816a07340e089ab0a2e120c0db89a907321b6c01780e5101e1982017c517090607340e081b713520e64017872508c21f543e2869f03b216c44d382b31635118675f8c0d055a264434489a28583032417240b597360e740db81c10396145c1ab80b501ca0b04230838505763c9c4998375084207040db84f101ca0ee4074883f089a04a44ce87d11335118642f885d109a0e64330863b10b10b0628b80b501ca13c41ce81c10dae154416084218382253a160c2c1077211342108b231339113611a8958858325b411a895c816b0d5c1ce8a831f6e02d416041b7836e218c187c41d06ae2e6a11ac14f046906de4318b9b0382253c267826308c206dc2264289838225620dbc1c1093e3edc27883b90a0606dc4e986bd181a1f543eb82a50f0e42140a3828902520c3a0dbc20d0382140c14889591066176c3eb801b0f0e06dc84244cf88c20d5c1d281c10a06072c42f8c0d0fae1e1c42c885f08e64214336814710a61c142ac82cb0b2a412c33283070aca14fc378446181ca3edc5e5444d8382250a21ec96b08de258a187c357061d10864cd81d91411033e06b80ce842b184c53140cf8bee2d6a05ac6db0dae0e74541409d842a033c21080b501390dee40f811686f3052c41e43698caa283214cc29913c10c16230848c8603053c5e342cf89fa1f52123c14f118d08fe1ce84ce847b1a4428a844c81cb03940e0895081cb218c1ce84f106022e6c1ab80e515562f2c1318851057608f41ed837906f60b3c0e083b912b207ac4a1850309ce0e647cc85b90f86211438a8f010bb20ab4329843c83d707044ab40e597360d5c28b81c1179603940f5823f048d07ae5e58b9b06ae0e740f5824783822f2c07289550382140c228824712da1f7c4b1424783820ee41b4895881cb109c5cd8357073a0f0c20e8f27056a174c4ab89550d22250c2d9800b08a21a2c1dc820d03b20e643a187c30bb21d5416380e483d7078415a824703d60f6a167c2cd01d2021403f82ce848f18445e5423f8bba2f2a0f5c37506ee08fc0f58305048d0c064318b9b0382))) (q (q (ReplayFast.packedGroup 6 0x12b600384ac88bb001c22e445b800e116a27ec007133113c60038a8689d7001c55344e9800e2aba273c007157d1396003892a89bf001c55444dd800e2b3226bc007159d13460038a66899f001c56044c3800e2ae2260c00715a512fe0038ad48977001c52644b9800e2402252c0071531127e0038a8a8933001c54e4495800e242a247c0071275120e00388ba88e3001c43f446f800e2952236c00714d5118e0038a6488c3001c4674459800e28ba22ac0071349112600389ce887b001c4c443dd800e26ea1d7c00714390e3e0038a34871b001c22a438b800e2af21b7c007158d0d2e0038ada8663001c5364323838a269a170c093020e2d3a14dc1c51431077633181dc852b12bc2858efa851b10fc36042758d261a540b0426f84de250c054894c84df029405389da84b30dac3a641a5800e2abc1a28a9c82d313dc345836e816711b42f981bf034a1b140598169034a09641d7832312ad09660df850f130a126c3c685fb0436260c2db84b5130a0fe44c685d30bae186a0d2c0b302d206940df829b167225620d2c1bf128d05a605981a5037e05a411086c513a10886364818682d305a44aa834b015a1b2474f8ffd092e138c3b28b250f9e194c32d86ed04ea1ebc4b841a5816606940b481bf044209647bb89d484b3141c59c8331051a03a44ba41a5837e02cc0b481a5044311244e941a5871a0ebc0d2822101d225f2110c34b051a16644e041a58a0e0ebc31e834b0caa198481284e31b3d05a60b4850f034a06fc4c68f07131506960df86970d160e344c580ad0d923ff4803850712de138c4c185d7130a1a8429a863b08523b7a0b4c169037e26347bb898a82d306fc1c6898f0caa0692059c22101660e2c0b4845108b206fc4e48965075e096414a8ef912ed09661a58599137108860df822108a2255a110c2210be508a60038952844308841c580b308a2175c2878507075e18f41a584b50116149c27187650a8e1f0c3e4828b0e2a1ba408b8119019206e412c860b0c1e05f476b4221837e05a44ac40b382d202cc0038221037e27244e288c912c902ce003845101660f74059816908a206fc4e889d5119225aa059c38b02d202ca042c08504dd02ce0df80070452272c4b389cf000e089408d86370eca1f0c3a58b3f01662662114c2e10452258a170c34b075e0e3c77c88c9137a25ec1708598871f2704114c4ef08be126c114438b88a20e2c0df898c8717118c0df838f130a18ec2778cf90f921e04447426f857211820b4c45102d210f41c5826f08b306fc4e3426f871606fc35685fb0db211643e18f01000e270c1378977208e3fdc06b882288b334a44dc438b86960e2c1d886550a0a2ce470f83310faa1f5c3e286e908b206fc4df44598c7a1a6c3058682887b114421e416988a205a421ec4630d5a19540df898d071e06920b4c451087a05a422c436f826a117c69487c30f9a130c375836f0e2105a60b4846d837e25420b4c11b0a0a0cc40df89bf135a13cc0b4445988b2112628283310891118e0df898688c3074408c4459837e2712228c007002a113627d864c889306fc4de443d8a1211240df843c889306fc4b1443d86622592201c007149a100c535431b887a16ac18d8e990cf23bc221ec6390f1e0c6c771867f1d3510be2178a2b0c7a27e2217c63b0c7e27fa215c01d0709108673381051d8d10762c582ac878f001c5b741fd83fa292a1ddcc4f0ba50ece283868b09de1a821d4c00713bd0c3e24d8f9d061d0e9e0038a948727001c4fd43918a0a0cc21bfc655074d0df60038b0686df13bc320842b08e219aa16ac007140d0b3e00389ee854b001c4384283800e289a0c8c0070321092e0038a38846b001c51b42298dfa34a2109ce1f0c760b3a0f5c5b1017613720eec15f091d001e5cd80071795076679087890f8507360ec8458838320a40e08808838f195432d8aa4838304bc09989a081d30acc06b879a80bf017c2b840e5892a29ec1d98aa4816717ac28a81dd0cbe084c31385a10505017e0098384800f0704003805f01660dfc0e6894a8167001c02f82b90116046405b80b306de0e1407280bb0f3603240748973136e26bc1dc8e1f0fb61c6c54282e503c2264a074c00700be0ae40458119016e02cc1b7838501ca07340f584f101d20784114823481d3139c00389ab1346260441980e90faa134415289a9038e2682114c0e910a107ae02f808b000e0ae408c80b701660dbc1c281cd129607844ac8951077a387c3eb874f167e25220e5cf7b05a9039615c820f0bde035c69d83c515f902e6108839280bf001c43181e1129202e4431805f039613a44ac83c30452254202fc05f12ad02e602f800710c60ad428b80b90dae0f8c1ab894681730f0c793894680bf2554431805f0172139c22880e50496001c0f08949056a07ac0a3836f12a2118c3ff40e5800e218c15a85c912b102e600380b91299017e003886300be02e428182b509e208444a684e708a20df482687db0ebe147c072824b0d0e0dbc4c380b7070b118c2fc40e5893e03921bec00710c60ad42e481e1131e2674072844d1381017e0038863056a078402f436f8d0e20840e84331893629e218fc6ad07510c4e5cd8ba2861f13bc23742eb8a0a4212116c3af04590b7e06a854483c30e7c0f042dd8a0617d2108c0b30421026e288809a858b150478580228513) (ReplayFast.packedGroup 6 0xc0c195820106aa0d0400d809d021e025c32980b5128608ec31e9027092e14b436a81bb11c902d6143810f047618f41aa809d016202d450f812f12a902d6087823b0c7a0d0400d80970ca61b542968497204e02d4279894c84770d54157801b078230b4130409d850e0a14157801b078230b411d83e3013a0abc1e0801b0476384c142810f185a025c32989571442278c15687d50e1a13b4515423b850a0f04157801b185a0d5411d80b0850b0a1414382a706aa02c40dd8958854f0a1c142810f0c7a006c1578e13021e0f0461685fb03623e043e686eb12b2279451184ed14590a16142828783da006a142c2af012e0c0c1428e1306560802142c10f0c7a025c329844714923e02097c12f0a9909de31f8ad0821f043c1818946821f025c13b8355055e006c1e08c2d0ca60c0c0878285050e0ab43ea87c50376108a143c3970682194c550890509522a5a142c27706aa006c366850f153e09f60dd80b0821f09dc1aa8303021e083c0dd88d8821f025c13b832b021d09de157801b078230b404b86530606384c1f1871f0d9a09dc5288a53055a1f543e282a71bfd09de50089fd0ca60ab438089fe814712d4343808b0146045a00dc27d04ee0c0c21e80970ca6006c24c82ad0faa1f1467883a684fb006c1258277012e194c15687d50f8a34a41ee80970ca60ab43ea87c51e4209da00dc01b055e2eac189401b812e0abc35b801b06560a1200dc097055e1adc00d4277802a08d2087c3c1055e3d2204bc097002a043c11a4097821e0f041578c2d012e0d54130c8d3047706ec4ab42379cd617fc73641eb89f60052087c097021e0d54189410f812e043c1aa81bb0475043e18183c504522ca408786d512aa07ac11b895883d71f543e282611286251c31e8b531a523e040f589ac84c30d345718984846f0abc82385d9046e035c0f68287103508ee05881ed81ae3d943e9840d05d1043e1148b29012e0d541a0830312b2251c34b863d021e142c09f85d7153e362410b80b0821f22a44a8814b04c100de0f68651006e046204bc2af012e006a04ec6cd147d025e15783e3055e08ec13b83c520820db41b88373066e0ce413e8097013a0c5c189853905b6106c0874317822a129c092826389f2107c18b4097878a41041b6833704fa0e7c1d08263075e1b5404b82898512111c6198a20888f16d42d989da8513287c4f085b91475025e15783030a1a045c08a881b012e111c20685d705110ebe82083a1073e0c0c11a83a904520e4c1d78713050509de1e28e28847709dc11d42638c2a174a0e8c21b03a2098a22cc18102ea352222acc7902de3222099c9fd025e04ca220cfef1fed096628b8dfe815304c41d340a7814e02a44a14241848207c412c436982d23ca21a7cd59030232521a4c1c50fdd0c8e1a78348861b1e9415cc65b06d10ad60dd832282d305a415a85a2845b20147f74169845a01447be805109f205a422083a3045a022c10882b90ac2101c8168fee8573106413d83ff064206b40d38353065e1d047f3830c82d308b402882b9056a3d947be84fb070202cc50c8a0f1422252c509816913ed0e0628688930701110602882b9056a224c37041698a0e05a2116c4b500a106e611681b887cf132480643c789923ee21c5c7ed1b250e160dd8954870312d41754363896a02c2099c9fd026626f2192c50b096214a218fc29107510bf641f81ac838f0c7c0e38aba85d714b4361852685bb39dc3068eda84f30bf413c42c188da005423842618a0a1954251826081971424065851d14be1f541b18aea8147041c05142ab8296303435c82ea854f18f431d8a4a84cf146c15341df835e077c13382da854f0a9c167422b872e1cdc11542a7855e0a92140cadf0881085629d85c283c3078452385b914fd07862da85b31481074640880a5136d06c610a81b10b6e0b020d8c8171591044e4b085b51369023e4b488191365012643d82d709fe11c42db8510808f0034047838106e2011c2d880490486044a0d2c1af09aa136c0d880230fce019c24641918a360a920accd5b0302325a0aacc9b02ea36ba042c3250316060c63a406f8ac2159c3164051825a01441088015056a0e7c1f183db078601bc36b819102b21f9c0aa8084832301bc028847c80df078416a80dd0a6601441e682b5073e0f6c1e181e106fa19a400a83e30dae17ec037837504220d140e88117019203541a282dd0322069425288270f3106461908459046a08a40c8824a83a3005420d8459046a08a41258393026e064631b839b1bf21982037c21b1c9a3a3415387450ef2116a028c01500a204b40f0835713621512028c06f03a2014400a8ef90dae064405984550986286424f85c70715080610780d707ce0a041e2835880a301bc29281d100a2078410042038406113c303860f1dd9014600a86dd00a20f1a100c79b0192116416a8491050507461ab812c80df01bc0ac819902aa0744292811880df08440458385044a0aac1a982010966069c0378320870b022c1088119022e02dc06a838500451516114823507260b54589824a8a6b0db441b45338a66149615a812c800f001c5aa451f800e1fa2028c00700a108960038224802b001c00a40b1800e02c20b3c00702cd014e00380528a37001c5c24517800e2daa28ac00716fd115e00384568a23001c4524503800e2b1227fc007112d)) (q (ReplayFast.packedGroup 6 0x7f40d889e314420a240ff41fd83c6076c36683a1147e076c27c81e303fa0e8401681690516278c2848767019208ec7be422b8742255a0fec1db0d9a0e840f0802d0bb628fa0d8c02d0742076c366816914e208341ec82bb051606c456584f5015606ec187822a83c70e840ed89570376061c46941e183c20aec1d08a3a83c30aec0f1828b03c2287c016820d0b723e643e58735040e25520f1c2bb02d227820f0c1db09f207f46c9862505760e840f041318262078a0fec2bb11a206ec15d895483c328c451e895514761bec514402d85760abc4f881db03fa1b4c15789f303fa00b40ed86cd055e27d2016c1fd0576076c1578169025600b40f083bd047e1764189897312862464127897686270abc15d816903c2076c0f387c31e023034189824f14890c4e15782bb02d207841ec89eb03ce1f3437584f703b602ac0dd81b5061f02c409484b5011611c211fc23f108900b60b4802d1286076c27c82af02d206ec46b8d9314861bec522402d855e00b411fc4f709de25d2016c3bd0b6a076c27c816902560abc34f87c31e02387c4f689451b2600b20fec1db189e0c9415789f5055e0aec0b4831303c21a5c2e9830f03fa000c32a89ec83fb0abc15d8325061e0c4c34b81690ba607843298669016a0ab411f87d51a461f1477b863b0c7a07f2187c30f095e076a192c1db0c4a0c3c1b182af03762512189c1db055e0c4c16b89f286270e8415d81db02d20eea187c52d03b50b1e3d68fb4856f143c77d42839196233446a88d30df622a2133c1bb10ba250c42b884f0dca217a112c2bb044a0a9418b826704e302c40dd884a84cf0aec11282a50a1a1b5415b827104ce185c140c4050a9d099e140823b880a1f4a112c51b0b5e146c36a8187038602c2103c39720ad07e628684b51efa033c17541db802a076c11a41e3861e33e20edc1db071e0aec09641db82d2076c2da83a883b7076c0b483a883b707e41dc81f9050613bc0b4812b0d3e08343e1868b044a1d54163820706260e74277869f0f961cd47e5809f03b6078c3e18f01049a0d5c183823b209a092a11dc357073a17ec00a869107860f7c787800b070e15ac2e786470a920862103c24d0bf60afa0fcc267025904ae1cd8399128501ee7658ec1083201ec71c85911f56395c3058ec30b4e04ac31081b31d1104ae7608c13182a3b247ac866f040e3b1c0c8872880f73aac760857700b204ac75580591d8217ec03d80050aae08ec3908ecb071a395c3058df71d8633942b381f908722e3c76486a3064901ee7658eab1d8210641c68e570c163b0c0fc8ec900f60f94192407b9d92016476085771d0e124c03d438d8bf6108402c8ec10aee0e34811831104e5108602c8ec10aee04aa1c6cf591d960f6415f43258cde3b1a11dcf8b1dd5068e2c681b2832f1d641c641918322129418b8199034613240cb85bb08420c9411d838a88430644252819701160c5c1ab81a3089a21cc3cf812f0bae14b41ec84210936227a0cbc4c9032212941aa81a3068213544a481970b7625620cbc3b50a12065c32b86b112a21f5419282950f8a255c5a9894c89ab064425281a30b7613240c884a5011606641aa81a30682113426a8a3f141a0b2458c8a2c89ab1354505819709721e7a26acb13037a219a264c4a501160d5c43281bd128d09061bb824089871bec44844b98d6a3df2168c2d11ef912ce28584091b36123207ac0f503a61122254c9a103922162252c08b08b3116442581c9129511660de8f9488ab14342de44038e1e3eec1ac4297942e21a414b89e8879b1a5c02884028323022c0c841d1902207421d5c45908a90e2e258838a809316c402441dd8a260772059c3cd01650a8608382a081cb0eac07244879c4e0052233c48708cd0e961d2841c84bf0a4412f434384ea0d0a161c6c90d750afe15f81690585124642f81bf112911fe0de89a6889306f44cf443d92b221144ab42e9837613f421e82e90e0e1122151c2a308ee11d46d7444f9b460a8c23c8e54846f203423f42038406113c2488236893f3f941294491889e180c3048e7083a3074453144839fc2071423ec1bb10a911c60d6852f016104ee0d3813a888f005436983e2887732b40c08d7282b3056421d85ff192606046ab443b993206046ae4423802a114481985a280ff01fc7e8441d802a06420f5c1eb09f606421eecd67030232921bfc37f10dd0f162eb8217085e359a1d7ce4d19c203f4746434790ee21b443a88db10d10c8e1918346874b0e9436786a8874f313c05843a1a06600521c1c0a7135a029452c413b827602c21bdc14b02922812054c49909ae04d42244007800e120c25c813509c9001e00380a908790dce0dd89a286e306fc42e4337866e382a1a6cd9b09150cde19b85970b2a16444eb4337a0760cda19cc5b114d10cde6ed87a3083109663e2825880a301440c8432b8d9e0e0a18bc6d5030d04be09789fc8607019c1908a6885bb146c16e42e989fa195c22442dd846a0a9e00a82a4850b35643048d5a813b0274058420f841e0a12143c00305ba18042ff8e5e850b006c1bd4261837618f431f89be821f351c0ba8c76812f05d463a401b80361b1c04b40b58a7e257a04ec13f0a5d025e15783c1003602d404e810f185a098404b42778876412a130c71f0477194c100ca3d1452107451d412f8c7a09da05ac2af012e) (ReplayFast.packedGroup 6 0x59c0c8808900ea103c07e80f11eb103f60c8811d1a71038606e851b01c21dd407a82b903320a2c7d48191075e06c407e8cc908ee338c207868119ed06c66e084771d6a103c3408ed281eb378c07a80548333037428d80e10eea04740cc80f105723b220ccc0dd0a3603843ba82b9023a34d4764806101fa33ca030c0610a3604747b2406181ba01820bfc7f5081e1fc207fc0ff020a327a0b9ca110c762862076c0ed1a41054610089fc806b00d408280ed01fe146c08e8c670efe06442078150806b146c08e8f6501ba00d4030c03f1fb900d628d850d023a366c0c386cd0a5200d408280f9051603744218199032205cc793839d05e60dd4030856d1ff105ce2eb842f19cd00d614580dd023a146c0b9817f020a03e40cb8191006a0f8c36681998972339466386690f3e11e467441978516210a0bfc03b1eca3f720b9c10501da03fc63381730322054628d828b07c61b4c36680ed023a05420b9c51b062e0414076811d01ba059c0c88035103a103c2dd8d9b1a4234b468d8d2b1a021c7424084770675059e08280ed01fe319a0a8cd3915ea337a08ec4b50a35005600a847e81ef087c2f18b048097037402580ad051d03d63648e1681d7037422c40e781ea06c4224407981ba06f425440758a1a192c7f48fbc80ab0374149829680a7196c32a8ab08097012c14e829f13b1012e14c8a16802b074c4aa4009809601d464580091bca063400a404b80ea322c004804b009a362c6ec8053066e377a029c075191601346ec804f1bc2165c0258d8b0012379433f86791bda398c6f7401580ea322c0048de500f2379c02a8def0cf219c46ef8ded00a6101c0028de120ce1dc437c801480a701e46f380e70012379402a8def0ce237b46f880791bce01d464583f100a602c4845854e80ab01d464580eb1bc2014c058842700f2379c02a85610bce00142fd83f5032e1daa075c079080e379a03cc0091bca19ec6f686751bde1a046ef80f70912362c2c9862f00aa01d464586350ad6352c014811d00f21bbc384815106222cf432383f901d503de004859b083201d607b80091bca01d40b384151bce00246f2867b0cea37b48188dee82cf03dc0048de5031e377a07bc4151bce00246f284ab01ee362c2048de1082a379c00280091bca064419b80b11bb2109c02c81e30cf637c46f686751bde0cb47ef40f78812378420a8de7007200140048de500ae19ec6f88ded0cea37bc8298fe71bd2109c304816680eb06146a5405580aa00246f284a3093611cc03a81e102e60014272808b054a03ec6658051054101d60048de503fe01d407b8d8b08ee3784207817e81ef161c0048de501ee322c0cc8ddf0a5a19fc6f68b0d0d9e3d8a03ac1ff001237942518def202a11d433c86711b1637846ef8ded032a103c2c48ddb1a96322c0028dd90052040402680750de61d6422d85fb1ec507fe0048de5094607f67b280b083c300246f284a30936139402a817f81ee322a02ac0091bca128c24d8de70cea37bc46580091bca07846c584771bc2164c6f384730cf637c43408ded1f66377c13683f71bd60c441a98dd90ae605fc02a8de903f6154c2fe8f5483c3379c0048de503c2164c6f080531916064425541e188e6379c0048de50cf61a046f68f5f1bbd03de02980e7880e3782029c16d001237940298d8b08ee013c002810107ea3eb4000405382da00246f2800500a606546ef8101000203dc33f8dec80a70014073804f02da00246f28d4b005201e437786f51e1a1e2c0f0805301ee37b423484ad08e619a46f886b71bd6040421b41e1809e05b46a5802900f21bbc7c580091bca362c23b83f481ef039c00480710ffa06cc3778f8b1e1a013c029854308e60fd2029c3110666014a075c41d1e7d039e027816d001237946f790670ee219e433886f91bbe37b400280e7002b005408082a4802b037400a80750bae00a417f8d4a81cf37bc0048de50cea379c002847520ce19c46f6855f0ed61d641f880e70f3e0374343803f07de109c22b40e78a160d32029d08d1bb100262098c8b0822379c00280090c1237a4202817d1996009c6f0804f0aee0782004c413191600142088de700123414075805303f900260fe80f7199600246ec8413191600142088de7009e05f46f485530466039a07bc0091bb2104c6458005080a378470c80e781ce37aa004c413191600142088de70af201340048ccb01ee009c03b86f3067a10143ac87a11bc211742ce8e19085a15543dd8deb1bd237b46f781a38b4e068a004c00903fb10146f0400988261044645804d1bce15e40be8de90aa600220f1c65902cd078675387710df21e5a0d8c1c910ad00b60b481e303b607f4366802d040e250a016c1690362076c0fe812b1ee2176436683a10576078c14481e1005a0a2c0ff894d040f06ec0c380b083ff08343a18f990f96007c39a8fcb040e10a44a883b3129d07f60f181b103c200b40fe81ff0456288c357895884570e642e2833509ee25320ffc7310e6a3c043e58f99209a288a0fec16903c606c40f0802d13b62794095833483c706c40f0802d03b605a431281e31286279482687d50f8a0eda0f1c169036204ac0ed862509f20e840f0802d05760abc145820d03c62564352809f058e0a047b241e38b6a176c0f1843d09de253a0f1c4f70b8906c61d081e1005a0aec0b481e30456)))) (q (q (ReplayFast.packedGroup 6 0x12fa01bc2cd00fd002600382dd04520ba4004803700a20cc42378b13097500de28d82a50162046c47140098452001c16e8009006e3c843e18f01026a02a426f4037800e0b74114851b054e12642788ebf04b21f52004c21b0a2a0b7427b851b054a003c055849909e23afc3ea870d0f8a2c040f38227044600dc00440ab89ee0e6c345863d1e421f243e687cf0e921bac58080ab0a3e1d72055c36705d901fe007807f0c860344093405f884e08a402f800705ba08a427b80e10f9a1bac3e18f0101562c0409480f3015213c4237871309bd02a675f80a8815702ac1988ebf08dd03ce096839d084e08a428d82a5001e06ec05883571e4e0dd417e86ab0336045c08c809316150386213822905ba33c47cc84630452017e028827c800f146c152800f025a15fc09c851b054e04b4152801b059e0ee407082290726001c02f81150582140c055827d0a360a9c1aa80f309820bbc26e4115837602c41aa80f3022a08142e384ce822b171c26840f38a36053c152405f8772146c153834b066208141b740078a360a9c02f8007025a0efc28d82a50036003c1aa807f07b60db408a80d1024e054c07941278836049a08ac00f022a14e4079405f8a360a9416f805f027e2d1c0ae850080bf146c02f82a481c30384028851b054a003c2bf872481c3014428d82a502360384058400188b639bc000405f968e034402f4197801e00e40cb41a582ee327a0d0c27b048a159c5c740e781ce21aa0ccc4151d0504460888877054a1b340c34111873621ac27a82a5033221cc36a827d02220d5c29684b110de2224330419990d613d41cd85b3108a1764435839b0a621f0c7808715055a066432a886e833306ec05882ad0ca60a942588199028e0d940648f1883330a940dd838b0161065e01f811882ff226c42e80ab11050516071814482d3120c058415780b209ca0a6c4af096a03640589007008205340b3816902ae22da0b4c169037e244a0b4c0b1200e01040df86fb1235059e06c8914829b12d425780d9122a12d405886cf08d612d40589007092e3ddc020847301b20534489892f11fa22dc1d88b26829b11cc06c845f02ae053447d891b0382293a0a6c8db0299055e23980d9117e236c459414d8722240a09cc9b10259001e28b84b7093a001a093c00f094e046208ec0490ba6000a088c2250e3d0436151844e82170b9c74c4105820a062c0c18c6c820b32440c08d5481e3003c08c40e5809a068203bc02b00ed023e0de808e819b06ec04740bd98fa05bc636406d887618040ac402d877a17b2008c1c506e5003e00781c5005a252c0dd800f83b6003c25a8010803b2844509894b05de27da008c02d0941003e0ed8f650162003c036801102d202f4086803f018a0074072815b1c8102f60ed80bd02160334072c0b3005a05a405740cd9b36056c07881aa817b076c296802d017a044415f40bd81ae173a057c94b13ee284c4ec8a0f015e2842036c0b1011602c4007835303b600440d5847102ae02f474880cd00da3c62066c1390fe502f61a981db035611c409c815b04f60fbc0668bdb1eba02f411080b48023004405840cf837e26e2012c1bf12ad003e058800f002312d40ed400f8162003c0ed83c7003e00b41c0861d1075003e06780b1002214f401681db011614b400783c7068205a41458561083214341ff8f7d004a132c27d8359017a0acc110861d01ca0f2c22580d1043217841c4811d037e041208ec02d1432252c5098a1b0df6284205ec02d03b607e415f4011805a076c04580bd001f0044007832f034e0c841ac40cf8162022c06741118c3a3c62067c0b103b612d405880cf035611c408f816b00c605a40db8110819f02c4016811d057e076c258850b05d6033c6c9411d83b612c4296861d049d044e08f814c80a7014c3d84105820a275412e89c6820b25441e887610f8a07dc12e89c0811f023c4a185b70225025e04b818102de321204bc0971a8903fe7f0847c81fb06ec0e289a081f3060c0c2816f1b6503d6016857e81db131426380ec81e33fe41968b3081db3f8c24540e1837608a2003c5d7000e04fc6bc40d988c202c427c8e0d0a1a0824141409b89f2045c08c8063094e143420f81af16f5020e058838f0106010431287dc8107049c1c7850d125a1f741c7802d010627f42bf890d041224f445e808d96be33c2041c8bd125a04d4058838f1df61f74104893d117a3c843e686eb09ee0e6c01681b5013e018202ac80d046e23b2020c041110e2472020c04100a901f615886d50491015647c807d091e143446080b107422a7c01689410daa13dc49f80b1091e143477d89310c76018404f80bb00a901862098118808302c4247804103da212202ac7bd11d1012e09f83c480430084191835f01f2041407f8cd7011a03b2010c0dd023a146c0308083009601545d080210a1a19a433381a5013610fc2c685e51fca0d0a010c08301ba012c02a851b023a0a2c01086c91186363c0bf81968097146c14580d90792012a06cc08300c2146c08e828b0cd2036407880e1108503c6044842b0a81038633483fb0a161ff4182803f0fcd020e28d8061023a061c16884851e31018628d811d01ba0a2c03080e104aa059c041816b1c8a3d9405f40e180c2146c08e80dd01ea366c7b28ff9065e3f7408280dd0eea0ae47c240618a36037408e80e100c2) (q (ReplayFast.packedGroup 6 0x2c40c182a68223126c25180b11142044442c413384c206ec4c2863b131904be04d8284824b059c22241058bde2e8207fc2250c5500b6016887681e304dc1034097882601b2042c125000901b60ae813f01e2027c04b819b00da27f44aa8a2905de28c2036c12f001e045c0ae8097008202140cd806d01fe0d84082406d801e057404b8041010a01b4306860908220d3a036c1ff025e003c08b815d012e0104042806d02660564305814082b306046b7413383e6098c1198288825f057404b8041010a0ac4097813302b2085c6384159801e045c3068159051a327409681f28267003c1b08257050a1834648412f826608142eb812f18ed0a360078c6d192632543048132820b18340824285854a327a102c1ff056905060c0800f1aae1044142410b82ea060469f409782ba003c06e85fb012e1014208862d02a604dc08541258056050439180768217175c451836104ae10bc742810b1bf503fe1b0825701362e340ba8db0813706040c58d60812f003c15c815d027e108c04b80070bae0d241ee818318ed025e0ae8360810b057409f8007082603c4159809b056e108c209800b02ba003c08b8085012e024c1ad8b8b00c6008c1938125040a03fc36c81c1118a0a342704205997a06046c1409b856e104c0cd815d001e0abc08b8097040a026c0498165100e031215bc00f056e0ae609b84110c590ade209815d06c20212159c4130336057458a80968563057409f400782ba001a157c1ff0bae057402080f1055e10bc0c081751afe373c01d8e5c855f07fc2eb8cb9025e04b40078117192e32ac3078607196a32dc0f9c0d71739001e00380408013174c058813f0012025c1578d45030a04cc3278dc5082e114c6e481f30c1e003c6d542af816205bc0bb81791aca35dc20b8d7b1b060bc42eb8d5b1afe183c0974009801236fa0d4c15d03510a9e0588177031e062c6a1841318d5052645c8149132d0a960c18c70854706040b78c86852f060c6b641d386d60902077c48301dd0666044803907e206c40e9824b047612340adc15b0327074c08a824b03b6199c245408f811e21ea01cc039032615bc129419383a606c420484150326380c700821b100219ec702419383a606c4204819103263a040cc821b100219ec7424193854e0a9420a81d3036210240c8821b052e20040c9830b1d760a8c6b542a78d020a960e981b10812105475b821b100219f475c42a385c6311a150c3fb0362074c12581270916158420a829f032e00fc2f3862310863e5a14fc56104a50a7630f805e8533010c21a41738d0e024c08b414d82e600940df8394819f033c5594007829a001a14bc4b3000d08861108006852b12e400340f781ee001a149c317000d01f603e800680eb01d4003428f85a2001a140c455000d026e04d800684fb0e9c0034279a0f6001a139c295000d09b6161800684c71894003425f9fe2001a12ec32b000d096613180068147028c00342558882001a129c49f000d007e00f8006849f0f9c003424b9b36001a124c3c7000d08fe2d48006847716ec0034187830e001a11bc24f000d08d644980068413082400342338f82001a115c64d000d01960328006845341dc00342278a52001a111c6e1000d087e2a7800684373bec003421984a6001a106cf77000d02b6056800684172ca40034207989e001a102c4d3000d0806362800683ff0b5c00341fd9ffa001a0fccd81000d07de74f800683db3b9c00341e39e32001a0f0c77f000d076e7f2800683b33df400341d38a16001a0e0c521000d06c62588006833712bc00341678a1a001a0aec4b5000d054e3678006829f1b2400341398a1e001a09bc6d5000d04d63698006825b1b3400341278a5a001a08ec52b000d0456293800681ff148c00340e189f2001a020c041010503560d48191034d015623283188083001c0588295000e036405880ff022a003c08c80bb022e032427c84390866080c2ec844301ae03540b380e100aa129c0d78041047a305c2f884650979010602085050ece210208dcf65000d045620980f281ff001c05884f908223df2079c1fd000d038644288ec80ab17ec05880bb00a9034600380b1056e0a542438282815703fc07740a98076031a03fc37f023901462eb816511120de46da400982de35c2003c22903761184003851b054a003c153812d185208a4096851b054a01441538009003602a4236846f09761a2c1cd83cd076a2c4c16487c3066201fc3aa40a9872604b4004851b054a006c16a8009025a0b741648229000e0e3c3b987c30d160e5c28d82a5076a2c4c3aa824b00ff082c0544009845201fc02883a90a360a9c167820d05aa0e4c004823480ff146c153812d059e0a940288007071e003c1aa831f07520e4c11a807f0c7a16d459a40a9801e035c2fb87a8811b0efc77f893280ff146c152800f07c60a9c11a8007071e01fc36b83a907860f6c1ce8393068a097c16a801b059d01fe003851b054a003c1538c2506d1017e2e68fd4806f0f0c13c40078272001a004c39b0d160762003c00705ba08a402f800909d60dbc75f87d50f8a33c42734009845206ec00382dd00120104272808d0929002603f80090a3600dc152407f800e08a40dd812d00120e7416e851b054a003c1be80d906ae3c9c1ba80a90f8637fc31c8309026e01fa054cf010f0a0ab427484d70cda) (ReplayFast.packedGroup 6 0x11440f680e1003a0d6403f401d82ba003c343808b022e007420c803f02e603147f3827b02fa0c0a00ec15d0116003c0b9811700fe1a1c00580010066035401d801d04b60c8417b80670fe605f4070864903d9007601a80b3001e1a1c04f800b003900d60ae82490496049c00580010ba2088a019c00b054205740938249000200cc7b1908b0b120492019c03302ba01fc01a8353001e1a1c04581170a96002c00081ed01c2017c19781b714d21fcc2b1819e806b003c03f868700160d6429c81f5016602ba019c1eb0455002e0ae80a30002014c0458191006a0124093823b02b20f4c1eb811b03b2132c00580330552174c06184250a82077c33480fb011e023466e8679000500ce02980010236022c00581d909c6028c3cf81590476012401a828b0066227c0de897b13a2274c1dc82128067114c0de89b5136e26b4065897280170764266811b006a049c1eb83d302b208ec051805301160644005803305c22d3c03a809503c6103c2c7805c8017046c01a812707ae056411d8053032200e40f181e1081e002c7ac403983b213342658035024e0f5c1e98053032200e4212826900a20e1a01cc1d90476014c0458001174200e412f8d2703b500e601a805300b60764051808b03220564000823b0072049c1e983d7099a036c04c83fd00bb3d642d2808880a3150409081230351002e000803500a2174c2c680530146022c02e83c104d619a433282d3011e002a02ec0a3000208ba028c0a300020aa411740498476059c11380a300a6022c5f4886e8073103c5ce825e806b028c029808b032200041f181350f3e00d401c805112660e7c4308873023621ac2e980c3009202940468e65052205c2028c0390002014c045803510e6028c0c883e30f3e04b409a866906fe046c4358051014a39a40538ee902121da400180bf0b660174180888a814f18143008ee3053a000a052c11b022100e6029808b006a064417980a307c61e7c096813500710146096866900a100e643a884b10ee171c4324035823600d401c40899eb209dc74440358146014c045819107c61e7c09680bf01860e7c4998669006a0174086840f1c8500e60298089007102360478cee80d70e7c0e983da8073014c051819107c604b40358039011a19a401a80a4811b014c0c883e3026a00042bf85d719b2179c1f6808c8073028c029808b03220f8c3cf812d026a000401c839f0ed224cc14e80a10cd20c6a01cc03903a20e0c09581cf03ae04a40a381a880d7014c051808b03220f8c09680b500d600d4052815b073e11ec2b440a599aa334c33c8cce80d7028c029819107c604b405a853b077e0b6c04682c5084a30da029c0b900a60d542bf81ad022606aa029c053014619a4096818680a702dc20c806b034e1fdc05b80b901820d5c1058167044e028c00081d90532014c0a1406b818201ac05b80b906ae082c0b38227014600040b5832f03b210d4029c0a50886080c02980a6814b059c0c38227023602e405180010f36078c05f81a10149030605181ad0356047c035816a8173028c05b811b03b2061c26584cd08320f641ff81ad0356047c021814302d61bfc2ba40b7880e000411681d8814f0a1c0a840a580a2030c42140a38002028c4018236814706c40cc8b5680ff003c0514051826a04dc105807e807305fc01c80a7014a26d201cc17f014e298201bc0c5002e3d5a017c16d02ca03d42d140258002168a011c00101dd008600080231362008411f835a804317ac00080231362095c01b814f027202b45828021057a07e401780248043053c09c86bf06d62c141368001004626c412b80370c56167c01780390f3e01440108e4e8073053c0f58144804b05942eb804b085e00946da4023806e07dc0cd818303e6053c396836b06ea08fc2f589b1004604e4056800106be093c100825508963cfc2058ba1060e03043154037829e07dc00788a703f9009612388cc8047053c011800f1e09008e00080ef029e04e401185a101ee0004012402f829e007a012c225006d008e0a7857a80030a4c01180eb0001008e01c82930eea003c051802306a607fa011c03905261dd40ae81f7090e033c01189c9138e265c26c89a2804706fc50c81c715762924678400182ba07640ae81530116003c3cd80a303fe0324125868702e607dc14980e101d200bc05b87f300ce008c1908403028e00040da87c2800300040a981ff02ba038400780a301d200bc1d18687016e0a4c0fb808b02e60814271879b090e065405c82f50c721f94012400182a6003c34380e1005e02dc7f38000836b1c5428381b880030a4c0a9800f014607fc1a9803902ba07dc0e384871432022c0b9868701c203a410284e30f3619a404f80c902da17ec0178001101e06d43ea8717055a0b9455241b587361c343e281b503ce04a419c4001997e000476e420581c213341a9803d018a0f2c03941ff801e1a1c04f8293007207a6059801c82a70a4c0a981e906e228620f4c1e903fe06fc46d885883ff0a4c110849083d30a4c0f48221112907a614984c310a9054e0a9818681ff04dc07f415b84de08e201cc15d03d200e40d683fb0832010c14f403982ba092c110808900720fc40ad8bf683d306440ae8b5705260a820d9cd0f03d1038e2b587fd036618bc79f80e304ba19920f9c0b5047e15f20c1c14f1c2d056609a81268283))) (q (q (ReplayFast.packedGroup 6 0x20840b181af077e0c440918b15000e02c404b81150996001408c8027013a00dc81d83d5070e08c40154005803a059407a80970492175c00d800f1042336c00380b1000a04cc01882171afe35d43048d7c800b103c5ce8124800704d400e8007016200140068003027e025c125801706ba3eec18a8211019a002200bc5d7027e02c407c81330282359a001c01d000e02c407a80310cd2007400380170052000a00bc01d000e005c0584003801e000c6d7860d1b8100360028135000e174c2e685ad00be083c61b866502120134083800d01ea007400380b10062007400380b1001e0c341bd80351b8100361cf801d001e090403581f106ba14d419f4005801e0464006817d003a001c058802f01ea19a40148004805f001c00e813f012e04ea014c0b103760732002c00f022e0a1c001815508861834002400d803a001c1c280b0800f059c10d8405001e059c10d882101c20184253841f001a04941f480070bd2179413283430395001e0078821001a059c10d8061094e107c09280bb0826045c06b83e9005205f404b8007082200bc21380dd000a115c3bd86f904e6007411789170a6e1464018803b02aa00e418680690b4500ee06e860f0c1a388c03b8cb4806328f451482ab146100a607080550479009e00e80270023011420c85610022065c0ed40118022086400e8027962a1fca008c00f022e10642b087fd04ea119c0078063001a0962002c029007605e40088027006200ec02b8029001e395c760817702de15dc7438d6d1d4e09443b780050f42155c2ce807b0c0a3b12013c011004e010c20a8ca8808700ec0bc80288077009c027803b19021054027803b005200446dd81851a82009c640800f1b4a00c46de8251000a155c0218df7198e041c0f040438aee1c847c584a307e500ee008802700620cdc0218ca91c72021c028803a808700a40c280428077160c0ab831100750146093801d043203b41af812d0325010e013800f0086045c08c854b18e1010e00e800f0086047c054900f0629010e0188011066e354402c85831d4e1dc42ef800f1aae010c125812702ae09fc3818311049a35cc8118d170075013e0088029004e01440298c9f1d0e013c67a4053802200a401380531952013c14b4053831e00a2028cdb1031e36ea027c087003a031a022c24b1a2d010e008804184520092014c011003a03ca008c007004e00a40208c81008a010c0cd801d02de31c409f80f502960042022c341034a001a021c007193e066c0218669061a32c2021cc8102de31c41008d19195e08040078119022e010c096826300250106014804700820114025c12d00910116003819b0cd20c341bd8dc08083011c0e08029001e01041a08049041215fc1df8137003640f41b48097042a30da020c049003a003c2bf813f001e011c2bf81c10412001c00e8041009500ee00e8164805300740148045033610040038165001e0124223857f007501160078007043a04ba014c0070336007401480471ede070408f81650092010610483510077085c21785d71ae900a6003800f005e0462013c00f00e2016c0138119005e017402d8027030235040078da500e204640208031009e03740be806d1b7e0bec042402780b60174013818d1b75009e0078041066e01c420c803b0062016c013802917f6158400e80dd06be04dc0968117100a179c08c819704a60c342a5843b1cbe039471d40298ac2007402281db04320592013c33700e20c44193832d00a22fec013802902f606245b28053114500ee01d812680a303740288e3903ca38ea028c04f01ba0142029c073079d00ee0cd805b00820174018804f00e2007406e803b02ca00bc188832919d638f40138050805f05f4036819b005d010600e8067008202c403f808100a63a3a040c06700e2020203fc06700e201fc040c007083101fe0338007003a019c058804104f2095c1d283230596168403f807100420fac17c81ef01c61d8c3188d17050501fe00e8067008209e402e800f1b4a07546d84067831601746d88071001e045c08c854b013501760ba805b800e049c00e8041016201c420c80538c32087a028c76d211900c60188ca7001e007408b811900a2001c068804080a305d40c08db70a9635a2024c01d0b4500c620984151d5a3aac01886751d6900c620a8ead1d5602040078e5100a23acc02982d900b610c481883e51c6e35a40028031009218143058eb103463aba02dc6811cfd014e0288eb30c5e2de2028c4151d5a19ec755404d801e340c08b40498aae06ca023c413024d010e07e863b053500fe00580d88077049c0ae841304fa10446e684051b72370c64481010756010c103827b07de36742b382e70c12374a01cc10b017900d601a8da90c0636b201ac6070c1e372a006c1af001a129c023402b827e10bc10b8c771abe35d46a78d53009a06340c58175020600ac6bc804b1a8e06746c385810eda07ea00bc14b03760522009c2e10016024c01a839d073e034c00b80c5002600e400f81628073059c10485d7001600ec058403585c2002c0498035018603141d6800f00720f8201dc1330546043a01cc00b077e40041d580b0806b1efc461800f07c20ddc0be827b048500ce0618065118500760ae808b001e1a1c01f809f02e6092c093800b000211440f686d901c2007401981dd03d100ce0ae80010016) (ReplayFast.packedGroup 4 0x402080070b360014056819b005a1dd2004c005160604dc00285ef044a18a402080110011001e0018be0800b00140008207026e168a002c00f000a17ac0128225026e0e7c02080130b0a102c003872f000600cc01e8074800f000c0098041000e08340078025044a04dc00285eb0b0a066c3cf824500661fe45f440138006003c0128137044a18b42e08041000a17ac106800703361e7c0be83ef020a037c0018be8800b000c0008007002608dc12f81e31742006409e80048027000c0098021000208340cd879f1fc20d1a009c13701fe08a42058254802317a42cf80fe801f00940788007041a009400182290186000405882251362066c3cf884304cd003600181c5039220e2004c167012215740b0840b1e95001e0018001106a0024003840d02ce192c001800102d100260018001106a001c20681670f5604dc08e40078812000c000883503c1001618e813a8007000c0cb800707de003c03781370091000e0038003008e003c08c8005022d000e004804b000500260cd801f07f608dc14a828f049609240088d170502035c043815f2045000e0078003008e045c0038119000b004c024400380920074003800f104204d4001816502c6048c1df81af000a174c2e685ad073e1cfc2b38160800b04d40b3801d0006059407a85d7001e)) (q (ReplayFast.packedGroup 3 0x40078005007e005c006801902ba046c0018011045607ac4d485b3000d00160028273001602c2003c00d0032057408d8187000e053424d8ec700263b0a000c0090002002c00a4005846a0012001c00301cd006600180aa800f01e400340018002020a00ac0070002005200bc0030ee9004e00080a08023114c003400f837a001a006c1c9000d00260e180078006001c004800b04e100260018f96800f046c0ae800d000621a40b38003041209cc01f886f109621d4436839b026100161118001800a000403e80248003000c002800100ca008a000c003000200142f7800701fe03ba003c00901d6000400480b10006) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25737 : (runProg 6 (evenMask 217) (s25737,get4 s25737 0) p25737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h78 h79 h80 h84 h98 h100 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s25737 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4170 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z983 u84 84),(R (R Z5351 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1800 100),Z6580,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2844,Z7532,Z2844,Z2844⟩⟩,⟨⟨(R u100 Z174 100),Z4809,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1195,(R Z5567 u106 106),Z1195,Z1195⟩,⟨Z2223,(R Z6771 u104 104),Z2223,Z2223⟩,⟨(R u60 Z3072 60),Z7698,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4986,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1350,Z6010,Z1350,Z1350⟩,⟨(R u45 Z2385 45),(R Z7060 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3376⟩,⟨⟨(R u16 Z576 16),(R Z5116 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1496 93),Z6274,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2590 49),Z7285,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z5388 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u109 Z1906 109),(R Z6620 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2881,(R Z7551 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z255,(R Z4887 u106 106),Z255,Z255⟩,⟨(R Z1222 u20 20),Z5652,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2249,Z6832,Z2249,Z2249⟩,⟨Z3183,(R Z7726 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z440 65),Z5023,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z6056,Z1388,Z1388⟩,⟨Z2467,(R Z7120 u104 104),Z2467,Z2467⟩,Z3488⟩,⟨⟨Z607,(R (R Z5141 u78 78) u106 106),Z607,Z607⟩,⟨(R u93 Z1530 93),Z6394,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u100 Z2666 100),Z7330,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4744 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z5422,Z1142,Z1142⟩,⟨(R u103 Z2021 103),(R Z6670 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2965,Z7625,Z2965,Z2965⟩⟩,⟨⟨Z296,(R Z4920 u78 78),Z296,Z296⟩,⟨(R Z1250 u84 84),Z5802,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2307 45),Z6889,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3263,(R Z7797 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z509 u106 106),Z5056,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1413,(R Z6098 u64 64),Z1413,Z1413⟩,⟨(R u113 Z2510 113),(R Z7180 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R Z5177 u78 78) u106 106),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1581 93),Z6440,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2773,(R Z7375 u104 104),Z2773,Z2773⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4784 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1169,Z5479,Z1169,Z1169⟩,⟨(R u109 Z2121 109),Z6719,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3043,(R (R Z7666 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z355 16),Z4960,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,Z5935,Z1316,Z1316⟩,⟨(R u109 Z2328 109),Z6990,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,Z7820,Z3318,Z3318⟩⟩,⟨⟨(R Z559 u79 79),(R Z5093 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6188,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7240 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5323 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1656 u80 80),Z6482,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2810 u39 39),Z7503,(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4262 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z988,(R (R Z5359 u20 20) u84 84),Z988,Z988⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6588,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨Z2852,(R Z7538 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u100 Z182 100),Z4836,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1199,(R Z5601 u106 106),Z1199,Z1199⟩,⟨Z2235,(R Z6778 u64 64),Z2235,Z2235⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7706 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z382,Z4996,Z382,Z382⟩,⟨Z1356,Z6020,Z1356,Z1356⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7086,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3422⟩,⟨⟨Z580,(R Z5122 u78 78),Z580,Z580⟩,⟨Z1500,Z6358,Z1500,Z1500⟩,⟨(R u113 Z2604 113),(R Z7291 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4450,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,(R (R (R Z5399 u20 20) u84 84) u106 106),Z1117,Z1117⟩,⟨Z1928,Z6634,Z1928,Z1928⟩,⟨(R Z2890 u104 104),Z7555,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z263,(R (R (R Z4905 u20 20) u78 78) u84 84),Z263,Z263⟩,⟨Z1229,(R Z5688 u106 106),Z1229,Z1229⟩,⟨(R u60 Z2258 60),(R Z6856 u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3208,(R Z7731 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z459,(R Z5036 u106 106),Z459,Z459⟩,⟨Z1394,Z6068,Z1394,Z1394⟩,⟨(R Z2484 u80 80),Z7126,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3498⟩,⟨⟨(R Z614 u80 80),(R Z5146 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z6408,Z1553,Z1553⟩,⟨(R u113 Z2714 113),Z7337,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4750,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5434,Z1146,Z1146⟩,⟨(R (R u103 Z2026 103) u104 104),Z6680,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2994 u124 124),Z7639,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4941 u20 20) u84 84),Z300,Z300⟩,⟨(R u29 Z1255 29),Z5813,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),Z6930,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3298,(R Z7801 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5076 u20 20) u78 78) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u60 Z1423 60),Z6122,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2515 113),(R Z7187 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R Z5182 u78 78),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u93 Z1594 93),Z6452,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2778,Z7383,Z2778,Z2778⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4788 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,Z5499,Z1177,Z1177⟩,⟨Z2152,(R Z6747 u64 64),Z2152,Z2152⟩,⟨(R Z3048 u124 124),Z7671,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z359,Z4965,Z359,Z359⟩,⟨Z1329,Z5974,Z1329,Z1329⟩,⟨(R u45 Z2332 45),(R Z7014 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3333,Z7828,Z3333,Z3333⟩⟩,⟨⟨(R Z563 u79 79),(R Z5098 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6212,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2555 113),(R Z7257 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨(R Z907 u20 20),(R (R Z5329 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R Z6490 u64 64),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,⟨(R u103 Z2819 103),Z7507,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4286 u20 20) u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 (R u98 Z1858 98) 100),(R Z6598 u64 64),(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨(R Z2864 u64 64),(R Z7542 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z218 u13 13),(R Z4852 u106 106),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1205,Z5621,Z1205,Z1205⟩,⟨Z2239,Z6818,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7712,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5001,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1360,Z6030,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7090,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3456⟩,⟨⟨Z585,(R Z5127 u78 78),Z585,Z585⟩,⟨(R u29 Z1505 29),(R Z6372 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2614 113),(R Z7312 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5404 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u98 Z1956 98),Z6648,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2927 113),(R Z7565 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z270,(R Z4909 u78 78),Z270,Z270⟩,⟨Z1236,Z5704,Z1236,Z1236⟩,⟨Z2275,(R Z6861 u104 104),Z2275,Z2275⟩,⟨(R Z3234 u64 64),(R Z7772 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z472,(R Z5041 u106 106),Z472,Z472⟩,⟨Z1404,Z6080,Z1404,Z1404⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5160 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R Z6420 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2734,(R Z7345 u104 104),Z2734,Z2734⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4755 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,Z5441,Z1152,Z1152⟩,⟨Z2044,(R Z6686 u64 64),Z2044,Z2044⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7652 u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4948 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),(R Z5848 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2319 109),(R Z6974 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3305,(R Z7805 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z536,(R (R (R Z5082 u20 20) u78 78) u84 84),Z536,Z536⟩,⟨Z1440,Z6142,Z1440,Z1440⟩,⟨Z2522,(R Z7219 u104 104),Z2522,Z2522⟩,Z3578⟩,⟨⟨(R u16 Z789 16),(R Z5188 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1628 u64 64),(R Z6464 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2783,Z7390,Z2783,Z2783⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z4794 u20 20) u84 84),Z141,Z141⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨(R Z2161 u34 34),(R Z6756 u104 104),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u60 Z3055 60),Z7678,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z363,(R Z4972 u106 106),Z363,Z363⟩,⟨Z1337,Z5984,Z1337,Z1337⟩,⟨(R u45 Z2336 45),Z7019,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,Z7840,Z3352,Z3352⟩⟩,⟨⟨Z567,(R Z5103 u78 78),Z567,Z567⟩,⟨(R u93 Z1487 93),Z6228,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2575,(R Z7267 u104 104),Z2575,Z2575⟩,Z3651⟩,⟨⟨(R Z933 u84 84),(R (R Z5336 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u103 Z2827 103),(R Z7511 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4306 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R (R Z5371 u20 20) u84 84),Z1091,Z1091⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6608 u104 104),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2871,Z7546,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z4872,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1215,Z5638,Z1215,Z1215⟩,⟨Z2243,Z6825,Z2243,Z2243⟩,⟨(R Z3179 u64 64),Z7720,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5008,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨(R u16 Z2444 16),(R Z7094 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3463⟩,⟨⟨Z599,(R Z5133 u78 78),Z599,Z599⟩,⟨(R u29 Z1509 29),Z6382,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2626,Z7316,Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4735 u20 20) u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1135,(R (R Z5411 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u98 Z1969 98),Z6660,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2946,(R Z7605 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z286,(R Z4915 u78 78),Z286,Z286⟩,⟨Z1243,Z5738,Z1243,Z1243⟩,⟨(R u45 Z2297 45),Z6875,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3245,Z7779,Z3245,Z3245⟩⟩,⟨⟨Z499,Z5046,Z499,Z499⟩,⟨Z1409,Z6090,Z1409,Z1409⟩,⟨(R u49 Z2497 49),Z7161,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3536⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z5172 u78 78) u106 106),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6432,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2754,(R Z7369 u64 64),Z2754,Z2754⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4761 u78 78) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,(R Z5474 u106 106),Z1158,Z1158⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6698 u64 64),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u60 Z3007 60),(R Z7661 u104 104),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4953,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,Z5864,Z1307,Z1307⟩,⟨(R u109 Z2323 109),Z6985,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3312 u124 124),(R Z7810 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z547,(R (R (R Z5087 u20 20) u78 78) u84 84),Z547,Z547⟩,⟨(R (R Z1461 u84 84) u124 124),Z6162,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u49 Z2529 49),Z7232,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5316 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1650,Z6472,Z1650,Z1650⟩,⟨Z2787,Z7489,Z2787,Z2787⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4799,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1190,Z5531,Z1190,Z1190⟩,⟨Z2199,(R Z6763 u64 64),Z2199,Z2199⟩,⟨(R u60 Z3062 60),(R Z7684 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 Z367 16),Z4978,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1346,(R Z5998 u104 104),Z1346,Z1346⟩,⟨(R u109 Z2357 109),Z7029,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R Z7848 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u16 Z572 16),(R Z5110 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1491 93),Z6246,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2579 49),Z7275,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3694⟩,⟨⟨(R Z959 u20 20),(R (R (R Z5345 u20 20) u84 84) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1789 u36 36),Z6524,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2835,Z7516,Z2835,Z2835⟩,(R Z4134 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4174 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R (R Z5352 u20 20) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1809 103),Z6582,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨(R u100 Z176 100),Z4811,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1196,(R Z5568 u106 106),Z1196,Z1196⟩,⟨Z2224,Z6772,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),Z7699,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z372,Z4989,Z372,Z372⟩,⟨Z1353,Z6014,Z1353,Z1353⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7082,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3382⟩,⟨⟨(R u16 Z577 16),(R Z5118 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),Z6278,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2591 49),(R Z7286 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3715⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4354,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1111,(R (R Z5389 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2884,Z7552,Z2884,Z2884⟩⟩,⟨⟨Z256,Z4889,Z256,Z256⟩,⟨(R Z1224 u20 20),Z5657,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u60 Z2252 60),Z6834,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3195,Z7727,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),Z5025,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z6058,Z1389,Z1389⟩,⟨Z2473,Z7121,Z2473,Z2473⟩,Z3489⟩,⟨⟨Z611,(R Z5142 u78 78),Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z6398 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7334,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4745,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1143,(R Z5424 u106 106),Z1143,Z1143⟩,⟨(R u103 Z2022 103),Z6674,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2979,Z7636,Z2979,Z2979⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4938 u20 20) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1252 u84 84),Z5807,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6893 u104 104),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3292,(R Z7798 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R (R Z5073 u20 20) u78 78) u84 84),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1416,Z6106,Z1416,Z1416⟩,⟨(R u113 Z2511 113),Z7181,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R Z5178 u78 78),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1583 93),Z6444,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2774,(R (R Z7376 u64 64) u104 104),Z2774,Z2774⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4785 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,Z5480,Z1170,Z1170⟩,⟨(R u109 Z2122 109),(R Z6723 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3044,Z7667,Z3044,Z3044⟩⟩,⟨⟨Z356,Z4961,Z356,Z356⟩,⟨Z1321,Z5954,Z1321,Z1321⟩,⟨Z2329,Z7007,Z2329,Z2329⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z5095 u78 78) u106 106),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1470 29),Z6200,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2552 113),Z7241,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩,⟨⟨Z883,(R (R Z5325 u20 20) u84 84),Z883,Z883⟩,⟨(R Z1657 u80 80),Z6484,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2815,(R Z7504 u104 104),Z2815,Z2815⟩,(R (R Z3986 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4266 u20 20) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R (R Z5361 u20 20) u84 84),Z1042,Z1042⟩,⟨(R u100 Z1852 100),Z6592,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2853,(R Z7539 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u100 Z185 100),Z4847,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1201,Z5603,Z1201,Z1201⟩,⟨Z2236,Z6794,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7709 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z385,Z4997,Z385,Z385⟩,⟨Z1357,Z6022,Z1357,Z1357⟩,⟨(R u109 Z2409 109),(R Z7087 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩,⟨⟨(R u16 Z582 16),(R Z5123 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),Z6366,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2605 113),Z7308,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R (R (R Z5401 u20 20) u84 84) u106 106),Z1119,Z1119⟩,⟨Z1934,Z6636,Z1934,Z1934⟩,⟨(R Z2891 u104 104),(R Z7556 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z267,(R Z4906 u78 78),Z267,Z267⟩,⟨Z1230,Z5693,Z1230,Z1230⟩,⟨(R u60 Z2261 60),(R Z6858 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,(R Z7769 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z460,(R Z5037 u106 106),Z460,Z460⟩,⟨Z1395,(R Z6070 u104 104),Z1395,Z1395⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7137 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3501⟩,⟨⟨(R Z616 u80 80),(R Z5147 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1554 29),Z6414,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2719 113),Z7338,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4752 u20 20) u78 78) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R Z5436 u106 106),Z1147,Z1147⟩,⟨(R (R u103 Z2027 103) u104 104),Z6682,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7640,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4945 u20 20) u84 84) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 Z1281 93),Z5816,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2316 109),Z6947,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3299,(R (R Z7802 u64 64) u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5077 u20 20) u78 78) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u60 Z1426 60),Z6134,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2517 113),Z7203,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z5183 u78 78),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R Z1604 u79 79),Z6458,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2780,Z7384,Z2780,Z2780⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4790 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1178,Z5501,Z1178,Z1178⟩,⟨(R Z2157 u34 34),Z6748,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R Z3049 u124 124),Z7673,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z360,Z4966,Z360,Z360⟩,⟨Z1330,Z5978,Z1330,Z1330⟩,⟨(R u45 Z2333 45),(R (R Z7015 u64 64) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7830,Z3337,Z3337⟩⟩,⟨⟨(R Z564 u79 79),(R Z5100 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z6214,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7259,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3645⟩,⟨⟨Z926,(R (R Z5331 u20 20) u84 84),Z926,Z926⟩,⟨(R u100 (R u98 Z1751 98) 100),Z6500,(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,⟨(R u103 Z2821 103),Z7508,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4290 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 (R u98 Z1859 98) 100),(R Z6602 u104 104),(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2867,(R Z7543 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z221 65),Z4854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1209,Z5623,Z1209,Z1209⟩,⟨Z2240,(R Z6821 u104 104),Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7713,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z402 u104 104),(R Z5005 u106 106),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1362,Z6034,Z1362,Z1362⟩,⟨(R u109 Z2420 109),Z7091,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3458⟩,⟨⟨Z593,(R Z5129 u78 78),Z593,Z593⟩,⟨(R u29 Z1506 29),Z6374,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2615 113),Z7313,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1132,(R (R Z5407 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u98 Z1957 98),Z6654,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2933 113),Z7576,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z276,(R Z4910 u78 78),Z276,Z276⟩,⟨Z1237,(R Z5732 u106 106),Z1237,Z1237⟩,⟨(R u100 Z2277 100),(R (R Z6862 u64 64) u104 104),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3235 u64 64),(R Z7773 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z475,Z5042,Z475,Z475⟩,⟨Z1406,Z6082,Z1406,Z1406⟩,⟨(R u49 Z2491 49),Z7155,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3528⟩,⟨⟨(R u16 Z682 16),(R Z5161 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1564 29),Z6426,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2748,Z7346,Z2748,Z2748⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4756 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,Z5442,Z1154,Z1154⟩,⟨Z2046,Z6690,Z2046,Z2046⟩,⟨Z2999,Z7653,Z2999,Z2999⟩⟩,⟨⟨Z332,(R (R Z4950 u20 20) u84 84),Z332,Z332⟩,⟨(R u93 Z1293 93),Z5855,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2320 109),Z6975,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3306,(R Z7806 u104 104),Z3306,Z3306⟩⟩,⟨⟨Z541,(R (R (R Z5083 u20 20) u78 78) u84 84),Z541,Z541⟩,⟨Z1442,Z6146,Z1442,Z1442⟩,⟨(R u49 Z2523 49),Z7224,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3579⟩,⟨⟨(R u16 Z791 16),(R Z5189 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1641,Z6466,Z1641,Z1641⟩,⟨Z2784,(R Z7391 u64 64),Z2784,Z2784⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4795 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,Z5516,Z1182,Z1182⟩,⟨Z2189,Z6757,Z2189,Z2189⟩,⟨(R u60 Z3056 60),Z7679,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z364 16),Z4973,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1342,Z5988,Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z7020,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨Z569,(R Z5106 u78 78),Z569,Z569⟩,⟨(R u93 Z1488 93),Z6238,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2576 49),(R Z7268 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3675⟩,⟨⟨Z934,(R (R Z5338 u20 20) u84 84),Z934,Z934⟩,⟨(R (R Z1786 u36 36) u39 39),Z6516,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u103 Z2830 103),Z7513,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z4058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4310 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R Z5372 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1871,(R Z6610 u104 104),Z1871,Z1871⟩,⟨Z2873,Z7548,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z233 65),Z4874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1216,Z5645,Z1216,Z1216⟩,⟨(R u60 Z2245 60),Z6827,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3180 u64 64),Z7721,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z406,Z5010,Z406,Z406⟩,⟨Z1380,Z6050,Z1380,Z1380⟩,⟨(R u16 Z2448 16),(R Z7099 u104 104),(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3465⟩,⟨⟨Z600,(R Z5136 u78 78),Z600,Z600⟩,⟨(R u29 Z1510 29),Z6386,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2628,Z7318,Z2628,Z2628⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,(R (R Z5413 u20 20) u84 84),Z1137,Z1137⟩,⟨(R Z1974 u104 104),Z6664,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2958 60),(R Z7610 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z289,(R Z4916 u78 78),Z289,Z289⟩,⟨Z1247,Z5742,Z1247,Z1247⟩,⟨(R u45 Z2298 45),Z6876,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3258,Z7784,Z3258,Z3258⟩⟩,⟨⟨(R Z506 u78 78),Z5050,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1410,Z6092,Z1410,Z1410⟩,⟨(R u113 Z2506 113),Z7165,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z5173 u78 78) u106 106),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1568 29),Z6434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2757,(R Z7370 u104 104),Z2757,Z2757⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4763 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z5475,Z1160,Z1160⟩,⟨(R (R Z2055 u36 36) u39 39),Z6704,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u60 Z3009 60),(R Z7662 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z347 u79 79),Z4955,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1309,Z5868,Z1309,Z1309⟩,⟨(R u109 Z2324 109),Z6986,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3313 u124 124),(R Z7813 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z548,(R Z5088 u78 78),Z548,Z548⟩,⟨(R Z1462 u124 124),Z6178,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2531 49),Z7233,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3594⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5318 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1653 u80 80),Z6474,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2796,(R Z7493 u104 104),Z2796,Z2796⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4804,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1192,Z5541,Z1192,Z1192⟩,⟨Z2209,Z6766,Z2209,Z2209⟩,⟨(R u60 Z3066 60),(R Z7686 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 Z368 16),Z4980,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1347,Z6004,Z1347,Z1347⟩,⟨(R u109 Z2358 109),(R Z7033 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3370,(R Z7851 u64 64),Z3370,Z3370⟩⟩,⟨⟨Z573,(R Z5111 u78 78),Z573,Z573⟩,⟨(R u93 Z1492 93),Z6258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2587 49),Z7278,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3696⟩,⟨⟨(R Z960 u20 20),(R (R Z5347 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z6570 u104 104),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2840,Z7519,Z2840,Z2840⟩,(R Z4138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4254 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),(R (R Z5357 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 (R u98 Z1846 98) 100),Z6584,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨Z2847,Z7536,Z2847,Z2847⟩⟩,⟨⟨Z178,Z4812,Z178,Z178⟩,⟨Z1197,Z5580,Z1197,Z1197⟩,⟨Z2225,Z6774,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z7702,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z373 16),Z4990,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨(R u45 Z2394 45),Z7083,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3385⟩,⟨⟨(R u16 Z578 16),(R (R Z5120 u78 78) u106 106),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1498 93),Z6350,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2602 113),(R Z7289 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨Z1112,(R (R (R Z5397 u20 20) u84 84) u106 106),Z1112,Z1112⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6630,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2887 u104 104),Z7553,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z261,Z4894,Z261,Z261⟩,⟨(R Z1226 u20 20),Z5662,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u60 Z2254 60),Z6836,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3206,(R Z7729 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z447 65),Z5027,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,Z6060,Z1391,Z1391⟩,⟨(R Z2482 u104 104),Z7122,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3491⟩,⟨⟨(R Z612 u80 80),(R Z5143 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1533 93),Z6402,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2682 49),(R Z7335 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4746,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1144,Z5425,Z1144,Z1144⟩,⟨(R (R u103 Z2024 103) u104 104),Z6676,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2990,Z7637,Z2990,Z2990⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4939 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1253 u84 84),Z5809,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2313 109),(R Z6909 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3293,(R Z7799 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R (R Z5074 u20 20) u78 78) u84 84),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u60 Z1417 60),Z6114,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2512 113),Z7183,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5179 u78 78),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1590 93),(R Z6446 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2775,Z7378,Z2775,Z2775⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4786 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R Z5489 u106 106),Z1172,Z1172⟩,⟨(R u109 Z2128 109),Z6736,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3046 u124 124),Z7668,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z357,Z4962,Z357,Z357⟩,⟨Z1322,Z5958,Z1322,Z1322⟩,⟨(R u45 Z2330 45),(R Z7009 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,Z7824,Z3320,Z3320⟩⟩,⟨⟨(R Z561 u79 79),(R Z5096 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1473 29),(R Z6202 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2553 113),Z7243,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R Z904 u20 20),(R (R Z5326 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1658 u80 80),Z6486,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u103 Z2816 103),Z7505,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4270 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1853 100),Z6594,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2856,(R Z7540 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z188 u84 84),Z4848,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1203,Z5606,Z1203,Z1203⟩,⟨Z2237,(R Z6798 u104 104),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7710 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z391,Z4998,Z391,Z391⟩,⟨Z1358,Z6024,Z1358,Z1358⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7088,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3452⟩,⟨⟨(R u16 Z583 16),(R Z5125 u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),Z6368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2612 113),Z7309,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,(R (R (R Z5402 u20 20) u84 84) u106 106),Z1120,Z1120⟩,⟨Z1940,Z6638,Z1940,Z1940⟩,⟨(R Z2892 u104 104),Z7558,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z268,(R Z4907 u78 78),Z268,Z268⟩,⟨Z1231,Z5694,Z1231,Z1231⟩,⟨(R Z2264 u36 36),(R Z6859 u104 104),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3211,(R Z7770 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z466,(R Z5038 u106 106),Z466,Z466⟩,⟨Z1396,Z6074,Z1396,Z1396⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7145 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3505⟩,⟨⟨(R Z617 u80 80),(R (R Z5158 u78 78) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1555 29),Z6416,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2720 113),Z7339,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4753 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5438,Z1148,Z1148⟩,⟨(R (R u103 Z2028 103) u104 104),Z6683,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7641,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4946 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),(R Z5845 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2317 109),(R Z6951 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,(R Z7803 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5079 u20 20) u78 78) u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u60 Z1429 60),Z6136,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2519 113),(R Z7207 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3574⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5185 u78 78),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨Z2781,(R Z7387 u64 64),Z2781,Z2781⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4792 u20 20) u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1179,Z5502,Z1179,Z1179⟩,⟨(R Z2158 u34 34),Z6752,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z3050 u124 124),Z7674,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4968,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1332,Z5980,Z1332,Z1332⟩,⟨(R u45 Z2334 45),Z7016,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7833,Z3339,Z3339⟩⟩,⟨⟨Z565,(R Z5101 u78 78),Z565,Z565⟩,⟨(R u93 Z1485 93),Z6216,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2557 113),(R Z7265 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨(R Z930 u84 84),(R (R Z5334 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R Z6504 u104 104),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,⟨Z2822,Z7509,Z2822,Z2822⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4294 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 (R u98 Z1860 98) 100),(R Z6604 u104 104),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2868,(R Z7544 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z226 65),Z4858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1210,(R Z5633 u106 106),Z1210,Z1210⟩,⟨Z2241,Z6823,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7715,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5006,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1368,Z6036,Z1368,Z1368⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7092,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3460⟩,⟨⟨Z594,(R (R Z5131 u78 78) u106 106),Z594,Z594⟩,⟨(R u29 Z1507 29),Z6378,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2616 113),Z7314,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1133,(R (R Z5408 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u98 Z1967 98),Z6656,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2934 113),Z7585,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z277,(R Z4912 u78 78),Z277,Z277⟩,⟨Z1241,(R Z5733 u106 106),Z1241,Z1241⟩,⟨(R u100 Z2286 100),Z6869,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3237,(R Z7774 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z478,Z5043,Z478,Z478⟩,⟨Z1407,Z6086,Z1407,Z1407⟩,⟨(R u49 Z2493 49),Z7156,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3531⟩,⟨⟨(R Z696 u13 13),(R Z5163 u78 78),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6428,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2749,Z7350,Z2749,Z2749⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4757 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1155,Z5449,Z1155,Z1155⟩,⟨(R (R Z2051 u36 36) u39 39),Z6694,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R u60 Z3005 60),Z7658,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4951 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),Z5856,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),Z6980,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3310,(R Z7808 u104 104),Z3310,Z3310⟩⟩,⟨⟨Z542,(R (R (R Z5084 u20 20) u78 78) u84 84),Z542,Z542⟩,⟨Z1445,Z6150,Z1445,Z1445⟩,⟨(R u49 Z2524 49),Z7227,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u16 Z803 16),(R Z5192 u78 78),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1645,Z6468,Z1645,Z1645⟩,⟨Z2785,Z7393,Z2785,Z2785⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4797 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1184,Z5521,Z1184,Z1184⟩,⟨Z2197,Z6759,Z2197,Z2197⟩,⟨(R u60 Z3060 60),Z7680,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z365,Z4975,Z365,Z365⟩,⟨Z1344,Z5994,Z1344,Z1344⟩,⟨(R u45 Z2338 45),Z7024,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,Z7846,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z5108 u78 78) u106 106),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1489 93),Z6242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2577 49),(R Z7269 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3689⟩,⟨⟨Z936,(R (R Z5339 u20 20) u84 84),Z936,Z936⟩,⟨(R (R Z1787 u36 36) u39 39),Z6520,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u103 Z2832 103),(R Z7514 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4314,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z5385 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u45 Z1880 45),(R Z6614 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2875,Z7549,Z2875,Z2875⟩⟩,⟨⟨Z244,Z4875,Z244,Z244⟩,⟨Z1217,Z5646,Z1217,Z1217⟩,⟨Z2246,(R Z6828 u64 64),Z2246,Z2246⟩,⟨(R Z3181 u64 64),Z7724,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z5011,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z6052,Z1382,Z1382⟩,⟨(R u16 Z2453 16),(R Z7110 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3471⟩,⟨⟨Z601,(R Z5137 u78 78),Z601,Z601⟩,⟨(R u93 Z1527 93),Z6390,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7319 u64 64),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5414 u20 20) u84 84),Z1138,Z1138⟩,⟨(R u103 Z2016 103),Z6666,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z2959 60),(R (R Z7611 u64 64) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4917 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1248 u84 84),Z5746,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u45 Z2299 45),(R Z6877 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,Z7788,Z3260,Z3260⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z5052,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1411,Z6094,Z1411,Z1411⟩,⟨(R u113 Z2507 113),(R Z7169 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R (R Z5174 u78 78) u106 106),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6436,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2762,(R Z7371 u104 104),Z2762,Z2762⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4766 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,Z5476,Z1165,Z1165⟩,⟨(R Z2056 u36 36),(R Z6710 u64 64),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3018,(R Z7663 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z353,Z4957,Z353,Z353⟩,⟨Z1311,Z5871,Z1311,Z1311⟩,⟨(R u109 Z2325 109),Z6987,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3316 u124 124),(R Z7815 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z554,(R Z5090 u78 78),Z554,Z554⟩,⟨(R (R Z1463 u84 84) u124 124),Z6184,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u113 Z2549 113),Z7234,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5320 u20 20) u84 84) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1654,Z6476,Z1654,Z1654⟩,⟨(R Z2808 u39 39),Z7494,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4806 u106 106),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1193,Z5554,Z1193,Z1193⟩,⟨Z2210,Z6767,Z2210,Z2210⟩,⟨(R u60 Z3067 60),(R Z7687 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z369,(R Z4984 u106 106),Z369,Z369⟩,⟨Z1348,Z6006,Z1348,Z1348⟩,⟨(R u109 Z2363 109),Z7039,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩,⟨⟨Z574,(R Z5114 u78 78),Z574,Z574⟩,⟨(R u93 Z1493 93),Z6260,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2588 49),Z7280,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩,⟨⟨Z962,(R (R Z5348 u20 20) u84 84),Z962,Z962⟩,⟨(R u103 (R u100 Z1797 100) 103),(R Z6572 u104 104),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨Z2841,Z7520,Z2841,Z2841⟩,(R Z4142 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4258 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z986 u84 84),(R (R Z5358 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 (R u98 Z1847 98) 100),Z6586,(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨Z2850,Z7537,Z2850,Z2850⟩⟩,⟨⟨(R u100 Z180 100),(R Z4831 u106 106),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1198,Z5593,Z1198,Z1198⟩,⟨Z2231,Z6776,Z2231,Z2231⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7705 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z380,(R Z4995 u106 106),Z380,Z380⟩,⟨Z1355,Z6018,Z1355,Z1355⟩,⟨(R u45 (R u15 Z2395 15) 45),Z7084,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3388⟩,⟨⟨Z579,(R Z5121 u78 78),Z579,Z579⟩,⟨(R u93 Z1499 93),Z6354,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2603 113),Z7290,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4422,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z5398 u20 20) u84 84) u106 106),Z1114,Z1114⟩,⟨Z1924,Z6632,Z1924,Z1924⟩,⟨(R Z2889 u104 104),Z7554,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z262,Z4899,Z262,Z262⟩,⟨(R Z1227 u20 20),Z5675,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2255,(R Z6848 u104 104),Z2255,Z2255⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩,⟨⟨Z455,Z5028,Z455,Z455⟩,⟨Z1392,Z6066,Z1392,Z1392⟩,⟨(R (R Z2483 u80 80) u104 104),Z7125,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3495⟩,⟨⟨(R Z613 u80 80),(R Z5144 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1535 93),Z6404,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2708 113),Z7336,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3818⟩⟩,⟨⟨⟨Z88,Z4747,Z88,Z88⟩,⟨Z1145,Z5427,Z1145,Z1145⟩,⟨(R (R u103 Z2025 103) u104 104),Z6678,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7638,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4940 u20 20) u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,Z5810,Z1254,Z1254⟩,⟨(R u109 Z2314 109),(R Z6924 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3294,(R Z7800 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z512,(R (R (R Z5075 u20 20) u78 78) u84 84),Z512,Z512⟩,⟨(R u60 Z1420 60),Z6116,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2514 113),Z7185,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3563⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z5181 u78 78),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1592 93),Z6450,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2776,Z7381,Z2776,Z2776⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4787 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1175,Z5494,Z1175,Z1175⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6740 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3047 u124 124),Z7670,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),Z4964,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1327,Z5966,Z1327,Z1327⟩,⟨(R u45 Z2331 45),(R Z7013 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,Z7825,Z3321,Z3321⟩⟩,⟨⟨Z562,(R Z5097 u78 78),Z562,Z562⟩,⟨(R u29 Z1477 29),Z6210,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7245,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3642⟩,⟨⟨(R Z906 u20 20),(R (R Z5328 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2817,Z7506,Z2817,Z2817⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4278 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R Z5364 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1854 100),Z6596,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2859,(R Z7541 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z195 1),Z4850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,(R Z5618 u106 106),Z1204,Z1204⟩,⟨Z2238,Z6809,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7711 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z400 u80 80),Z5000,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1359,(R Z6026 u64 64),Z1359,Z1359⟩,⟨(R u109 Z2411 109),Z7089,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3454⟩,⟨⟨(R u16 Z584 16),(R Z5126 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1504 29),(R Z6370 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2613 113),Z7311,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1124,(R (R Z5403 u20 20) u84 84),Z1124,Z1124⟩,⟨(R Z1949 u34 34),Z6644,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z269,(R Z4908 u78 78),Z269,Z269⟩,⟨Z1235,Z5701,Z1235,Z1235⟩,⟨(R u100 Z2273 100),(R Z6860 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3233 u64 64),(R Z7771 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z471,(R Z5040 u106 106),Z471,Z471⟩,⟨Z1401,Z6078,Z1401,Z1401⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7151 u64 64) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5159 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6418 u104 104),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2731,Z7341,Z2731,Z2731⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4754 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1149,Z5439,Z1149,Z1149⟩,⟨(R u103 Z2029 103),Z6684,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2997 u106 106),(R Z7642 u64 64),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z329,(R (R Z4947 u20 20) u84 84),Z329,Z329⟩,⟨(R u93 Z1287 93),(R Z5846 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2318 109),Z6971,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3304,(R Z7804 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z5081 u20 20) u78 78) u84 84) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u60 Z1432 60),(R Z6138 u104 104),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7212,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3575⟩,⟨⟨(R u16 Z788 16),(R Z5186 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u16 Z1623 16),(R Z6462 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2782,Z7389,Z2782,Z2782⟩,Z3879⟩⟩,⟨⟨⟨Z139,(R (R Z4793 u20 20) u84 84),Z139,Z139⟩,⟨Z1180,Z5505,Z1180,Z1180⟩,⟨Z2159,Z6753,Z2159,Z2159⟩,⟨(R u60 Z3054 60),Z7676,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4970,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1335,Z5982,Z1335,Z1335⟩,⟨(R u45 Z2335 45),Z7017,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,Z7835,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z566 16),(R Z5102 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z6218,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7266 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3649⟩,⟨⟨(R Z932 u84 84),(R (R Z5335 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6510,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u103 Z2823 103),Z7510,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4298 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1864 100),(R Z6606 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2870,(R (R Z7545 u64 64) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),Z4871,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1211,(R Z5637 u106 106),Z1211,Z1211⟩,⟨Z2242,Z6824,Z2242,Z2242⟩,⟨Z3158,Z7716,Z3158,Z3158⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5007,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1369,Z6038,Z1369,Z1369⟩,⟨Z2435,Z7093,Z2435,Z2435⟩,Z3462⟩,⟨⟨Z595,(R Z5132 u78 78),Z595,Z595⟩,⟨(R u29 Z1508 29),Z6380,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2617 113),Z7315,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4733 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1134,(R (R Z5410 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u98 Z1968 98),Z6658,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2942,(R Z7597 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z285,(R (R Z4914 u78 78) u106 106),Z285,Z285⟩,⟨Z1242,(R Z5736 u106 106),Z1242,Z1242⟩,⟨(R (R Z2291 u106 106) u124 124),Z6874,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3242,Z7776,Z3242,Z3242⟩⟩,⟨⟨Z488,Z5045,Z488,Z488⟩,⟨Z1408,Z6088,Z1408,Z1408⟩,⟨(R u49 Z2494 49),Z7160,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3533⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5164 u78 78),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1566 29),Z6430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2750,(R Z7362 u104 104),Z2750,Z2750⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4759 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1157,Z5459,Z1157,Z1157⟩,⟨(R (R Z2052 u36 36) u39 39),Z6696,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u60 Z3006 60),(R Z7660 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u103 Z336 103),Z4952,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1304,Z5859,Z1304,Z1304⟩,⟨(R u109 Z2322 109),(R Z6984 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3311 u124 124),(R Z7809 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z546,(R (R (R Z5086 u20 20) u78 78) u84 84),Z546,Z546⟩,⟨Z1451,Z6158,Z1451,Z1451⟩,⟨(R u49 Z2526 49),(R Z7230 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5313 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1647,Z6470,Z1647,Z1647⟩,⟨Z2786,(R Z7394 u64 64),Z2786,Z2786⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4798 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1187,Z5527,Z1187,Z1187⟩,⟨Z2198,Z6761,Z2198,Z2198⟩,⟨(R u60 Z3061 60),Z7683,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z366,Z4977,Z366,Z366⟩,⟨Z1345,Z5996,Z1345,Z1345⟩,⟨(R u45 Z2339 45),Z7025,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3357,(R Z7847 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z571 16),(R Z5109 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1490 93),Z6244,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2578 49),Z7273,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3691⟩,⟨⟨(R Z957 u20 20),(R (R Z5341 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6522,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u103 Z2833 103),Z7515,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R (R Z4126 u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4334,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R (R Z5386 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2877,Z7550,Z2877,Z2877⟩⟩,⟨⟨Z247,(R Z4885 u106 106),Z247,Z247⟩,⟨Z1221,Z5648,Z1221,Z1221⟩,⟨(R u60 Z2248 60),(R Z6831 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3182 u64 64),Z7725,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5022 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z6054,Z1383,Z1383⟩,⟨(R Z2456 u64 64),(R Z7117 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3472⟩,⟨⟨Z605,(R Z5139 u78 78),Z605,Z605⟩,⟨(R u93 Z1528 93),Z6392,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u100 Z2660 100),Z7323,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3795⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4740,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1140,(R (R Z5417 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u103 Z2019 103),Z6668,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u60 Z2962 60),Z7624,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4919 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1249 u84 84),(R Z5797 u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u45 Z2306 45),Z6881,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,Z7789,Z3261,Z3261⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5053,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1412,Z6096,Z1412,Z1412⟩,⟨(R u113 Z2508 113),Z7176,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z5176 u78 78) u106 106),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1580 93),Z6438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2764,(R Z7372 u104 104),Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4767 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z5477,Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6713,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3038,(R Z7665 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z354,(R Z4959 u106 106),Z354,Z354⟩,⟨Z1315,Z5907,Z1315,Z1315⟩,⟨(R u109 Z2326 109),Z6989,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,(R (R Z7816 u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z558,(R Z5091 u78 78),Z558,Z558⟩,⟨(R (R Z1464 u84 84) u124 124),Z6186,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u113 Z2550 113),Z7235,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5322 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z6480,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2809,Z7501,Z2809,Z2809⟩,Z3974⟩⟩,⟨⟨⟨Z172,Z4808,Z172,Z172⟩,⟨Z1194,Z5555,Z1194,Z1194⟩,⟨Z2212,Z6770,Z2212,Z2212⟩,⟨(R u60 Z3068 60),(R Z7697 u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4985,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1349,Z6008,Z1349,Z1349⟩,⟨(R u45 Z2383 45),Z7054,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3375⟩,⟨⟨Z575,(R Z5115 u78 78),Z575,Z575⟩,⟨(R u93 Z1495 93),Z6270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2589 49),Z7284,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3708⟩,⟨⟨Z979,(R (R Z5350 u20 20) u84 84),Z979,Z979⟩,⟨(R u103 (R u100 Z1798 100) 103),Z6578,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2843,(R Z7531 u104 104),Z2843,Z2843⟩,(R Z4146 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25737 ok25737)
