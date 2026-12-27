import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37225 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375401) (lf 130856380121176) (lf 77978150488493595035746308)) (node (lf 122058542669974) (lf 98961281540148) (lf 122058542669974) (lf 122058542669974)) (node (lf 581699) (lf 783713201815928862) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 129751499767816) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731907719) (lf 3440987) (lf 9003056061838852423768) (lf 9731907719)) (node (lf 128104447385737) (lf 1008923970718318659) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 864783492666884136) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 9076897039547911536652) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 918813493921603600) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412517) (lf 7896017190651223769104) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 918829986595913774) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8781541974282720559126) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 963857187447791646) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845361676440) (lf 7084333434206809341976) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973401685) (lf 117653516173366) (lf 5973401685) (lf 5973401685)) (node (lf 16980484285) (lf 135255903092846) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1089541) (lf 3359035) (lf 8781541992974418231352) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 117660831105078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 954849988058726430) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 130851011411976) (lf 15101272273) (lf 15101272273))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 8264825971336519286800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 7084333445201925619756) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 7969669061156398088212) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250851340) (lf 756694357796782104) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103916265447589) (lf 7896125277042280857616) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 954858784151945262) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434676543674628493180980) (lf 101166210285606) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963857191877664914) (lf 918841537642201128) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564851) (lf 83568118644760) (lf 1564851) (lf 1564851)) (node (lf 15101272277) (lf 7896161332227578953792) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 8560262117887677497380) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 8781713129760258621496) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1008911876090257472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027382921) (lf 1008893184392675358) (lf 14027382921) (lf 14027382921)) (node (lf 1990851) (lf 82472767504396) (lf 1990851) (lf 1990851))) (node (node (lf 5167489029) (lf 3473789) (lf 5167489029) (lf 5167489029)) (node (lf 846771849111306380) (lf 6641584550441164013584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 954857684640120876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 7969822183543728963604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 83568118751256) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 6641539518842936737816) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 1135006070465806388) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 114361557975096) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252196339615170568) (lf 918828892922937388) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953559213) (lf 1008889885857792024) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1008923970718318670) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 7305793449980110340134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 9002983994349209714758) (lf 13355786375)) (node (lf 31338833174537) (lf 116553870327875) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476048404616) (lf 8264925063722461151272) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906676933) (lf 130851279847436) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 878288798419763216) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8264916043329066860560) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 963864884029276204) (lf 14027432081) (lf 14027432081)) (node (lf 7449731119) (lf 91269531746326) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283283) (lf 878297595452440606) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 7822176175558769311768) (lf 4362543159) (lf 4362543159)) (node (lf 119311441649815) (lf 9298113875234985246772) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 135253218738246) (lf 7852466233) (lf 7852466233))) (node (node (lf 972878684850651272) (lf 107214061092910) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 8264898036627138740254) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 82472499068936) (lf 16980386013) (lf 16980386013)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 134155988795496) (lf 1335429)) (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 8707601867903835865096) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3318163) (lf 9003083083436616695896) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 7896125290236420390952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 118756785979406) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 107212048023568) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 918813493921497104) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1008901980485500974) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 8560262110191096102934) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532782744) (lf 7895990173451506008088) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973401625) (lf 1008922871206674486) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 101166076067876) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 8707800052675719594040) (lf 4630618117)) (node (lf 125905692598437) (lf 123158389325878) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 7527136360068471586846) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892581) (lf 7674674271766769500168) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964941) (lf 6420178585559972954128) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 8264925065921484406828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 878296495538143256) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025301) (lf 963849490866487312) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 7896161322331974303790) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461493) (lf 1507384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 963862690173468712) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 7527136356769936703512) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638552) (lf 9298122889031309770816) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 127005338443943) (lf 112155421147203) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335813) (lf 9298113863140357341214) (lf 14564335813) (lf 14564335813)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709974640019669132) (lf 756683907470262288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 7527136367765052981292) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598604) (lf 9002983966861419020308) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1220629) (lf 954870333587488792) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 711652309242986520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003847) (lf 9298023803242437673012) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577872102) (lf 130854232637496) (lf 16577872102) (lf 16577872102))) (node (node (lf 119307280507029) (lf 107213927071788) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091053) (lf 9298113859841822457880) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 9298122900026426048596) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 8560262118987189125158) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 9076870049835984470086) (lf 11208417415)) (node (lf 57728185999397) (lf 117660831105102) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 810740297138339880) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 8707691942095406694412) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 774708755769425936) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071952929991475342) (lf 7084333429808762830864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 8265096202707324796972) (lf 1728595) (lf 1728595)) (node (lf 16040935598) (lf 118757322850326) (lf 16040935598) (lf 16040935598))) (node (node (lf 117110136283269) (lf 86865915330590) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 6420241640352802766872) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 918839882200645686) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862694456) (lf 130855843250256) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 156136825651212) (lf 954858789453594670) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581121) (lf 774706000950558750) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 7305586267904576503816) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3473695) (lf 118760544075846) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 134156391448686) (lf 1335431)) (node (lf 1368227) (lf 105564055535670) (lf 1368227) (lf 1368227)) (node (lf 11953940565911115702338) (lf 810734799580200990) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1585320401457348696) (lf 8707610875103090622472) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11342520453) (lf 3473761) (lf 9076870068527682142312) (lf 11342520453)) (node (lf 3154485291) (lf 6420151563962208682000) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 963862685006020648) (lf 130305886871749) (lf 130305886871749)) (node (lf 860263) (lf 118756785979406) (lf 860263) (lf 860263))) (node (node (lf 783713206245908614) (lf 963877532305375248) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 1008885487811084304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 7822284274044454305838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879251) (lf 783718705078321192) (lf 118207768879251) (lf 118207768879251)) (node (lf 499755) (lf 7084360455804573614104) (lf 499755) (lf 499755)) (node (lf 6510288921) (lf 1135030259721961526) (lf 6510288921) (lf 6510288921)) (node (lf 2064608) (lf 130852890460196) (lf 2064608) (lf 2064608)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 8707836081472738623544) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 918839882200670272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 8265006123018195828766) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 7969885227341442498568) (lf 1876131) (lf 1876131))) (node (node (lf 1140957195) (lf 3449251) (lf 1140957195) (lf 1140957195)) (node (lf 11068532857727317475340) (lf 7526983229984559317008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806791) (lf 810742496161595436) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315693645) (lf 134150351650836) (lf 7315693645) (lf 7315693645))) (node (node (lf 114358941237388) (lf 810737553325326360) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 8265096187314162008080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 9298122879135705120814) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 1769560) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759301641) (lf 783720896249823267) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 8265006119719660945432) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 1135019264605536332) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 118758396592166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3244363) (lf 8781587035567761784900) (lf 1543626759)) (node (lf 1035923583082487970) (lf 963882476215304259) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14564237449) (lf 774711498508697640) (lf 14564237449) (lf 14564237449)) (node (lf 7852564549) (lf 130851279847436) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049810471) (lf 6420241635954756255760) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750412305) (lf 8265006130714777223212) (lf 53331750412305) (lf 53331750412305)) (node (lf 1135037413527748780) (lf 108861718052886) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3556974613) (lf 1008913529116033048) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407757334) (lf 9297870665461944008728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 8265060178308352278580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 118760409858116) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715094446217) (lf 1008900885470511148) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 6420223629252828135454) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 76974940848136) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 107764488110136) (lf 3211543) (lf 3211543)))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 9002983999846767853648) (lf 22541666164743)) (node (lf 101716168335525) (lf 123158389325902) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 9297969753449839362088) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8707800028486463782924) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603750407) (lf 810737552788455440) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 7895990169053459496976) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 810743594062610478) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449976913) (lf 135249997512726) (lf 7449976913) (lf 7449976913))) (node (node (lf 954862087049461892) (lf 918823944785068062) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639449) (lf 7527046284777389129752) (lf 3825639449) (lf 3825639449)) (node (lf 135804116066455) (lf 1008911876090232886) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585663037532) (lf 130856380121176) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1288081172555022350) (lf 1008901984982138926) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223028284) (lf 7822194193255813709854) (lf 175926223028284) (lf 175926223028284)) (node (lf 794719) (lf 90169080578056) (lf 794719) (lf 794719)) (node (lf 3195173) (lf 135253218738246) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 8781532985775163473976) (lf 1597579)) (node (lf 29140078370853) (lf 13086867510) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 9297969747952281223198) (lf 15369609413) (lf 15369609413)) (node (lf 15101321433) (lf 114358336749576) (lf 15101321433) (lf 15101321433))) (node (node (lf 11342651529) (lf 3162467) (lf 11342651529) (lf 11342651529)) (node (lf 15772000427) (lf 7526956208386795044880) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 9298113868637915480104) (lf 130306960662733) (lf 130306960662733)) (node (lf 128108541542568) (lf 8781587005880947834894) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 44531361898509) (lf 1135014318145765392) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025331) (lf 7822284257551779889168) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 7822338317239982850094) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 127554355527716) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532435) (lf 92369915920424) (lf 118208171532435) (lf 118208171532435)) (node (lf 1414164371881738282) (lf 8264952076524132401176) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441764505) (lf 954868679756595264) (lf 119311441764505) (lf 119311441764505)) (node (lf 1835200) (lf 8707691955289546227748) (lf 1835200) (lf 1835200)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 8707908139066776682552) (lf 10000375941)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 15637995717) (lf 8265060166213724373022) (lf 15637995717) (lf 15637995717)) (node (lf 1892515) (lf 78074720927756) (lf 1892515) (lf 1892515))) (node (node (lf 3020038157) (lf 3375485) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 8264852992934283558928) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 9297969755648862617644) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 127553281785876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570224147) (lf 864780748853870616) (lf 5570224147) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 9298167898639304491024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 98961281433652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041811574325428) (lf 1998964) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945329673) (lf 878300894926897196) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 8265060162915189489688) (lf 499757) (lf 499757)) (node (lf 1827037) (lf 9298167931624653324364) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 134151559610406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 9076734941847163109446) (lf 4765048839)) (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 15638077577) (lf 8264916056523206393896) (lf 15638077577) (lf 15638077577)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 734170311808974864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 7527046280379342618640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436448785) (lf 7896125292435443646508) (lf 5436448785) (lf 5436448785)) (node (lf 909391) (lf 130851950936086) (lf 909391) (lf 909391))) (node (node (lf 5704687637) (lf 1135014318682636312) (lf 5704687637) (lf 5704687637)) (node (lf 31339772813337) (lf 756688303906160664) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1008905279020580916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986815033) (lf 134153572876356) (lf 7986815033) (lf 7986815033))) (node (node (lf 972861642219094152) (lf 810743601377476654) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516151) (lf 7527028273677414498334) (lf 516151) (lf 516151)) (node (lf 761933) (lf 81372987424776) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 127555697705016) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740061023700435124228) (lf 3211609) (lf 9076843033735778336848) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 963886874261880899) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 963862685005824040) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 9002983962463372509196) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 864770297587589136) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308920467) (lf 7084360451406527102992) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 7896017207143898185774) (lf 16309215443) (lf 16309215443)) (node (lf 202317522370664) (lf 9076626829067826954262) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 30238247673875) (lf 107212987547678) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115288703145) (lf 8264916047727113371672) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076770979996205891734) (lf 963882476215304246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088509751603462204) (lf 134155988795496) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 105014031999119) (lf 1135014320159031342) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559225) (lf 6641611579735509680158) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 108860778528776) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 130855843250256) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 135254426697816) (lf 1106053)) (node (lf 122058542669966) (lf 954862087988478004) (lf 122058542669966) (lf 122058542669966)) (node (lf 614467) (lf 7822203200455068467230) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 130851011411976) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778631) (lf 3473755) (lf 9076843038133824847960) (lf 10268778631)) (node (lf 128105521160329) (lf 1008923977362178134) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 8265006128515753967656) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 82472901722126) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938927759) (lf 918841536031588368) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412501) (lf 8264952072126085890064) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 95662746550318) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 7969930271034297679894) (lf 7852679219) (lf 7852679219))) (node (node (lf 30238650327059) (lf 1008895937332641822) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881064) (lf 7527055291976643887128) (lf 105565532881064) (lf 105565532881064)) (node (lf 48934106603545) (lf 123151745400886) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139544861982818492) (lf 91270471270436) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 9002902921859335503928) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 123151745204259) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 963857187447685150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 134149546344456) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 9297843639466133225488) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7527055302971760164908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1212436) (lf 16040943787) (lf 16040943787))) (node (node (lf 1225023080250851336) (lf 774702701744513048) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103916265447573) (lf 8265060158517142978576) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 963865983540903982) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 114360350015526) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963853893275631750) (lf 92369916117032) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564843) (lf 963853888912801816) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 8265096213702441074752) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 9003074058645175894072) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1135012670153392192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143175) (lf 1134993975838097438) (lf 15638143175) (lf 15638143175)) (node (lf 1990819) (lf 1146892) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3506557) (lf 5167751181) (lf 5167751181)) (node (lf 1062952877763674276) (lf 756683905859649552) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929432590) (lf 963864884029079596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 8781478922788425629716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 107212584894488) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 711652307632373784) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 864790089736650804) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 118759604551736) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573028832560988168) (lf 918841537910636588) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16980123837) (lf 1134990677303214104) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1135024762163740750) (lf 1728715) (lf 1728715)) (node (lf 3244303) (lf 8560181054193896308774) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3178833) (lf 8781695123058330501190) (lf 10134610055)) (node (lf 57728185999399) (lf 116561319460942) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874094915720) (lf 810740295527727144) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 756694357259911184) (lf 17043571204107) (lf 17043571204107)) (node (lf 131404458745999) (lf 9297933711458680799248) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 1008900880974069804) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040935654) (lf 7305658333195195957270) (lf 16040935654) (lf 16040935654))) (node (node (lf 99516071190661) (lf 810737553727979550) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655849) (lf 7895963151853741735960) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 8265105214304626065460) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 118761215164496) (lf 7047159865) (lf 7047159865))) (node (node (lf 156134677839884) (lf 864786790463569966) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953575583) (lf 9297915704756752678942) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 129755526299716) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 135255500439656) (lf 1597573)) (node (lf 352291) (lf 1008905279020490804) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 810734797969588254) (lf 1663171) (lf 1663171)) (node (lf 53332555800657) (lf 91268592222216) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9731907717) (lf 3375457) (lf 9076870059731589120088) (lf 9731907717)) (node (lf 1044936279962468488) (lf 5829855753602429288464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724082885) (lf 8265060171711282511912) (lf 114912724082885) (lf 114912724082885)) (node (lf 15503777959) (lf 130851414065166) (lf 15503777959) (lf 15503777959))) (node (node (lf 711647915559436422) (lf 954842291477438480) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64324987297813) (lf 79170072133648) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1135002771930923054) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 8781623039076013375510) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517438318590189256710) (lf 1135014319085289502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864792845361676440) (lf 8264925054926368129048) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288981) (lf 1135023662652096566) (lf 6510288981) (lf 6510288981)) (node (lf 210014103650366) (lf 118758262374436) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 8781587028970692018232) (lf 2483200005)) (node (lf 99517413499013) (lf 138549404860470) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 864777995108745246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925349) (lf 7969822176946659196936) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 59926403915789) (lf 6641539514444890226704) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 810742494550982700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501035) (lf 127553281785876) (lf 8389501035) (lf 8389501035))) (node (node (lf 79724123619464) (lf 783709901133471768) (lf 79724123619464) (lf 79724123619464)) (node (lf 103915996881045) (lf 1008885487811280912) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 8265096203806836424750) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 1605700) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13745439023113) (lf 1008898686447255592) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 864774696573861912) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 954875276826361932) (lf 778333) (lf 778333)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 9002902928456405270596) (lf 1543577607)) (node (lf 127004935774343) (lf 112163272900684) (lf 127004935774343) (lf 127004935774343)) (node (lf 15638077637) (lf 8265105202209998159902) (lf 15638077637) (lf 15638077637)) (node (lf 7852630117) (lf 118756651761676) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3408255) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062952877763625100) (lf 7822176171160722800656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465229) (lf 864785691690139692) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413930598572) (lf 9003074038853966594068) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1677893651) (lf 963853888912908312) (lf 1677893651) (lf 1677893651)) (node (lf 93696104730989123407855654) (lf 7822131139562495524888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 918833285265195060) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577872086) (lf 134152767569976) (lf 16577872086) (lf 16577872086))) (node (node (lf 101715094462601) (lf 954857689941966892) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 8265105198911463276568) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 9298167936022699835476) (lf 6510321741) (lf 6510321741)) (node (lf 3490065) (lf 8707908129171172032550) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3391829) (lf 8560262142076933308496) (lf 13355901063)) (node (lf 57727112224777) (lf 123151745400867) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 7822230227550390878248) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 9002839847275296391180) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 878296495001272336) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664260750) (lf 7527055287578597376016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 9298113870836938735660) (lf 5839167571) (lf 5839167571)) (node (lf 16040902830) (lf 127553416003606) (lf 16040902830) (lf 16040902830))) (node (node (lf 810731505810817156) (lf 107212987351070) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 6641602569237720039448) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 105558351282230) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693418338057388088) (lf 134154378182736) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1279072875734794252) (lf 954858784151855150) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 127556637229126) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 135255903092846) (lf 1597575)) (node (lf 1400995) (lf 105557613084726) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 7822230222052832739358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348688) (lf 101164197019656) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001391241) (lf 3490145) (lf 9076897090125446414440) (lf 92919001391241)) (node (lf 3020251147) (lf 6641512492847125954576) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 1008898681950814248) (lf 112713566560397) (lf 112713566560397)) (node (lf 860201) (lf 127552879132686) (lf 860201) (lf 860201))) (node (node (lf 783713206178758790) (lf 1008885487811190800) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 1134986279256506384) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 7896071250339426730030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019665060905138) (lf 1343524) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 87421443301511) (lf 878297596123529256) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 7527082313574408159256) (lf 516147) (lf 516147)) (node (lf 12691792317210438565912) (lf 918839882334961728) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2064576) (lf 134151425392676) (lf 2064576) (lf 2064576)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 8781623057767711047736) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 105564055650368) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 918821190637289502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925351) (lf 7969930263337716285448) (lf 1925351) (lf 1925351))) (node (node (lf 3020005387) (lf 3539321) (lf 3020005387) (lf 3020005387)) (node (lf 11068532865973856059404) (lf 711647911196475408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535523106831) (lf 7822230229749414133804) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 101165002326036) (lf 8389501005) (lf 8389501005))) (node (node (lf 114358941237384) (lf 89620398653464) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 9298113855443775946768) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 9298167915131978907694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 1900648) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945346057) (lf 783720904101576748) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074925) (lf 9298023787849274884120) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 127554489745446) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 8707836088069808390212) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 963882483530252364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15637979273) (lf 7527046293573482151976) (lf 15637979273) (lf 15637979273)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 6641602564839673528336) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 9298023798844391161900) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 114359276273686) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 1134990677302861848) (lf 5704458261) (lf 5704458261)) (node (lf 1515577) (lf 6346436649659320827928) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 9298077846437966217268) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 127556503011396) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007061) (lf 1008900880973979692) (lf 119309428007061) (lf 119309428007061)) (node (lf 532543) (lf 6641584558137745408030) (lf 532543) (lf 532543)) (node (lf 8389369941) (lf 78074452492296) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 108863999754296) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 9076770976141740277840) (lf 22541666230281)) (node (lf 92919941079177) (lf 138549404860494) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 864783491727278120) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 8781587004781436207116) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789794823) (lf 878300893047848976) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691421747) (lf 8264925050528321617936) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 7084360467899201519662) (lf 14430150867) (lf 14430150867)) (node (lf 7449944145) (lf 7305739397988488773654) (lf 7449944145) (lf 7449944145))) (node (node (lf 954862087250813060) (lf 918841536971112478) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543145) (lf 774702704026288152) (lf 4362543145) (lf 4362543145)) (node (lf 9076798002144061571270) (lf 1135012667535654966) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585663037500) (lf 134154915053656) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1288081174635470870) (lf 1008901980485607470) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028280) (lf 7895981169550786134046) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 91268592222216) (lf 6510338079) (lf 6510338079)) (node (lf 3260709) (lf 118761215164496) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 7969885253729721565240) (lf 1335443)) (node (lf 29140078338053) (lf 116559171977270) (lf 29140078338053) (lf 29140078338053)) (node (lf 13758931077) (lf 864777994169139230) (lf 13758931077) (lf 13758931077)) (node (lf 15101321425) (lf 118756383326216) (lf 15101321425) (lf 15101321425))) (node (node (lf 6198790635083801870468) (lf 3309923) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745452171) (lf 684626313432203280) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 9298167911833444024360) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 734173610880778264) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 7896071233846752313360) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 7896125293534955274286) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566517) (lf 129753378816036) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532423) (lf 107213658439720) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 9297969744653746339864) (lf 1564861) (lf 1564861)) (node (lf 15101272279) (lf 963875879145553984) (lf 15101272279) (lf 15101272279)) (node (lf 16913268928) (lf 7305793448880598712356) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 8781695115361749106744) (lf 11074117765)) (node (lf 30239724216359) (lf 954868679756505152) (lf 30239724216359) (lf 30239724216359)) (node (lf 13356277897) (lf 9298077834343338311710) (lf 13356277897) (lf 13356277897)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891))) (node (node (lf 5167521805) (lf 3391869) (lf 5167521805) (lf 5167521805)) (node (lf 130303739125901) (lf 9297870661063897497616) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197523471) (lf 864785690750533676) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 130851816718356) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 864774695835664408) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 6198817661073102192664) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 954862082686631988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 2015350) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 94568939175980) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107757) (lf 9298077831044803428376) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 963886874261880910) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8560262136579375169606) (lf 9597689991)) (node (lf 31338833174565) (lf 1135019267223158860) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638143113) (lf 9297933724652820332584) (lf 15638143113) (lf 15638143113)) (node (lf 15638241477) (lf 118756651761676) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401546) (lf 684626312694005776) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 96218744414351) (lf 774698305979777040) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 8265060173910305767468) (lf 6510223377) (lf 6510223377)) (node (lf 909359) (lf 135249997512726) (lf 909359) (lf 909359))) (node (node (lf 83418980840614172431630340) (lf 756694358199435294) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 7084306412609045069848) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1135006070466002996) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986683961) (lf 114362497499206) (lf 7986683961) (lf 7986683961))) (node (node (lf 972878684850667668) (lf 878300895061114926) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4228243487) (lf 756691604051656734) (lf 4228243487) (lf 4228243487)) (node (lf 1024093) (lf 6789068426640514777096) (lf 1024093) (lf 1024093)) (node (lf 3440925) (lf 129754720993336) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740061028098481635332) (lf 3277145) (lf 8781713142954398154832) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 1008922871206674499) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 1008898681950617640) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 8707908114877520871436) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 864780748316999696) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089970077883973778) (lf 7527082309176361648144) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 202317522370640) (lf 7674737329858134196246) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 30238650343447) (lf 954849988058832926) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288703129) (lf 9297933715856727310360) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 1008918473160097846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549869) (lf 130857722298476) (lf 16980549869) (lf 16980549869))) (node (node (lf 122606218043535) (lf 98966985687092) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 783713200205316126) (lf 106115624304824) (lf 106115624304824)) (node (lf 778319) (lf 114358336749576) (lf 778319) (lf 778319)) (node (lf 3211559) (lf 134154378182736) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3391789) (lf 129757942218856) (lf 1138821)) (node (lf 999903581552427150) (lf 963869287243235380) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 680003) (lf 7895990176750040891422) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 134149546344456) (lf 14967038111) (lf 14967038111))) (node (node (lf 11342520455) (lf 3490139) (lf 8781713147352444665944) (lf 11342520455)) (node (lf 828755251310133384) (lf 1135024762163740739) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 918826688195428392) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1163278) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911371) (lf 89619861979152) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 9297969740255699828752) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 954858784151748654) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896979) (lf 8560226081394077073430) (lf 7986896979) (lf 7986896979))) (node (node (lf 47830836371475) (lf 1008893184392585246) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532881048) (lf 783709903281045528) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288983) (lf 138546787237942) (lf 6510288983) (lf 6510288983)) (node (lf 210014640652382) (lf 8560036937906308562980) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7969930289725995352120) (lf 4630585349)) (node (lf 99517413531813) (lf 123156241842230) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1008893184392478750) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 135249057988616) (lf 843877) (lf 843877))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 6198817656675055681552) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 7822203208151649861676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 101165002326036) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250834952) (lf 774708756306296856) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101716973625493) (lf 9298077826646756917264) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 1008901980485697582) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576181) (lf 118758396592166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963857191877664902) (lf 92364211773480) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466539) (lf 1008889885857595416) (lf 1466539) (lf 1466539)) (node (lf 14564368537) (lf 9298113881832055013440) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 9003056033251550101540) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 9076870042139403075640) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 7896161313535881281566) (lf 14564253833) (lf 14564253833)) (node (lf 8929278100447367282850) (lf 101164465455116) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 7084306408210998558736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 1008900880973873196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 8560226080294565445652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161436819) (lf 954852741401444376) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258007) (lf 7084261376612771282968) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 7822284277342989189172) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 94568939372588) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 7896161310237346398232) (lf 12685058221) (lf 12685058221)) (node (lf 122060556353738) (lf 1135030259721961550) (lf 122060556353738) (lf 122060556353738)) (node (lf 3375377) (lf 8560226090190170095654) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 9003056051943247773766) (lf 11208351879)) (node (lf 57727112241161) (lf 117653516173347) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766020744) (lf 7084360464600666636328) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16443547845) (lf 7969822179145682452492) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 756683906732064784) (lf 17043571204103) (lf 17043571204103)) (node (lf 855780147877691534) (lf 6641611572038928285712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 1135001672419491884) (lf 15101206673) (lf 15101206673)) (node (lf 131407344877742) (lf 101165136543766) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 810734798842003486) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 8264898033328603856920) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 9298122882434240004148) (lf 135804116164807) (lf 135804116164807)) (node (lf 1693418338862825560) (lf 127557308317776) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 156136825323532) (lf 95668451000366) (lf 156136825323532) (lf 156136825323532)) (node (lf 12819226783) (lf 6420241643651337650206) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 82472499068936) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 130855037943876) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 130857722298476) (lf 1138823)) (node (lf 417827) (lf 1008913530995081268) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 7305658325498614562824) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3408225) (lf 9076897081329353392216) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 6198790635077291409424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323595) (lf 9298077839840896450600) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 90169483231246) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783705509597364358) (lf 954870333050617872) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 954842291477331984) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 7527136368864564609070) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 9076843001849941131286) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 774711505823563816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 9297942723055982067736) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 1008923970718318646) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720439936224313406) (lf 127554355527716) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 9002947957855609290808) (lf 4630683653)) (node (lf 125906229502117) (lf 138546787147830) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 7822284265248361283614) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885))) (node (node (lf 909820592747806859) (lf 3408249) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11068316684945203691532) (lf 711647909585862672) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 7084360466799689891884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742797) (lf 129752305074196) (lf 7315742797) (lf 7315742797))) (node (node (lf 936828446616682632) (lf 783715955561054232) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702322458773) (lf 1134986279256702992) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 9298113871936450363438) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1622086) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301653) (lf 1008898681950724136) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 7822284261949826400280) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 963882476215320652) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 9076689904751377694788) (lf 2617319431)) (node (lf 127005338427527) (lf 954875276826345539) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027366537) (lf 9298122870339612098590) (lf 14027366537) (lf 14027366537)) (node (lf 7315693637) (lf 127552744914956) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 8264898028930557345808) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 7822284272944942678060) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 1228822) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3556941843) (lf 1008895936929988632) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 7822338320538517733428) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805928259798) (lf 135252279214136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507017) (lf 954870334929666092) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 9298122867041077215256) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 9298167937122211463254) (lf 8389402717) (lf 8389402717)) (node (lf 3522833) (lf 8781695105466144456742) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3424597) (lf 8707836094666878156880) (lf 13356032135)) (node (lf 57728185999369) (lf 123156241842254) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214667) (lf 7896017203845363302440) (lf 5302214667) (lf 5302214667)) (node (lf 7047274567) (lf 7969876222341210996748) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750411) (lf 783715955024183312) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 783705505234534416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718215763) (lf 8265105209906579554348) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 130851950936086) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 954846693886673028) (lf 864780749256523806) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638497305) (lf 774702702415675416) (lf 31339638497305) (lf 31339638497305)) (node (lf 122609976533143) (lf 954868679756480566) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693417238545760312) (lf 127557845188696) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1302559) (lf 954870335063883822) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 7527046288075924013086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 7969669054559328321544) (lf 6510338135) (lf 6510338135)) (node (lf 3522847) (lf 129755660517446) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 135256305746036) (lf 1204363)) (node (lf 1466531) (lf 10939383862) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 7896017198347805163550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401457315920) (lf 107761266884616) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10268844169) (lf 3514795) (lf 9076897093423981297774) (lf 10268844169)) (node (lf 11745468587) (lf 684626311821590544) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 1134999473396236328) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 130851414065166) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 7527136352371890192400) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 8265006131814288850990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 101166076067876) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 810740302842593320) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 810731501045317656) (lf 516139) (lf 516139)) (node (lf 123709622509781) (lf 7822338327135587500096) (lf 123709622509781) (lf 123709622509781)) (node (lf 16913268928) (lf 135250937036836) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 9002983986652628320312) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 105558351306816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027382981) (lf 7822338308443889827870) (lf 14027382981) (lf 14027382981)) (node (lf 1990887) (lf 8781623031379431981064) (lf 1990887) (lf 1990887))) (node (node (lf 5167489035) (lf 3187075) (lf 5167489035) (lf 5167489035)) (node (lf 11068532865973856010252) (lf 7822131135164449013776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028331806735) (lf 7896017206044386557996) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389500973) (lf 108861583835156) (lf 8389500973) (lf 8389500973))) (node (node (lf 114358941221000) (lf 83567380447256) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 8265105194513416765456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 864790088797044788) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 1933420) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846103) (lf 878297596391964716) (lf 48932092846103) (lf 48932092846103)) (node (lf 499765) (lf 918817892102406168) (lf 499765) (lf 499765)) (node (lf 680011) (lf 8265105227498765598796) (lf 680011) (lf 680011)) (node (lf 3514795) (lf 129753513033766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 7969930297422576746566) (lf 2617434119)) (node (lf 1035920284480454790) (lf 1008918477656555596) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143185) (lf 7822194198753371848744) (lf 15638143185) (lf 15638143185)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549))) (node (node (lf 774698310208405636) (lf 112163272884259) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11142112669538808283150) (lf 774698304369164304) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 918828887218683948) (lf 6510223437) (lf 6510223437)) (node (lf 909419) (lf 118757322850326) (lf 909419) (lf 909419))) (node (node (lf 46732801155093) (lf 1134996726496591896) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558581) (lf 6420223625954293252120) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 954862082686828596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 129755526299716) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007049) (lf 1135001675037114412) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309039) (lf 756691602441043998) (lf 4228309039) (lf 4228309039)) (node (lf 761941) (lf 78074452492296) (lf 761941) (lf 761941)) (node (lf 3424537) (lf 114361557975096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 8707908152260916215888) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 138546787237955) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 918826688061030440) (lf 15772246155) (lf 15772246155)) (node (lf 7986798631) (lf 8560262104693537964044) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863667727) (lf 89619861782544) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 9297942718657935556624) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 7527082325669036064814) (lf 16309199059) (lf 16309199059)) (node (lf 7315726417) (lf 7674674279463350894614) (lf 7315726417) (lf 7315726417))) (node (node (lf 1237015) (lf 89620801503262) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 7822194189957278826520) (lf 4362543129) (lf 4362543129)) (node (lf 8191327264458147414166) (lf 112155421147190) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436585662906428) (lf 129757942218856) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1288081174635470862) (lf 1135002774548742190) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223011896) (lf 8264916051025648255006) (lf 175926223011896) (lf 175926223011896)) (node (lf 6376054863) (lf 1114120) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 127557308317776) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 8560181064089500958776) (lf 1597587)) (node (lf 55528894341157) (lf 117658683621430) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369674949) (lf 918821190502891550) (lf 15369674949) (lf 15369674949)) (node (lf 15101305049) (lf 127552476479496) (lf 15101305049) (lf 15101305049))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 7822104113566684741648) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 6641611587432091074604) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 82473304375316) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 711652308504789016) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 918813494055895056) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 8265060175009817395246) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852433461) (lf 135250937036836) (lf 7852433461) (lf 7852433461))) (node (node (lf 711652314142883974) (lf 864783498371137576) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548467) (lf 864774695634255896) (lf 1548467) (lf 1548467)) (node (lf 123709622509721) (lf 1008911876090347584) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162371) (lf 7969885242734605287460) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 9003056044246666379320) (lf 13221601413)) (node (lf 56628540153895) (lf 963875884313002048) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335815) (lf 954849988058923038) (lf 14564335815) (lf 14564335815)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884133) (lf 6346436645261274316816) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 918828887084285996) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 134150351650836) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 918817891968114712) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 6346391613663047041048) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 963869282075590708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974935) (lf 107764488110136) (lf 974935) (lf 974935))) (node (node (lf 48932092846089) (lf 864785697394393132) (lf 48932092846089) (lf 48932092846089)) (node (lf 1024061) (lf 954846689524039704) (lf 1024061) (lf 1024061)) (node (lf 1810635) (lf 1008922871206674510) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 7674674288259443916838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 8707836089169320017990) (lf 10134560903)) (node (lf 22542605918217) (lf 1135019264605519939) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874766020804) (lf 783718699374067752) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 878285499884830736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644407632502292496) (lf 9298077842039919706156) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449731119) (lf 90170020102166) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 774708756708950046) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558569) (lf 7527028270378879615000) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653084887) (lf 7896161325630509187124) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 118760544075846) (lf 7852597337) (lf 7852597337))) (node (node (lf 7969822186296669536392) (lf 95668450803758) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516143) (lf 7822176178857304195102) (lf 516143) (lf 516143)) (node (lf 15101305045) (lf 7969660047360073564168) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 130854232637496) (lf 3473693) (lf 3473693)))) (node (node (node (lf 84122371432583) (lf 3359067) (lf 9076870055333542608976) (lf 84122371432583)) (node (lf 101716168319113) (lf 1008922877850550356) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 1134999473396039720) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 9003056020057410568204) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 864770297789153296) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 810727102998806544) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9297969756748374245422) (lf 16309182611) (lf 16309182611)) (node (lf 202317522337872) (lf 7969885235038023893014) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 47830836387863) (lf 954870333990141982) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973658265) (lf 6641611576436974796824) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 1135019264605519926) (lf 1777753) (lf 1777753)) (node (lf 16980549821) (lf 135255768875116) (lf 16980549821) (lf 16980549821))) (node (node (lf 104464276177038) (lf 864790095440904244) (lf 104464276177038) (lf 104464276177038)) (node (lf 1597507) (lf 7084333437505344225310) (lf 1597507) (lf 1597507)) (node (lf 6375989279) (lf 118756383326216) (lf 6375989279) (lf 6375989279)) (node (lf 3309863) (lf 135253889826896) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1204357) (lf 3457325) (lf 130857453863016) (lf 1204357)) (node (lf 303139) (lf 1008905279020367907) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 8264925058224903012382) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 90169080578056) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 84122371432581) (lf 3539291) (lf 9003074076237361938520) (lf 84122371432581)) (node (lf 1044936279962468516) (lf 1135030262339436640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 7822338313941447966760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 114358739402766) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 79170072240144) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 864770297587744784) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 963865983540707374) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 9076734915458884042774) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 1134996726899245086) (lf 30238650327047) (lf 30238650327047)) (node (lf 101716906541208) (lf 7822203197156533583896) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287348761) (lf 963886874261880886) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652350) (lf 8707610890496253411364) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8560226100085774745656) (lf 1409392645)) (node (lf 95119098552453) (lf 123151745310774) (lf 95119098552453) (lf 95119098552453)) (node (lf 47834057990151) (lf 1134993975837900830) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 7305739390291907379208) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3277173) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 6346391609265000529936) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 7895990184446622285868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 114359142055956) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724190736521) (lf 774702703288090648) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025317) (lf 954842291477528592) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007239381) (lf 1135002771931119662) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461525) (lf 127554489745446) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963857191810515078) (lf 954855490918711336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466222563498) (lf 1134990677303017496) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101272217) (lf 8265105220901695832128) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 9076870031144286797860) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3211591) (lf 9076897063737167347768) (lf 1105927)) (node (lf 96218610196615) (lf 112161125417036) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637995657) (lf 8265096195010743402526) (lf 15637995657) (lf 15637995657)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877763674252) (lf 7527028265980833103888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712209) (lf 1135001672419295276) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 8781623037976501747732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 945853788350218387) (lf 954846689523949592) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 65424633159703) (lf 7526983234382605828120) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 7896071253637961613364) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 129754720993336) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094462613) (lf 94563235029036) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 8265096191712208519192) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 8265105231896812109908) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 8781587019075087368230) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 9076843028238220197958) (lf 13355835527)) (node (lf 31338833158153) (lf 117653516173379) (lf 31338833158153) (lf 31338833158153)) (node (lf 1044953874766004360) (lf 7527082322370501181480) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16443547813) (lf 8560117989505461846028) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 878294295977984016) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260774) (lf 783705503623921680) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734800) (lf 7896161321232462676012) (lf 123159329734800) (lf 123159329734800)) (node (lf 131407344877742) (lf 107762206408726) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136316053) (lf 89620801306654) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 9297915701458217795608) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 9298167918430513791028) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 129756331606096) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 156136825651220) (lf 107214061289518) (lf 156136825651220) (lf 156136825651220)) (node (lf 105565935485086) (lf 6641602572536254922782) (lf 105565935485086) (lf 105565935485086)) (node (lf 16980353229) (lf 6789077433839769534472) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 135253084520516) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 134156257230956) (lf 1204359)) (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 7527082316872943042590) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 7674593206973476683784) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10268778629) (lf 3440993) (lf 8781713156148537688168) (lf 10268778629)) (node (lf 1400875) (lf 6346364587667236257808) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 954855485617061928) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 963849490866397200) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337380) (lf 963849490866290704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 864786791201767470) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9076870023447705403414) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 878296496611885096) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 810731499434704920) (lf 499763) (lf 499763)) (node (lf 5973385241) (lf 1135024762163740726) (lf 5973385241) (lf 5973385241)) (node (lf 16980385985) (lf 129753378816036) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 8560262128882793775160) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 138551552344118) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 7896071241543333707806) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 9076626821371245559816) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 11068532865973856059428) (lf 7084261372214724771856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 44535523139655) (lf 7527082324569524437036) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 130851816718356) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 936828446616682632) (lf 878297595049787416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 7896161305839299887120) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 8265105211006091182126) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 1704016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945346069) (lf 1134999476013858856) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 7896071238244798824472) (lf 532541) (lf 532541)) (node (lf 761931) (lf 1008918473160114252) (lf 761931) (lf 761931)) (node (lf 3416479) (lf 114360350015526) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 7969930296323065118788) (lf 4764803079)) (node (lf 783718705347707014) (lf 954875284275494988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143173) (lf 9298167906335885885470) (lf 15638143173) (lf 15638143173)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841409253391) (lf 9297915697060171284496) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223439) (lf 7896071249239915102252) (lf 6510223439) (lf 6510223439)) (node (lf 1135037413930401964) (lf 101165136543766) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1677893637) (lf 1008889885857701912) (lf 1677893637) (lf 1677893637)) (node (lf 93696104703966975552176150) (lf 8264852997332330070040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 7896125296833490157620) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577773782) (lf 114362363281476) (lf 16577773782) (lf 16577773782))) (node (node (lf 119309428007063) (lf 963864889196724268) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 9298167903037351002136) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 76974940848136) (lf 794717) (lf 794717)) (node (lf 3277077) (lf 9003056034351061729318) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3539285) (lf 8781623070961850581072) (lf 1122313)) (node (lf 10920940896786378440740) (lf 123151745400899) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 99740291179273090748661770) (lf 8264952085320225423400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927751) (lf 7969930265536739541004) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789794827) (lf 878297594512916496) (lf 43432789794827) (lf 43432789794827)) (node (lf 8781505959233624260750) (lf 7822203192758487072784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 9298167914032467279916) (lf 5704933395) (lf 5704933395)) (node (lf 7449976937) (lf 134150485868566) (lf 7449976937) (lf 7449976937))) (node (node (lf 954862087250813074) (lf 864777994370547742) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639465) (lf 7084324427007554584600) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068439) (lf 963875879145439286) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 129756868477016) (lf 2072701) (lf 2072701))) (node (node (lf 1288063580368977934) (lf 1008901980485435427) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 774706002561171486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338127) (lf 8707538817509052563464) (lf 6510338127) (lf 6510338127)) (node (lf 3178789) (lf 130855172161606) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 7305793459875714990136) (lf 1335435)) (node (lf 1351717) (lf 5235040310) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 8264952079822667284510) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401323098192) (lf 108860778528776) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11342585993) (lf 3539297) (lf 11342585993) (lf 11342585993)) (node (lf 11611234443) (lf 7084234350616960499728) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8265096200508301541416) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241449) (lf 135249460641806) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 1134986279256612880) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 864770298527350800) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 918829986730311726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566579) (lf 114360215797796) (lf 8389566579) (lf 8389566579))) (node (node (lf 118207768879239) (lf 92362600939555) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 7896017195049270280216) (lf 417835) (lf 417835)) (node (lf 14564384981) (lf 7896125303430559924288) (lf 14564384981) (lf 14564384981)) (node (lf 16913268928) (lf 7305739405685070168100) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 9076770962947600744504) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 107215269249088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253893) (lf 7896125284738862252062) (lf 14564253893) (lf 14564253893)) (node (lf 1892547) (lf 9076870015751124008968) (lf 1892547) (lf 1892547))) (node (node (lf 1140957189) (lf 3219847) (lf 1140957189) (lf 1140957189)) (node (lf 95119232770189) (lf 7895918111459421437968) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 8264952087519248678956) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315497005) (lf 118757188632596) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 107212584697880) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9298122862643030704144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 918833285130797108) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 1949806) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31337759285257) (lf 810742501865848876) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 7896125281440327368728) (lf 8389107765) (lf 8389107765)) (node (lf 1558297154291384394) (lf 9298122895628379537484) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3547567) (lf 130853024677926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 8781587036667273412678) (lf 4764917767)) (node (lf 1035923583015338118) (lf 1008918473160097859) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335753) (lf 7895981175048344272936) (lf 14564335753) (lf 14564335753)) (node (lf 15906709733) (lf 101164465455116) (lf 15906709733) (lf 15906709733))) (node (node (lf 918813498284261508) (lf 116561319460899) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11142328850567594852390) (lf 7084324422609508073488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395921) (lf 7822338316140471222316) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927759) (lf 127553416003606) (lf 7449927759) (lf 7449927759))) (node (node (lf 3556941829) (lf 1134990677303123992) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813353) (lf 6641584554839210524696) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215052822) (lf 963869282075787316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815065) (lf 130855037943876) (lf 7986815065) (lf 7986815065))) (node (node (lf 828746454143238280) (lf 1135014320024813612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309023) (lf 7084306415907579953182) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 5534689829625983565832) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 118759604551736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9003056057440805912656) (lf 9739988966106397196292)) (node (lf 101716168335497) (lf 138551552344142) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 954855485616865320) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 6912794663) (lf 8707836057283482812428) (lf 6912794663) (lf 6912794663))) (node (node (lf 81604190059559036492267526) (lf 79169333936144) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 810727101388193808) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 810743595673223214) (lf 14295916691) (lf 14295916691)) (node (lf 1657385143260479568) (lf 7969822184643240591382) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 17044108140563) (lf 86866653634590) (lf 17044108140563) (lf 17044108140563)) (node (lf 3825541145) (lf 7895981166252251250712) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 954875276826345526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436585126035516) (lf 130857453863016) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 10551960982613777367054) (lf 1135002771931029550) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575609) (lf 9297933719155262193694) (lf 12953575609) (lf 12953575609)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 129756331606096) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 8707755016679445807160) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 117653516083254) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 86866653528094) (lf 14295801989) (lf 14295801989)) (node (lf 15101305041) (lf 129751499767816) (lf 15101305041) (lf 15101305041))) (node (node (lf 5033271307) (lf 3375473) (lf 5033271307) (lf 5033271307)) (node (lf 15771984011) (lf 7895891089861657165840) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 783720896786710572) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6789077440436839301140) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389073414974177288) (lf 878288798956634136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 7822338300747308433424) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 9298077843139431333934) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329169461) (lf 1359910) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7895918115861830975622) (lf 918826693899681832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 918817891968008216) (lf 1548459) (lf 1548459)) (node (lf 14564384921) (lf 1135012667535769664) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 9076843020541638803512) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 963875879145463872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077639) (lf 963857187447881758) (lf 15638077639) (lf 15638077639)) (node (lf 1925283) (lf 8707529812508821061644) (lf 1925283) (lf 1925283))) (node (node (lf 3020005381) (lf 3441021) (lf 3020005381) (lf 3020005381)) (node (lf 130303739076749) (lf 6420223621556246741008) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 94563234922540) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7305739396888977145876) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 6420178589958019465240) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1008905279020384308) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 108863999754296) (lf 974903) (lf 974903))) (node (node (lf 10330573028832560988180) (lf 864785690951942188) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559221) (lf 963853888912998424) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1135023662652096590) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 8707691956389057855526) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 8781623065464292442182) (lf 11208302727)) (node (lf 57727112241189) (lf 1135019269370642508) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882010476680) (lf 7895990182247599030312) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891648401540) (lf 711647910458277904) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015105872015) (lf 7895981161854204739600) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206733) (lf 954857684640317484) (lf 15101206733) (lf 15101206733)) (node (lf 7449927759) (lf 8560027923010472411158) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108257235091) (lf 783715955963707422) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 756688305516773400) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610110881943) (lf 8265096207105371308084) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 127556637229126) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850667656) (lf 95662008352814) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516127) (lf 7895963155152276619294) (lf 516127) (lf 516127)) (node (lf 15101305037) (lf 8781316786604770230280) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 135252279214136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3391835) (lf 8707908156658962727000) (lf 92918464454791)) (node (lf 128105521160357) (lf 1135023662652096579) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 7527136365566029725736) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 9003074034455920082956) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 918813493921341456) (lf 87420906365063) (lf 87420906365063)) (node (lf 29140480991253) (lf 7822230214356251344912) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 864786790262161454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 202317388120144) (lf 8560181045397803286550) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 47830433718279) (lf 963859941058854942) (lf 47830433718279) (lf 47830433718279)) (node (lf 106115288604825) (lf 783709901670432792) (lf 106115288604825) (lf 106115288604825)) (node (lf 53332287348821) (lf 116553870327862) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980484317) (lf 134156391448686) (lf 16980484317) (lf 16980484317))) (node (node (lf 122056462221454) (lf 918841538447507508) (lf 122056462221454) (lf 122056462221454)) (node (lf 565315) (lf 7527055295275178770462) (lf 565315) (lf 565315)) (node (lf 778271) (lf 127552476479496) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 127557845188696) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc4135241869a233440fc8b1103d48fe16182cb052e035a91ec3e10dc948ee3018622a473028406b52378142042a8eac31702d547268e491d4a46b084c14b801ea43b013c90e5233867e090a918c3e107f542360088644a08f19dc214c401085140de823875f0eba40da823d0470ec64232917c6830dc548b620080590855229e44e88a6a4571d543a9902ea45301040b6522784221a143225225809a013c7e152238286156c27f5221a4422c1438c8afea4431c6c38e8b32a43f01e43f8c7f1116f22dc3de4863a412218a90ec4010852486e03c8845908a22d43dd48c7918e23244345219801e00540855217852a0b9290ac511242722fc436c8b110d9484679d87511e71483e33c86988f3716843cd520d879e0fb23d7c8bb0f5e482e4468610915f22fc3b487b18f6222ba209c3ff0825482645a8844a40f3c4c799825f1e3d087e103821ea40b0844342864500260952901c319074d48061ff864908251c2638485c4a3ff0a540538108a3fb04ec0b651fb84020f9437451f988d6172c24351f7832a037e302820481b7036c00280dea3cf479c30851f58bc6105c25251f387ae05ec0f951f187b603d40fa51cd879e47328f7c7270e4619128f6c73d0f0947ae1dd86b90eed47a630991e787e2479644988951065478e2eb86b3219147862aa88410fcd05ce308850d03cd05be0b7800702e5477e10780350cce0c9c13e82348f470054007860502151e8600087a30f4147763508476886701ac21951db8c2647663c591d7a16a222a3eac8b10fa910ce20485710d0e10ca8eacfff1fb21d6c80551c9a3923f5c3ac9002a3931d8c3ab8fde8a5b084413c8254808f013c796804b1d9a0474797804d008e102478f868b23911486290852d0b89474e33f8254a3a3029c16d8108a39f196434c51cd87620fc28e5c13b0345472621f84331e6610f42b88f310eae3cea8e3c4f30b894716330849d0845470e14a82c0a38322dc3f851bf8e0e1d323fbc13d074d1eb63d687f690f7227443d517d8152042a3f1d17d0fc546f6341868b05cd1cde18e86670e161cda8ddc227003d1ede3f686130f6e225a8d2d1a50fc546e636982eaa36f12fc8dac7b30fd1436e445861290bf436c42f51b38d361b8a8d8c85b117146be3448254a35b084412b51ab828206728d4c13b0339469e26f8622a34b232444551a382be059400f51a18c761cc28cfc29505d546762f18534a3371a1c8ccc4090865465e8c08612a32b10243458432a32708443458256a323177c26f84a4a31f13cc29d47c191521f0242dc8c910b51f3e44e87cea31b1c1c397518b8bbe12928c4d1770b2520663db8818a30f22dc41d51858d160952438c8c910e1460e3e5888c8f671ecc42f4805917a20128c0d0c7111945fe438917d919222e243bc89510ed21063d888748feb210444487f4a2f7179c25551798782447a8bbc83b116e21e28bac81711621f6a8b9c19503bd45c614a9108a2df1a4c803516d8db63cda8b5c6db22d31ba479b51678e360edc3ba51658d2608647c651638d2601cc70e5161a28e457e34d86caa2bb1cfc8a6515b913e1bea8acc68122921d228abc6810dc5455646388c91025454e14a82e69f031cfc7c051518c521d228a7d14f0eba1d7c7a1514f9e8a1d847b6514d8d2644ea8a5cf4b1ee61d8c7bc51498c6a18ec37151478c5218ac371514585e20c3a8a1c5fb21a5450685088c2a27f07a43bb80af0d52447a89ec6810e9144ee36c912f22731bf444fc8c71192227a3dcc8b907b21ee4463878aa26f01cc6fa48a38f66228a87ac3b921e943b61ad90eca26b42d445c5133919644c6863910ea25f17ec36c8784a25b0f041fd510f876a443a895c3c122530dfc1fd50ad86f642b2893c3a505dd44961098215074d448e2fd912187a61b6488dd11b07dd447e14a82c6a23b0ebc854511ba14a1e2a854c6d92151446623985c4a22f0f243638782a22b1a4c37e51138ea61d447b651118f72206c1a6510f8bb61c6c3ba510da1de0fba885c7b30f9204823ecc82d0f9722f43ec47b58f6a1f2a884c225078a0b02883c107040544160a18200902b22f440a5103881610342e2510185e60c4287fc58109d6145287ec4eb0aa943ee18a90f2a1f3079c3ba81490e2a14da87bc6b5056543d62ed86b50eed43ce14a83c5074d43c62ed81e6a1df431c41650ed85e60d32875c5db0ee943a60b381e08fdf1fbc3fcc8b50ff1439e07a90bca1cb42941f946eb8db63a2a374c6e90c661baa871c0e71d09044607490bc821f043c0068110a1c3234c86fc3ed106b1edc41a50dd8db61cfc3c348998db217ec39f87848f3f1e7c44c8626a1b7229446750d98f160b64467880f914a203a86bc6db21ab17fc3c550d38db21e2a868c3e10f25433e16c889f1017232440550cd8276007a865c4f30a6d432637d87771142431e45e88baa18b016c08550c387a20fc40fa90c1905642fe46487e2a17b17f436c83df0f1642ee0fa90b991a21fae44a87eaa16f1f1485ac8c9118d42ce05782c6a16316bc26050af86f242b61df83faa1570f1416150a987a617ec3c590a787e2429646388c91055428e1d783f1017220cc0f490a18f6a1f7a84fc0b903d2048484ec7d9117a1f1a84dc4cf07eb17bc30943f387ea0e341f950998b9e0ebc0f350978132078230bc4710945185630b85ab0c29) (ReplayFast.packedGroup 6 0x209c3c353018cd208ca97fc05d0396026a97ec035045d4bee1a981da895b20741a644a7894e16f425652d1802a068a452c13b25a2399a294c2e11149147e294851ea573015c95c52e985761a7c97452f98a924bde30887a711194bd63798f90a5e70a7432252f18e7a2efa977c86308514bb62988422a5d718cc36452e981460a82973d147241d4b9633c92e38cae1a62970cc3f02f6360296fc66108454b7642887d6a5131a0c8cc52838e1a4b12915c5dd0a6948062ef84a2919305840a347c38052232207cc7c301f147e61f181fca3db029406b48a991523e223e1c7c30f494756014866d1192453e942842aa29714d42e184a4a20f17043114f9f8c0607fa7cec09d0f413e5e7cf8f9d0ec63e5a87bc47301591ea63d487fca13f19b421448c988fe4802458c8b1208d22f68a492c4916b19e48d948b1909e1ffc12048a99f1a098c7c148a58d0a094a3e7c7cf000105ce2e781728f37197c3cd489d8d121d220c5c0570315226e1dc909e912b19bc9444893877643da444d14f2295221e02c9282910b100444e4883827a4752440c751245521fe2fb91ec844713248fc4207840e088a110c207044110461ff8410848b0824122423f841208fa215c401085509061048240906f0f9488347ed906e1fb23f0c8370fc11f3641b87cc904722544114861912a224a42cc89510c120a644a88588f5720a43d547a991121ea2426c8891099215e45288568f9322943e448179162205a3d3c8bd0f4d0e6645e839890ab22f442a48519192214240dc8c9103511be454846e90cb22a4432479d916a1e72313c89b0c4d16de44385b690fb22042db4867910616da428c87d0b6d208e44285b68f4f21fc2db44f190ce13c2237c85108dd0e66411839880031e9c00047a58f4a00023cec79d00011ea63d480008f571eac00052db8c761b2a939c59524e54a2e02c928aa4c3083c9305223881a488a823c059208d477620591dca3e317f48f8512d87c244b28e2c4072389474603291d08543084c15042538422094a128c21104a111de2058476846f083c11b4235841e08d2118c20f046108ce1078232849f08441274423880e108a17dc21505f513fe20684fe845f083c11750eb877a43aa96cc069235d14b6034852ca32701b48c951178bce445a96bc387077e0e2296ac4f30ae54b4e0c7801ea5a303ec00f42cb84ee4612162c2c5073e0b2a967c0612331212e016884aa59b05ac00a80d4904b1a6c36447df8fbe0e6444a8824a59709dc964c05f04ab084434282548fff20a43ff52c788e612a2962c6810e8d4b0e39f8ba0a58302a408651db8be2476a95fc09b257b001408652bb84221a2412851af842246ba435c8bd10d5212e1ff864910950fae3ec83eaa573100495c519580da4652957c13f0b89497e297925e882b0ffc20a42438412090a944c209255e0b4c94452918cbe4a4295cc545085521d62db88751162220295bc06723314ad634e85c4a56701048fe529f907601ea2b5c56b253d147e28f85c4a563178c29b4821919220841cc52af8cde12ec21452ad8e0e1d228c2c2112309474e10891d28a7b00cc04d45398a7216ec29e449f80b2127a955c3c105814aa632c920e90931f0c42452a78cb24a9633d8698a547170c2e08572a50f0e7c172523386460c5c1d3449fa50e127c1049232a543196c22f528388020d1c44e928b093f4a0c4264493893e124c2e2529f8aca171294ec04f250d4a6e3bd87928f371dec3cd872ea533084412a52338cea48ca94bc3ff004a10528e5c1c723954a5633c86e6a52702bc09a527da4fa1b22948c7070ef61cba947c7cb0fc922de14e83a6907722dc41d528d841219d41a38242a517082433b82428a5b19fc2965289909a4a0c1205287880219cc2a1842aa50b461c423528391121ff2940c5c1094549fe340913d0c761bb22afc55f0ab6171293ec63b0e5d15ee1ff86510a1210522bcc5790b7e15ea93dc59924f313cc2bb484b8a1610520c5c4010856062c19c884a913b19cc2a7842a8f8722a43e147d3800e000c0ce4339913a1f4a19ac339073a0cd293bc5f107be1e2493ad0b903e549ce2ee92718c02188a8c2c06d230949be26f8732a4db49b46a483bb195949b61d883ab075a32e2935c0310136003406c41a5834a3a940dc8f42834b06dc0de8ea88343069400781a09e3349ac9368f1904ce3d12936c26b04da3c52935cdff1bee09a46f85269841e00ec117526786ee0dcc5c85265a4ca3aa47a181ad1da949969328ea5036a3a6a932c1bb035e3b3a39cc13b02d51cce2ee85a10c451b4639c862d0e651b3e368862b0d9d498e26f85df0959201e45288069b4b1c6c38e8da4a4c319a411b525f8a46171245dc2d9117622f4406525d8d361b9292dc0a101a949663838730a4af1c1c3328730a4ab0e6c73ac603040539ae2f087929ccf04ec0cf4e659cea39947358e66a4a718a483bc62b0dc941c6813902b0dde40a273ec855117a217273cc66122bd39d673e8e790ebe39d273ec7630ec239f2735c75d1cd540b6816907720d61d84813502da05a41c43af9024a05b1d8c3ae902ca4a31c1c89e474f814204223a5c74b0c6a1d3a927cff71ff21bbc7fa524d8d8e1e42882d1050b89095e108868904ad492e1f0919ea4931b6c8f1524789b2478a922c3a30585490e20385dd0bbe108a413c8d30732)) (q (ReplayFast.packedGroup 6 0x1a6c913407780ee2212a5fc22b058120ee209883b00f1520e2f99482a97b19fc12954b78c6e52daa5dc6390c7e1b8aa5cc3d107dd52de31e86e2a96b0c9c11854b3848e09248cc54b1818607a2a57c6610cbe14caa56c6a10b8952ae2e793b0833706640cd801ea95317c42e787a6a94f13cc2cb8534a94b0cb423d54a385360baaa50c4070816128aa4fc5cb2891527639287290c89526e2f8942d23ae1842a47c29101d6523aa4cc6350c521cd2a4bc46708be19f48cc54958b9e5202a49c605032a07faa48c605032a0802a47c3dd0dc24362a46c5cf2902460c308548b89a217bca44c5cf2902521e8c186128f9b1f3444b5485885a1172a41c1f5056b469430842b1856a0e441585481877202e40f4547f8d3a11daa3ec4eb0b061452a3dc093026911ee333823685db16d423d851285d30bb41d182e8a84f17e4a135479832e077a9efc789272e4f7aa22c4cb28894f7e1b593dea8ef1cf4a23545590e6431c9cd47738e360eec35a8773117e230440b880728a951d68528788a6ef20841a5828f26ed51ce300859d0c4551c6369823907c20b9aa37c4fb028d51b61f09128a8b317fc1ef874528b151ae032824ea8d30a4411d82d6a883510445f50d587be4352459c8b30ed9519e85a90d787b6435a189c3b304320dbc189515b89aa456aa32c6630465514e2ed86b528a61dda9eec14927b9518e1f090aca8c3175c3bb545f8e7e0bcc4138788a8bb1c3427f545b8ed24e5c3c4545983121e3485c81f6a37303848dc481190220b62a2bc66304610d261cc881d069120463f588108b67233445f93870b561dda244c4890b661832a2ac219055e0e5c1875453852222e4460880b100e228c16b82af04be1be2a28c5c90b161832a27c2310cce198c3c1544d85220acaa25d0b5228547ae2eb91eaa89311ac244544789d616042aa544587a61b642fd915a9167206445954438d521e0aa20c86d0a2950fe1e993f58bee4fd2a1ec71521d550ee39e943987a61e22a1bc8ab0ed550d6462939aa86721dc2aa5431a2b61bec2d993bd114150be85a942d8be24e1aa15c73f0ed1231e27585810e7a14544638788a85317e485a942787be4fd2a12c4e30bbe188aa0fc0cd283d508e85a90d38bfa0f7c869436786ce0fb2a10c6db0f15507e063801ea83b0894142541b89c6034436393d4a8331a4c7ec486f903221baa0bc71f27d950562ff9386a6e7174c3b493730ee9504e1f6882b216a4e12a08d0ef0eed4db69b68484a81f138ca06c0d10269502e2358484a8131a4c3b55407913e1bdaa02c46b0db21302a01c23906954fb61db93eca8030f5c2fc81890e8607dc1a6881f0fcd4ffe3428250a7fb1cfc3c493970ecd4fee27b8146a7f309747d953f78fc221ba9fac73d0f114fce45c9166a7e30b049f7c66304694fb6188881727d722fc3ba46ff8d261bfa9f4c3bd0bb61aa43bb53e7844a4f8c9f2c77b05854f8e1128330a7c313cc2ba53df8e3a1da29eec71506654f6e11d834aa7b30bcc39f823b0696207c4669386a7af11ac26053d5a20e12a29e9c5d70d664f461de8776a79f1a4c3b353cd80ca007a9acc62d26b14f2e02d8112a793230c430860ca78f0d9439f93870e32163c9cc53c581a20b1a9e1c5d322cd4f0639f834ca77f0ca4368515ba2b61e2a9dec85509114eee40782d6a71f1d14179938ea6f70f949bd53b98b0a185285dc3df21761e229dbc85f09794ed62fd846b27594ece370878aa76305440f353af9196431c8b353ad8f16217c26053ab8d4a11da9d4c337274f0e9416153a58292079a922d24507f54e8e39f87190bf60f643c493a1a26a43aa9cfc5d30e321dd29cec5b309114e6e38c90eaa7331da49cbc7b111994e5646584e90f4d4e4e41188d0a72321b4288538f904e1e329c6c3e105d5147628e85c4a7171d143c453898e7e06041a6538787b24e1639f8788a70716fc2995381a6e2121a9bfc3b30ba2030c9bec15903d54dee0818e74a6f3040c175537784720b9a9bac67f04a14dce3d888bea6e3215c3ee536f812604aa43bc87711a14db641488c2a6d722fc9b4c7b10ed94d9e1db916702a2230c85081e6a6cb11dc2e253639182215c24453618cc24d7e160935d85321b229adc65f0e624d6631d86c8845f00fc1174ee38f6612fa706c65d0461378e3e487e8908b2114706805900ae378a706c8451c1a01546f44845809601340278ee280f7013433b807b108a10aa9abc65d26ab00d411950cd80c64332120c67704814d4e4348516a08f134c26c90468af74a7c2bd53518f66219a294c0650a514d3e01d8232a08f104c94290468fe31fc41105331807e4cc29a6c60504054d2e32e920ea69309d411a53478e160bea9a2c03902e14d0e0349298a683003c0b5533f807e199c1968234a67b19a40218422a67702948ee5339905a0fba351c6a305414cde09f84fea66b18ec3158734a66709d48e9533184fe1974996c32504690c1e183932ca65f1954209532d8ca60882995c4710d4d4ca6345825280ef211403b47bf8f3a1efc0624305805a0c14110532780aa0cf4121532590da21f2991c66704694c862dc8576a63f0f1488f531d81a2129a98dc16721954c660c88146a62f1974119531587c242ba989c5dd262314d4987c5bf0c454c362858414a6171fd420a53098cd208d2983c3c107f64c161d182c6a607) (q (ReplayFast.packedGroup 6 0x17dca10562f87ca43cab16c17b069958ae2ff91f2ac53175c2408776a5774aec8c9824f00d215e2b13c3cd06be0fbab12c17b1d99588e0c08745069d58460a49610ac430a64161561f875e0fc2b0ec3a5066d586e1d88774ac332fd4abd8ca899b7542ca408cdaac2f1ceca9a56158bf6338ab09cbf52a5e311ab08c0af03c50b461688786ac1f324c39f85fb0f1158360b38334ac1713646da41ef81ce07bab04c3c727cd581eadd950aac0b02e47215603a51e559ab00c6c10f0557fe662952f1b1157f63498f3285630f1c65480b92a5e078c69581490e561e0c19a86a9056157ee3959564abf30ebca8555f78baa07a29d9c5fb276557d663d8899192557ce01e8534abe331840738be0abdf016c03181d8abdb073c10055eb85360e9aaedd5db198957a68c28578abcf065c2178578abcb16ec2e184aaabc7085c19a55e1842a5672969c3d325a546e686a91b929b957762ed95dcabbf4284a8655dd8eee4504a86480b85320e9a0f7d0bf101607bc41055dba82a2fd2abdc5ff2af557663da8122a5a722e4462952d21bd442e0c992d28fd3442c3f455d7aa9e2fd2aead54f19510e5eaa78cc485a30e5c168834aaba70f6c0fa55d185ea43caae7c5db077a57240f355cd8b3e077aae5c57d03bd56a608395a8a6e71c642c79372ab93450487555c7900e1f72ae2c417294d570e10180a12ae957063978332ab7f02ec42b955eab7b0dd41b08ba4ab771f641f855b987a20dd4a6b951cab6f105c25355b586e60dd45b255b383360802ad8c69b058556be1d2839f25e556b65e58189169d56ae1d2839f066156a6082801eab4f080488281a2ab4b0a74acb55a3974a36340be8c24ab430bdc389559f86620ccc01f8232889312ac22484a8ab3b0bd400f48118bc6105caa9853285ab47c41ed881083df0b541a181eeaa53017ca94559b8776176caa791410eed56660b395648f6b1ed4419559785ce562417542a188e211cc15055959eca3c5c12f8f22ab2700f423352f3a24a4bcc1d355919b0603a4612558f80764c5aac6c03b24b5562e03291aeab13019494c55878fb20fcaac2c23b1e3d560e1128288ab03390c79781191d0955fe08e8e42aafb0bdc1d3557b81ce07d2abcc2f7066d5526aa48336aac70f14ab15577aaee34940748c06aaef039c0758c40aaeb08041018063021955ce01e8422aae31c34322556f9bea55ac78f556d89ce3cba967c467259e1172ab5c05f049d43ee14a83c521f60b02ab4c39705ad559e07485fd03e9559620b85a50a71558e1619561862a0e9aaafc4cd2891557627a8532aab70a649955559a1d6052438a8538aaaf134c37d555585321a9aaa9c5c3094551863599460aaa3059c29c554f8bb65202aa6c2952155552e87a85db22825202aa4c3a505910ac610b82b0aa8f0a5416153fd87b24ff2176c5af05d9506e2f0941aa8430f74a1050fd8bda43f2a80c6532a0153a613b94e8aa8b013c214549f8992527aa47c5fb291d1dce1b78772a17717fc85d53b1876a4ec29f1c3c527c54c36016930caa8705040d144f1880a13c2237c40308dd55061dc94b0aa6b17fca9a538b87b24e2aa86c3bd2a194cbe017932e8483016412054b58cce52d29a4c65d269140de02b8884a06b0f8c73a4759a06e1d443ac8757206946de33191b6a68f0c7c9a352ed8cca4bb2980c04326014d5e1409356a4c3010c930553d87be42fc85a953caa7f0f8ca48553d8bfe54d40f9873b02ea15daa9dc5cb09aa184aa58c5d9296154e62ec83ef0fb252c2a9bc5cf076a16443089183295554d61ef8788a7bb0ef42ed87cb218e079c9ee90eaaa67174c0a983bd03cd54c61e381670e560cca9c5c5f7271551d62fb83d30e7a51d4a91552f8baa5202a96c5ff217e42d40f983410f11542e2ec950aaa5717c4308552980b60ba2a93c88b0c2154962f685cf0c21548e1ba83f2a3c347840f9552187460e6c161551f83ea378c091415b813a009c0ad551d8bf205f40f9551b8be6184c8ed888b0da642fc925951981c207d2a8bc6112a2b475c3c450fd8afe43f2a89c46b0ba216daa88c3a5073a089416153cd85ce0bac05093cca74f0f149d38330aa1f0ec49cf550d8bb607a2a85c0bb03d154262a487a6aa0f089414651b780760afc11b4351892212742e2434f86a20e4c1a741f18bfa46dc0f85347827a4d1a976c04125d9541602e813b038a068a6eacdd51d26099474755039d1a3a3c12e8dd4a4fb197c93e550186160882a7fc6d91a0553f60318112a9f70dfc14254f981a21b22458c0591161225602c8894a9ef1b1c06a508d80264232a66c4b1299922c633b88b0a9eb09e497143058caa0c12a79c15902a62a4a8cbd1970eed53c634291b2a9d700eca7554ef8db23602a76c1c5013553ae33182bf046553a60e587d325fd539e070812aa9cb02e44d954e395a6030c57d47ef8fde087aa70c03901a9487e90f821ea9bf097403c54dd8bfe07d2a6dc003022553660328112a7a3176c9e854d7a1820fba994c06d265153562ed87768f9f17fca0a90b923e5056e3e7815aa52b1a6c94a4ac7958e030c55e54d38cfe1a62a52c67f294946868d086caa9a32bb4a67c5cf2847426ca11888aa99b19bc90e54a584f21a6294ec03f2949486e027921b2539532e13a8698a993044c09554c78d0246caa62c6832365530e0208738a983) (ReplayFast.packedGroup 6 0x5a565bc8bf50f9e3312b49c7450f1959de27985972c2b178c20b85328fd303a426987e92c29592e32b86992c8718cc3654345a16a0d1436990d4868b0f5c85f90b529ba0d140708821051e0baab20c89d05d1589697f806905c958561eb9566868b0f642ff9535068a07caafad5f52baf313caa7544ba89622e2677c74f19de331487588b9216a58549c3556f8222338a97fc2eb04aa0b928e3c1152d2259dc7214e058eba38126f9c5e3238d0946001810c83df1e640f7811506f60de41fb825100de55bcb218df32c9608ecb1242519bea575cb20825125fd575eaeb8b8a9937326c5e75691acba00c400680d4ad1f2e940398c7a9b8f163c6e3568d8f965202b45c4f30b2e14dab42c8770aa15a0e27d85c4acff0eb41f84a5594aa296400f534fac324d3c197563b91724e7ab0cc32f0cce0cca16ac29105a947862fc858323c1567e19886632b3d326e0398c9a85430a841d342b187be559a156c03302d907be3cc8791078e07bc158963b077202e414882ad2cfe5862b1dc2b10e9e1e44b1f8bf5078e58ea158c7910e9e32a408a81ef078e02e4b4196850efe0ac44658d090e7e44bc69242b18e9e32a41dc87cb100a0ac2b44c8d10fd65472b43d0b52a695a163c185e701b6393ab41c6a90d6e1e0c2f38d1c8567571c159568187a60fc2af1c0630339200e46590dc855b0ee43eb880303c6578c156561987720cc4199821702925862b3fc2f107ba2082168c3d5216a206c1688820acfb19fc8d65619ac32078aaf1c1492bc559ee02d809aacf343bc1f841ef83de1e62b38d0ef21d5587636d90d987ba436228cc5d50a31576e1ee82d98db60b6228cc1530b1e1462aebc07318c157261f182028947178c251557782a650d2a1ec37703853e06343874883df0efcb1d81ee9a671b6c7c041ef9a6607ba16ac6dd05a934ce699872b0e9e58fcb09961d184934ce699872b1a5654bc3eb90bf180e0f7cb384d338e9e2fd4b1f8ca88aab1d0c2758581031215520f7c3bf2c7607ba627d0a111a10e5eae4954e83df34cc38a874f07ba0e5cabb95db189e575c1dd829103de22e4a1e4c4facb6313ab0cd5c70559576eb0c87eb11a2576a699c7150e9e34caaeac3e321593ece1348fb28ef31f843bc4d339a665724aea55d7ab92575ab3bc0b919dd0e5e6c88397184a1f5cb39c3dd217e55ea136c26d1bee3c841328f44ace355dca6e56378b6221ac28a543189b20f7436d9430a13b427409253e78baa4f9aafbc3af2bed4fe6b2e80312c6d381e7038f8d27f23872703ce0704ca09ac7c1450d8ece14343b553ad8bf64eb2a8fc3d72a3d56d62ea83af27cf054c0f353bd80b6017c172474f8e9e1e62902c4d92ad90c761d2831d0585320eada8c8306ee2ec23a7c3c50f221d3c1bc83fb06f20f141d083a327cd1d3e3c896710e9e0f8414a95630d521b1c87d80af240a31ec64584d907b2324cb07846b119617649de52058f2259c43a783e1052a558c35e86c321e647fc17b9673241e48149035673ace21d3c1f0829521f60dec08a82e72496565c03286892cba37d40398ba52ccf1cfc79d474f8e9e3184b20cc7b0e7e1b6c79d927f1e6d58763eb9163a16a43761ea90dc8e9f59c41bd874f04a34ffc128474face259dc1bd8791078a4bfcb20874f0ef647fc019961d274d0946128956b0cfe59cc8b15641ace259dc1bd92ff0e9e08ac01882c4a5ff37d4b33807317151d3eb38837b022a4bfcb20874ea2c7458c5c551ff878a0c548ff4e079c0e097c705547d82a651f2b3bc3f72ce159d6211933d007a0b02b38d12d2ce14e9e1e2822b274d59ce36d916eace30f14b1d8df32c9659be1b18f28ac8b19ecb228748acdb02ec0f2566b877a542ab34c73d2175597e1de90f0ac4b301c3e78b8aa3c313ac8f0527587be17fc93a90d4abe31cf46c65591984a360cac890bca8970f64a2550b987be42e26b8c7cf1ae157761de95dcabbf02bcaef55858476382a3bcc8c50ef147fe15c83a68e9f1d3c1bc837b23fe5894b37805b1d0a57c40739585184947fe02e80632cd51d3e1e2837906f60454b36965f0e9e0b0416291ff2cd258966848b8b2c4a301ab34d6611d0a4b9490395f08e9f04543a7965d2cd231846848b8b180e01cc0bd8de0acbf0dec1bc966d022a08ac04d965f2cdf599c5b28c7b2c4a2f82b36c1150fa6067404d8015021259aeb2f9669acce57c47425667ab0a44dc5d256658402018c1015663917242d49c556619e3e3a141698f36acbf318489b8b8aacbb00c404d47e38fc61dc2981c05d03390cee19d9302acb71cfc85d565984760d8c7d45657874a0b02b2ac0990509594e85a8786ac87590497f805d000a001cb2181a2a86b0ef487887e1286959460b3859903b537ce6f98d08ac9f1f4c02e809aac9b13fc2e24f2791a254d2788c5f907be4e2c0c492749be758fc6124df19be2099c1308f109be337cc12d8df084db09b413182611bfd09b6793826d1be5592e6308c7b17c20f54b1a56499ede3dc43778f6cac8f19ec3a696458c5a1a6218dc31b074d4c0e1ea833f059e4c0ab21c6052ae959060fe92bf80b64afab1fc3db2c6958f602e81a2a74f00c416050b9852a0b948a980e10da642e4a6e422d845a4e9ab1dc3e307f54b2617592c905c958e602f9298ac6f003406b56358db655ec85cd0b921a958ce0398c92ac63)))) (q (q (ReplayFast.packedGroup 6 0xf84b6f509d81764274a85575f876a500ab49c3d92d2555ee1ee957aaebb46d4b87422f845e5b02badc7191abd5d6610c8f12aeaf0ec43bb43b7876e0b42ba9d62b0fce207cba9575585220ecc1cc57538e7e58b2ba8c7cf1a7d58b617983592c595d3e370970ead13052418848058766500a180c3df2d124fd2157c80507320c04157574da28e2092ba5c27105815cbe113972eae93169484b574787920e9aba2c5e3082e12aaba1c2c10d36198c364574182a205ac751573d876a5cf2b9fcf351e6e1bbc799573dabfe5b42b9dc01700220422b9cc015001e0432b9bc35906995cd631587309b971c746e557338d520b12385c70b0e6145d68ba93b0ad930ef4b645731807205aab97c0d305815cb638884fb05f55cae1e486c72bd6445ab59c3df2d65446e1e9911a8e2713f43895729a9221d2ab93c3e50c7218fc371969aae4b0be41d35723802a001c06b5721802a035a8dcd0bf216a46e28aad15506195c7e2fb85fb1b815c761d596f6ad2717dcb4942d185e60b42b03c3af2c0d44c61d79130ae37166429b5719876e5182b8bd6d122824f0ab89c3bd2e255c561b483eb27615c4e46588d30612437ab88c20f04220a1ab87c46b099a1302affc1592bfd5c3636d86d91a495c2e01880d6a2530f8c89450f183025bc2181c8b90fae0ed4878830321d50b4639f82d0a6cf176c9b356e3adc620aab7bc3d32ded5c264159707a16a4fd2a01c73f28051ea620087a8ae0b134c25e42a985522082b81c4e71c915c061cf96aa88f70a1c23d828aa8070f641ad82f30bfe54d485d945f119a0384147881f28060b92b7fc6a90e2a1e0ab7ec1590e3a0c42ae3c09903b952c6a2695c729615bee38394990e915be61ee83d91a111ea602c87a9048144c61e99131105a5bde1b583eea59b00e49664309877a0c22b7ac3d50db617dc9c7447b806a11eab79c149212d5bc61ec874524824e2ab77c14d02ae1eaa8d0c65f23415bb616096e18cc65b82adfd5bf11815bae14a911f2dd30b0cb73c03b2dcb197411a56e3a17e44eab70c03504695b7e14a913f11961f948dc56dda21e44d49fa56db8cb21a6431a8730adb3197416256d78de21ddab6ad6a10b8647d2184c7cb218e43c418490eaada719fcac456d1876a17540ac81e6a82f176c0ac9416ad9f0f341f7513f877a176c3e590c7227d46e61ef91b8ad9b0bcc46588cd102a207c3d88311069a06bc3b456cb806605aab64d66b22825182b63c71b072d5af638c8396ad7318a439856b18bb64ebca0a568fa4720b02b43c14105f558ce3e581e6ac27010c984560f8cb21cc2b02c0af094d57fe8ba8310abe3001c007809aa7db176c9f647798bb60ef43bc950cabd70b1c161956f80764c8a64dc4410ae9325e2e084a498b300ec01c832e83df07bc3cc474f989e55020f7c1ef0e9e5ac41bc8e43017231620f7c79903de326c08a874f01b6179c1e396b106f25a4462c8df52d7258cc2698f2f09361e0c39f86d91e76494479b47e987ca0fea0f7c1ef19361fa41f283c70e9e52441bd946d0e9655bc64b8f4d2b231cfcaf84c97992e3162ab7c72b02ce5af4a6e4c97992e57fc6c18d8d0fae555e36c85fb0e7a42d43c24c9787b2555c46587cb2a5e0d8c64b555786c6583a9a7c11b1be91fa63f487989c8b5a1c41547e98fd21d3c7228e4301725a52722c74f2d620de405787e9022a5a44b478df48fd31e643a78c9b03de0f1ca36837b269e5644ab78e450fd20d8c5f047e99c8a1fa41b18c92a69f1e6464d81ef07c20dec1e3946d022a1d3c9a782f52aae584c0018163006207840eb859f034d555e08a874f03de326c1e3837b28da036c2f380af0da65b1c3c186a929d60cd462c959102ce57ac3eb87dd216a228caab9604ad8f1b4c3a780af19361cac62c95912bd61f5c3ee90b5114658143f484d3222a2f82b09c11519361d3c06a800d24b607bc1e383e106f651b49a783a501b6179c05782ef253218a433f82332c261e0c19a849b02ce3164ac895eb0fae42d4b0287e909a62f843498f64ac271d3c0f78c9b078e51b4057872b18b25644af587d7216a58143f484d322ba2f82b02d415188157aeb029612a69f57ac9a756c587a6450ab47d68f2c661fa45a7807317c1567e001816ca9c30f1cacf8782a69f53849a75227a96e489ab5ed4eb06695aae17582e700ca48dab02c7e9290217546de556f817255baafac01900160352ab7d56f17e954b61ec952d0fad575e2ff83df03e553761e3872b0bca1e0a8e3c3df2a5944ee1ef94dc99df1a4c1b193fc99b71cfc89d4c9b8f2e336cb5e874f06f60de464d91c71be931666718cc518b2134c8ae4ce9884205a48ce4cdb8f2a336cb5e837906f61d3c08a95f519d201ccb024ce9abae5aaa66dc74f19c6331444c88cb218e1f2c67785db077a4e6c878950d19b61c543bb8ce9029202bc35496c3882e5b062f184ab0b8614eab5fd691013600dc25356bdad621e62b5dd697006a0cbab02d6051be95ae6b478df5022a5816b489604ad6f196439796b58c6a1a62b59c3ef218258aab58c1ef2d5f0efc91856ad885a1192b19d63317815aae5d2889917815aa61e985fb2825547e2fe80e909a6547ab53c18102f6312ab52c6d301c20ba2b51c59709e65a8620b919cad3f197c365569d80d20ba2b4dc21304220b9ab4cc8a30df15a5e19796190465) (q (ReplayFast.packedGroup 6 0x45049e858638f96431cb2f850f21d5609e203840d0bba609c29a98618e2a0524ae75827880e1034c13585f880e10343e590c72cbe43ac0a487150a756176205840729421294c2dc6a930b302bcaee58578a12142cae747798816101c20685e30a66128c25287150d5202bc3bc55938062564ac2ad0030a9e3ba2c29c69b0d3e0baac28c6290c661b3208dc049023601e290fc04f0046487ac27c1cb2c7901de0258076b09b0eec35a85cd0eed612e32f877b24b14cb6326932c9ec3612c76885471ec1612e2a285431db561262ee8622b08f0fec1e18790b0873ccc1348f28a21b0ef488693d0a9db0174a76509f80a612cc84f532d8052610a25bc4b710a11ea601f932c841308243d451b7a36e04d2c22d5c32afd4a7e09d81c903454a5e94f9296b087120c20958418e7a341a510c73d14411dc638a86a90ee160fe31487468823192c284847d082160f626f933cb0771adc35a8b24b073162c2e4952ab06f1b6c8ed42d581ea0b52c1ac3bb0d6a465ac19c3c1227d5e5607484d12f2905ce3e590c710c205cc875583186c25b3ac17c60307c60802ab7c3272add537e01194dea45b19dc9164f159e2a3c8412e8df6840f00bc103582d9196431c9e8582b8afe5492c14c5e309555e76bce9438b04f177429958258db22f0a707c25b1c1d608e2f9861323ae54d2716c5c30b7a14ca708c60127c13826c118e091c5a096c7085823b046099c1308f86b0473e6412e8fbeb043099c7c755158be25452c0fc05f04a5567e007959eb03b2cec5af81111519606e06882c4b0331adc62d581783ca460c30758158b221852ad9c3e32b6555260bd83d70569432e2ee8595219552be1e282252a914ad6a5792b50d914a3e94781f2b0270bcc87856e3adc60fca995c6bb26551c9e36087270f0560463048798904f0a444139420a88317b42c286108e3f4f0c38f9440b01f0ed40f3580d8e7a155ab8fc3dd2a2d15562fc8554acdb1764b3655fb82ce57eaa80c5f12e3d4ece1ee93b2805700aca8054ab876a52aa389c2f90e255a6e0118f16aa370f7ca8d53cdad364f32463c5f7118d4e3e1ec938ea8bf0f64a2f48a580c622928cbc5cd232d4f7e1e993deb017107c464801eb0130f6467f57fd875e5ff2116c6590459601e1ee8960a3b317c48ec8610b007600c06e56198b225862c02c5911679600e00a816cb0030ee40f457ff801a000c06e57fd87d607a298cc15d26313ebe70c825d1f5d5fee3328422af27039cbc957f9a28247aabfbc3d12a3942ce9ee950d074a42caae9c0e72ba55fd6006800301a938e671c8612afe734b42bf8d30aae71284ab946a7a5b215ca14fc29f0d4d5fc621b853aafdf0f1c3c1579daf3a2342a8ad5150c255fb62f89438afd70e841cd8330afd317c41e991e8afcf1854bf2d1e507e55f8e2418e48afc304fc0b657c9841e5f22befc5a508c95f761e991daafb7029c1d357d9874a565abebd49b1559232627b88c8afab13dc0d357d39bea3ccc1328f1eafa300f429c57cf881a190431b87490ae55f3605797cb875e07a2be4c21305855f1e1d89680a63313ec98c57c5a9362c225d6d7c5175a161c6d057c58b1a15fc5d757c3a67a0cc2be0c5850b16311218ec3c5063954e61dc9538a93b0f1ca4e8782aa2f17c4a8b57bf9f163ec412e8e1aaf7b05d415a574986fa059cba457b3841e5eca067c0cf003d232617a88c8af77198c9aa531985ea4c62bdcc3d107e1316662c80d68a4f001400181088a3b149c28e57b78f9607a2bdac09702655ece1088284af631f2caa053a9878a4ea2ab9c6612ae55ebe1d0839b066d5eb617a8336af5700cc19b4dd387360cba08bcdd32f56045c72455618b22558208bc1171bf55eae08c811b1b9d38e68d281f29ba73a1c71c811d1ba54d3e742934f1e5d0ad62f982b503e555862c2858b17890c861909560af53076419281deaf4f2d641b08b5aaf4b199439757a3874a0e7c19b557f9e5e55fc6fa57a1832a167c2ba579f84b63c4aaced1252b3a0e9abcec8610c255e6e31a86290e5d59e62c8858b1695586e1d896792c355e66a8783b122195e5e2c58b60af2b17cc1e88613234a07d2bc9c3db29055e467d8833d1dd158662c28b76ab835864ae0578f90c21852bc6c5ed23cd5766aec83f2a5a30034968578b834a37dabc4c00f000605c2bc3d5410fb259fabc2c3d321c343849fa5783812604caa58c0c30d6e52c2b4cd699119d5e0636d9468a7b30d5c9ec573398c21e3463d54538db60ee4a295077a41e19e483b54d5877a1f2c863950d29aa02bcb99573d8e3a5cf2bbfd62d05e65d5440e577da84244d4a3053ed8e364fb2bbdc5d927611e3636d85ff05e60f64baa829111961f94406878d03e60d1c16b5779a26a1ddabbbc7d727615d6e38a9688ab5b0bccbaa55a3ab5a568a6e5d75b1b96359abadc71b2eb55cee1bc82faa11b5cec8468644aeeb018c0cf576b8cc608dab53d76b2bc556b6b5395acaee7390c6fa81171d0909460028250aee30014001810aaedf57c4b1e576d806a026abb5c015001e0422ab8d1032ae21712846d08d00320422bb4c2fb074d5d9e0a0974f8e1e0beaab4c5fb01d65d3a9bec3b50baa4df29edc23b06c655a49ed53f3a16a21fa1dbc3b727e55d963499397a72e1daab7ac2912de95d8e0c496f0aec30d5c1ee93d8ab671814ad956df8782) (ReplayFast.packedGroup 6 0x51260f387cb105a61b2a1ec4cb289134ce3a48d32a1df43bca5c530d87a64c329b6c407081a1cac9a6c5e50a754cb63a18f3aa61b0eacb8496f6a42f0bcc1ad9762a2671cf489995349453190431b8a29229f1cfc8a0c7491e7541ee20584070d8e03448bd506f812a078282bc407081a41462f28534a0570ec4b134fe9949e054c06189289f8f460c30a4f1589b6240a527ca4f02a624fa739c3dd23b138e6b87885b0fad37c66f88f149507238448491f111dd29f626b861294ef054cc0b4a558e7628de85a912e8ef3475c30646af8fc2544a355c2810469127e24f8a550c6e18bc204840714f9127e3bc8a770bc2002c20584070032127c35594f70949127e31e863714ee1b8c2f08a550c5e1024009840b080e103400c878f0d32117c12c828304f6171491d86010d5e042c174849f146e25e448489e707a658d224fc409150638e436c905720de41f424f8fc695072a0c71cc4d30996240a541c6d9205529f6272986b08bd29de3bc863d0c5e102c203804714ee29f42ef86ab094a48ec36580d11316044448c4a7d808e29dc36c8409080e117c31e86370dc62954317800b00321b2452f84cb20f641442418e7330d6035a538c0990d3129a6300857294b342d4b624a558ef21024203845c94a761547f44a0d8c0215d24e1c3d72ea526861f1934c92a30f0492249498dc60ba246bc3e1242d23561f294908f8317cc1eb8e388f3f011c53b479d88be61ac22e4741949e163449f471787ca080a36bc6d91ed11aae2ef94a08cef186430e85c48bd3054c7544557a282597a287d7f92a81109e105820d073105fe85a93b28167176c9b693d0808f02cc023817f14fa1d04213876f0aae50d453e862f0c82143c3978f6a8aaf011c0bf80b314fa5c5c5068741077a176c3b7801d0026002c00c84e114aa17a4538846b28c222e446190a12206597c2f583fd8a0e21420bfcf59084e05fc2728f6307fa02cc00e800b02fe102420384e508be02540b68741084e004cc2b89490c4648ec7538601035e067c76943fd81660074005817f0812101c272845f012a05b404b845d0e82109c1fe9857129218dc2048ea71eb606ec0d78f411da64b8c2968f671e46193402c86770b12453c98643fd8c3e3d8a0bfc3fd0aae02cc0bf8a4e87fb19043b780b30c5e1cbc3a098570e323dca0bfd6c9121902ce05985a1304d03161f282008167011c059801d0026002c00c83fd0bc629543a080c51196011c0bf43fd808e02ccc2f88cb02ff4e1c51440b38166011c2cb85a102fd02ce0239827016605fe4a88a82816717ac20497ce808f109c2ed809f0166011c3a08427080e223444887cb218e618c451965f2a1a43ac9e88149015e4cb438a86510d5220e4b6086ab14c6235c1fe87170f3e1b5c34886fc81671d04059888d018b1f2c863950d09064f42059c4270bb6027e30a86130bd617cc2f685ef081210344bc8a690b2258a2023c4270bb6296446a8741084e176c1fe840711162234447885b10e21f2c86398630faa1ec4b2f950d21d64f445278149005a02bc99687150ca21aa4aac8839107a15f42d285970f82459c38b893f14a627fc0a585ed008e292c05989c3018a52bc04e809f134212fc260885106ee1bbc2a4876a808f597c0a5950d015e052446a83fd2a9e02c44e1879d295e011c0bf943d13414e0605d9380ac535e844a14a598c2617ac52c4741884e1d04826c76f0f212966204840d0c2a184c9dc85910be6294c49f97a112e51d063a087798c36187c8814741880e3d3a357c6370c821d1a2abc4df30e1109e2ab86af084e61ccc2e4427884e1abc263874114b11abe21387790e821abc53e8f598c3a186488146af8ef2109c35785a12c52232c5388a830c6e102432084070e8e1cf443f84b1209925462fa8a708e831dbc31786410a021cbc3a049158fb621b42894741880e1c647ac46af8b36167c2cb89512aee29f2213c7790afa176c21384c92c522234c33859f0b2e298cabb8942884f1de42ed8427111a22b448a9876884f1f2c86384c7080e109a2abc779098e176c203986530ea617452c9877111a1f2c8638427aa1a4f4405786a9094e61a2059c0b30d5e1e743cf817f084e1d042ab58778afa1844c3385ef0b2e298ac2ec779098e1684c388a4e94b329f452c85e330b961d6c329863111a22b448ad8730ef215f42ed9577122a167c4a886110bde250a48ac7190ef215f426385db0812101cc33891515061184347873d0ec9619ec338610b0e71de426385a730e255dc49f586d87a60fba48ad7172aee283404a89508ef31de426384070812117422f876f0c6e18bc00e800b0c821a6404c8283012e0a04c36891503de2834398816b2e2e14e453e586d898e1dbc31e862f003a002c3208019304e05b4397833530e21b2406b986d149e5c5c4ff58718bbe6172c36d86530d9283648a81ef141961b6203986d30df12047aa586d880e391a3bcc4c7080e17c43bc888d0f96431caac96292a1a43ac9e880af0d52129c38c8a4eb0d7025c34c58678bde17b453447798bb6184426384070812117c3bc858b0b22252404a9866ac530ef43e590c72c5254323bcc4c70ef2131c204840708be61ac52584d71212164404a8942b0d7134426489030b22025449f5869899e135452555598f96431caac965eb0cf24342688a62b0cb11fc23e95dca283))) (q (ReplayFast.packedGroup 6 0x127c514825329ee173c204859100321842204c91f2c7e24ba06cc25301b21cfc49b40d984a6127c514800b0e7610242068591144203643028573220614742e385e711d63c5430a8641911618f685a80138be25082005c253013e52dc31b801312524a6404f8295296e492c1f083c1093e28a406c800b074d00761f0809f07820fec14a801d0c825cec1d34253813e52dc129890d1251094e37582532a7e2882129c6370026263c12994b70c7a18bc320908d2cc218dc31786992bfa264a4c7c09f0782127c51491290b9e263c4b0942313cd263e24f8a2912b3136c49fc3dd306d1bae48686ea80170074005864105f64424a8886c72471243604f83c1296e18dc48683e1052a51b4acb490d8c6e004c8d646eb9e7624fca5b809f12521bac486493f8c6e1904a9f87468dd752dc04f89290c7a18dc3178641211a24fca5b86ea927f61cc073897892530f848a9490d893e28a44b084db0b9e608a479cfbb05a6404a475c9e113da162ca4d48e7878251b200cc88b217e42d404f94b700260064085924b1506239c4bc957b13cd239e15893b312c1237624f85cf14511f9e2f88a7c880f1de4a1640d98b9e5bdc2c8949b008e28ba04fc49f1452239c20388dd01b2173c04f888d0f9652ac3f388f311d60ee40f393e702924db448647e7893e28a4473840711ba173c04f888d0f96222c85a80d9290252ac4dc85cf0fce27244e6914326da0e349d248dd92522374a45894281b3127c514840701b2131c4c74407880e127c51480d9098e239c4ac85cf013e222c44690b50f9624fc49494ab13724db40a489c903ce25f61c69142927f127c51485cf080e036426388e7013e22343e584e112b2173c1dc81e70292415c2be954113fe615c49f409f81b2131c24f809f145125662e7863d0c5e1b2c02389d712b225f43e58a4b911a60524bed5413002297c05797e292d71b6443f440781b2138420347e7a7ce0e341dc914313911d061dc93e6880f239c24f8a29080e1d04005801901ba00740b6863d0c5e1b343f38ead1c9e3fa406189cc8fcf1f9c2c686b713991f9e35b8928880f127c51487e70be20f8c005801901ba18f431786cd0b9e239c06c84c70c1e22343e5896b080e25f44949541127d25f636c897c880f0074005816d296e101c7288f571d5e120c527497d8b9e292c53189c9018629da4b5d4b71ef63dbc2d48605305261c23f3c49f1452173c47380d9098e25f444590b50fce0f641ef896a8fcf004c00e819d0c6e19043a485f10b9e10243c49143144215e42be894312f21f9c50c4fb387c6611a4bec6132f4217cc4be4e899fb6608470f4e5987be54724dac73d211522567b88f5d1d122254792499bad1a2232454c8a930d6096c7d948e791ce54fc31b86410e8e288479d498f8be23fe2473c99b01b2131c24f8a29136a127c51486370c5e396434c800b0466266c06c84c7296e004c94c82e9240e03844c7951311cd209e1ee8826936b57d42e789b511c20f6c4774e599cb2436c4cd849f14520f2c06c84c72beb173c4da983711dd436e1bf90db07f54d5e8b385852791436e1e1987a9ff3173c02394872c6926d62f886131116223485a87cb292a50844da4e599cb261ea743d1b921b539661e1946c933761ec4cd809301b2004c0058019078651b489484e11cb1266e06c84c7093e28a44cd85f1285a234443085cf0c25266e31b8013253218bc34c800b0466481c4cd4e5981ba532206cc0d91392127c51494b7099e1b5a3ced4b70c6e040c8fc934305d1102e25d8e8681b3036420595f5015e18dc3178409080e1e742be849f1452173c1dc81e90f962234a95440b8816101c2529763094d29c62c8861081b30364c3b8ff530ee52dc7fc86ef0c7a18bc36698771fed0366c3b849f14526194203840908be4d5c78b863d0c5e1b3431b800b003229c434c809701b23fcc72c987905563fdac32d86508b661dcc3e587f8be25232c3ec00b00320364abf890311d6030c72c587b893e1e42c3cc591125161de24f98691451619622d986502693d661ee86e101d64eb23d7c7af0eed127e7ac849eb0eb03442525873b0e623bc0748960b0e703d407588e0b0e31b6c36c89e69f5f3ebc78b586da26a47aac35cfa904be3f62c33c3d306ea5ff2c03d0d5300e1e2ac32c00b00320372c31c5cf23b15426a8484bc93b7276c497585f8be254dac2ec3d923b5615e7e394aab0ab0f04894471782061c5ac14c10304055de6bbc90d4b04f11fc23e8e4eb02f054c71e57f987a259fabb1c63d0c5e5d8c36657e38816101cc144f679e9e5f8c7b357b7af6e2232510c73f14415fde1ef91d8af9f0e7c918534d82924b2e05781e493ff18f431786cd29ba27fa28fc8d7259644b228ec40b080e103428f851d26995ec6a439540a9630ee4a5857a18b161852afac63d0c5e102c20395f5094a129cbb1c5e70d9529c631b862f0812101c538845cae1f0f44b0f4ea1836e3a8278ac4d51e295c261d89460a1835fdc86094b8adef011c4ac56c1899e136c48449f9808e27e28f2d1e507dd58d648c949513ad58a6bd8888cac4f13243095559812a04ca4ffc9ff2a8226e24edd4ab13b5544e2e7889aa9ef17bc2f98978a95f178c29d47e78be605ec1b291f30fce42fc3ea888b037e183c0a98a4f0992298a9b1c4cb08d64d8aa50c73f1ef943fe2ea871d21fd) (q (ReplayFast.packedGroup 6 0x270431c87490d520b62479c5f111e627ec501873f0b16545a479c3b30e3a27a4af08a1a85b30f8c1f0878f14120f2c31f863907ee48f42f882d913f62774a1083b305220abc46542d98e7e50b4467880f141e08444ec829111e60b62507c73f06b63f7a504c983144a27c43c68a08930f27041f083e32986261c50786a907c658d4b4685ff305a4e1a507c6430c721d241f083e3130e1ad4507568d8e3627eab1ac71b12c557d61d995e0941f3df438d873f13f5261e507898714561e344fa55e18522517aad4c3792e214db627287329383084c10a89c107860e9a72ac0972f65296e22684570a7127567b08a5293832704109821507f20e9a4e0d5e12b521aa431c86310012005c52d89d526da1acc4e08e550d314db6108820f26d9296ea4095e12b521ad44d797110d52002400b86b714b6395604b845308b203542534e539caa374412e8e52abc356a41098215074e0fe4af0820f042237c2af0c3f92f6626bc35a898c9f273e4c7dc825d1c4556ee08182e4ab534494ad495b384b218e43188211041e1a6490355a9877e18c432195a9132a26bcad7c7310e363ce2ad4c3f90c7e5c444b98f34a9f7084410794faab3b084c10a83c1074d555e36383c92f9154ae0ac8930aa3725b40888a32a7ab177c9ea551392ce044450a4f898422083c7c48fa904ba0254709551185e60d54a0b54f781265eca99cc1752bad0e661cc9338a9bf0ed4b8a54d78b9e282285bd0b70249530e4db871b13a953064db815112495206a408f28a96f3cd4a4ec2ab1e255206108820f2f3e3c7aa24c2f32e6d4f5e26593d6811b02341138284a6371cac98d50878cfa4ada821c73f162140c684390310ea6410a843c7550eb6421aa1dd83b15b21acc571541f871a5edaa08c4db099e2a6aa02c4cf09aa2ed29efc2eb13b60b929e6d32b25fd4de6c19888ca6db0a1c454898ca657003400180d6a613535c0f952fb84e658e2979c5d901765ff27a6cf4d1e861d5c7a24eb7879e5e1a75ac3e51ce938e671c950a9d3b3adc74e85451d6948d61e883af214d47be14e932aa3d305f42c382b4a3c30f9408181fc918f1c7446351bb8cb246328d2c2b1234a0fd28d1c71d0a29442e27d81990aed440e87293f4895f12bc25887a711961e1287cd82f16ae40d286dc3b128220fc246ec29505ca447c46e82c0a19b1aa4a6e507b875e512282bc537298614ca829c225052a1aa4855504f8c0620da3dac7b502493fe63018e75001608027f4c7cb218e43e278ac09303c139be85f91f09cdb0ebc1ba8e5187d64f9a6d1c17d23c11fbe29682cb08b9090e011825d009a1fbc12142b985720af41d3434186820cf47dd4c659de20cfc7704bad811e020c00f483b804a013441d4b57814200e40054a83a6025eec2534a7d8d361a0c03a4a778b9218420add65f02b65432531c60125a9297e01e9573084619943c14a4f8d3a029423b400b8016433251bc00b2b6528be005980a9453002ca4e4a218016578250cc00b2b3927fe005910a93f3002cad449ed80164bca4f3c00b2b5d278600593cc93b7002ca60419b8016066a4ebc00b23452736005941e914b002c45249c9801648d2322c00b23dd01d60058644803f002c00f404b809606c403a46ab806a1aaa3d7c5cd0be21eba4dcc4eb0e3f174c38f49938da2495c29a498f931e1ad43598cae931f354c35b8cb89317195c364497986be5aca4b9c6570d9509ee33f827b2c71258602694de92871b6436d8d22926f19ec3a3492f88fa31d21fac4d107e9247eadd81e8923313cc2ca85329223054c0f2490d89b647a2484c00b058e0b0c05091ba92070e941cf832e91df010c980931f2611033e00580c9019d23ae7678df703563a92470c8e116b60dac5ab48e186e20dd46324583975a160a46ec00b0cc65302241c8dd090639bc23e8e6c89071204241904e91bb41b473b847f20a5160e6d18da70b062ec23cfc38f07dd1e760a492fa86cf0eac1b346eb8b9e54ac44590b5287518de1d798308c5f1cf49ef44b78bee13ac2e4860d111642d44388785096e154228ec0bb2e05127e38c85d3118d102e7b4840b1eb5011e2c883750b9e011a206c4db0c290da608183e5233d094e1d5836907dd048e1f29378813f181438b4047afca54aa005c49f00161e6200ec0e12cc1002e09188dd093e28a400e94f70c26222c85a809f0016011c4c594212a3627e2005c12311ba127c514801d29ee184c445885b216a002c04f94b720f6094c4b9942112c2492c070940512f1094e09188dd093e28a400e94f70c26222c129812311ba127c514951b013d094e85a9871300d048e005809f093e048c514401d8016027c24f8a29003a048ec34907b099e1e7a00ec49f145217c41f1809f07820fec2e786131116223485a87cb2842048c1bf8379003a276a091c00b093e28a42f885cf0c26222c85a9421296e18dc31786990f3a279c4c986d922dd002e24f8a290016094c48185cb0246027ca5b85f10c26222c85a885b284223bc92580e1280a2422204c5850c19094e0058253093e28a42e78123008e24642f391030be2181430989091222555c4454253893e002c4848a29299e2382091c49f2d8228a206cc38d03d1006603981228017002c1298019093e28a44a185910b9e526c50c4019893e28a42e7849f145217c4b608613146e222a005c00b01b2) (ReplayFast.packedGroup 6 0x1b1c9e249f5abba27d2536c3c1058202bcbe486a92bb928ce10982151465291e9b389fc94670f2400883a68e071c0ca5c49e58c7e18c4109820f058253e4be449d99ed23d5c23e8f7a92e3180c2d3895d89ca188a008c8ed0c7e18e400883570dca3cdc8b689e48057132c7b44011946623b4ad98a8713b20fcc41687cb042218fc31c86e305d2038479b8f2912ba25c4aab85e7075e266447686390c621e642718f2f0de61bc47998f350d320a0c3bd8011026a0e14057802b03c50046008801b012651cc2d38135034e58440ec495d87960e6c1088213041e0ebc50d953907de02bc41582c1217e42d44ae49d994da27624b8c971217a291a543c63f0c721b8c1088011002e044cb30863f0c721b8c4f28f36946726644b68a330c7e18e410886e307ce0ba407090bc94ef195441d4a7393fa002400d9741127129b61a98e5492bb23a44ae4a1b8bb25ff24f2c6d913c9266631c86310422083c4cc82590d3224141fb88a8933324143c783c311da0f841fb801d2f921b1c72a8991135626644cf86db0b9e1354c2e4905ab3a0072476c97511da23ec1d7890491db25d41e191250c7e18e432183e1247a23b469988f4920b42a44824a15a1ca435a4e5c5f32af6136c3db4975939625d43cc4a0f8b9e0ebcbf44a09930647c45364a038b9e428a4f4c3e12b3927761da950a83a7404c7ee90110ea6074c80049d986c226624e8c37506d624c24e7d0a521b9272e4e58213041e0f0c160801c92eb52ec0088017022a273c08582110426274417783cb07c2546ca8983af07e220ac85a96c5282a25d24e8c9cf13a21e3ca8d49d187a60ebc1f8882b217e42d4b6289752af627924e7c9cb022a52ec1098011041e005cb93810d24aa0b041088e432cc253924e5c1150012005c06a955701ad27161d785d903cd27062f0923a93771a4c4dbd69921a925564b189fc928b25544a283bf137926ce31b897fa85e20aa4b1c3e90f251bb638a86ec92ab0f144a248bb85221b7445d90f4928b0854107833130c20cba492c1492c65229e3018200903b0f4c88147f3a7ea25fa390c5df24751c0e41590bf216a23a2380c5cd07620dac8779166854f4604a20402b928a0df41a98215041e052419b83a9078e00ac78983f3105a1f2c8638925054e2a1c51585910b9e0f348f385ef14e50a9e2ed950d27a20aac4dd89d10b220f348f385ef138900ae10a820f02920cdc1e383a9128a0df41a982fd04b23c4c79c83f3005620ac41687f30f96431c45389251e72083c7898653029218e4321815312aa0a9c9e887210e024502153c6530012083c00b82ab054e24b4a8680d50e422074381882092ab18e432189bb1396432c3a6932d139d2496107892512aa5434a4e93d0928b08541078331078e25124afd8490bba4e0a4a2c01d0f2524cea5b8e4f125b5274721481d879a0f3c40e835713b92486b3883ee92371644a4d48f38b121d0c3b44833875e20ca478c3af1ca123a689d96a521a923662c58a76906717cc2e783ef2ffa20ac41980af217e21840fa861301c2131c097481d87a20f344b348038be616442e686108ddb052486543578422084c1f295ba868317c43c542d98b1a29da084c1092a562512084c15302a2280a00ec643138218e43a48109003a0f841f1801100360b641bc837b033a0d0439f82111f763bc411d895f02f624b21a0c95b13d2248216cc643138218e43a48109003a0f8c1cd8211042a083c19782d906ae5ecc3768803068231947724341868e0d047d448039fbe0d0477846ed8022006c0e2819c86af18e431882110e7e3f7c1a083651de224840e4869923910b6639f83631fbd042600e89c107c20e6c10a820f021226641bc95a906620cbc16c872b06ae286cbd989330b1e277431f86390dca1b6c22d900085b3052438a95cf145504261fb9480803b0b644e083e107c60f2c00e895d12c6259c4af829105e60ecc084895b06ae246c1ac882110261bb21abc37f061f0844107965482130844107823b04323e0a00ec2d913820f84187801d103a26ca00ec30f003a006c4e0801107c606741f0801702120f2c31c86430e92200c108835701ce3a3c74b83471d050d5e47888e911b21cfcbbf430f803a0c3c4e083e10022005c1f1810906ae200e87188f486af270400e830f07960d5c47888e905e65d5440143578c86270431c8749003a0c3c1f08011002e0f8c08480e70e7e3a5a187c9c107c226cc4ec83e113ba18e41088643041e1d2439f8f1d043226441bf9654803b17fc16c89c107c20f2c00e89b313b227741d982f3103a26dc4c8821906ae0c3c40990b5270a277240ec3e113ba276417983cb125a05ec1ac88f3103a4f02479c3e113ba0d6417983b3102a1bb60a88310803b270400e86ed11e6439c50a48f3803600441f1819d0c8618e43a483cb11e624c44f4c73f02f63b6a479c2f32eaa5d4c49246ed803a17fc37688f313f526de04994fa8ddb190c31c914e803b27041e585ff0fca07d41f0863f0c720844376801c930f1b8407a945891e727041e583f729ee23cc4cc836f1f1123ce179975527b226323efc7df26fd0b664e083e107c60f2c108820f130e1e3c16c89b712ba26ec4d989d10be21cfca1693d9119a263440f962d07ee595449242d98e2a261c3c789c107c20f8c1e5839b05b21e0c2e385e511e6282216cc9870c86))))) (q (q (q (ReplayFast.packedGroup 6 0x17f40748ee310cd275e2028403135649c42e385df0bfe208c52688c327a5274653c89ab8bfe26aa059c6b3016527361ff84050e32174c90a950e937b1c54b3b49af8b8e17448d38a5c935326a44b643478f4e0d1a4b3c57d0b36169c4b389a7129526ae2e9887c934f17e420284010e7a26a42a849678b3616844d3886b12ce15f42fc855313532104466942692cf29e42ea8966934f16842cd857d10e6269c2d585530baa29e24d3c5a10b36269c2fe85f914cd269e439857d080a100c2a98a79264a259e2be83ff080a054c289487d87fe10142018719272221f22a9c405080205f42a9434790e6259a121c3470485268e15b8320933f0844102499d8b222eaa4ccc1ef167126562c897e687330f4c14883ad0731264601d801e931b23d42d78f58930722948c189dc8fcf175c3f34975880610143d3496d8b5a16ac4b3c73d0aa10fae1f581e292b70ef48cb49558bc6573c87581491186577c8a546bb8d7601324a6c6e12759227e37e889f21a925161b0836506b62e4249cc5e10f0524c6a7d951a925b00e4b90816c92131c6438e8d4087db0eb41f649058b9a4ebca1648fb8be2184a47ac3dd09a223b637091da91c754cc2c68fc6914b172c3f348338742449a3f9c10305d11d368a184d322711c0e093965c801300245ab470180122eb2322c00914f9190e0048ff88c7f002487c463980122422067c009019d002e004800a8c63002451b4357801228ba17fc009145108560049570842700244ff4211801227e20cdc0090335083e00489d6821300244e6407b8012229203ac0090c8901360048074803f002400f401d857208ca00dc0552519005e02193b8801356cc004401189c204d2004c63f0c7218c410886430012007495583c1146602bcbe486a9120a27a41f189e5247a4234b3089f4801301ec10a82ff002e0134084800906ae2742004ca330012006c107835702d63a8ca608011296e5ff410994d680231e040084357878e00460089124861f52dcc004213875e0fbc41687cb2ffa078c2e781511299042610a8017009a1e5203dc215002e01ea026c04d00f701ec47d89751272042447d89751486084c10794ed2212616c8554109948e290a03dc07b021227941e28a728213290c31f8631041e26f436586b5296e577203dce55002244941e38384809b002400d820f12c6004478991250efa0f1c79c816b1d46042418590cb140a51d4498401785fe0854026807b12c6005c4768093043b139409a401792c628cc1d785e10012005c05780dd01aa53dc04984e306a651cc09980e104365ff41f785ab105642fc85a81f50fe5086e2f0897080f7013410a8357042a083c52183bd00f602bca8687e1118a443c875939f12aa1c5451c837d2c1901ee521820f0e060df44a294f7125a566c47d404d8e9a06a410a870112da0c3c1a9837d142227f417992172e7a1c0c4ba8a3311f626f4049820f042a08441448f131e3e37d410e821b009a4a5c03d8f2b08723cb2381c9fd0c62190cad78a428e031d3417f82150422083cb2a83530e02260c1d7821107de20ac85f8a090e0627c2380c3af0e020d4c4bf83ee8e030df41a98967144a27ec3808a2b12ea23d404988328e9b0bfc31c864311c6256c3a68f3b0e7e289450e83af0b9e1614bc6495ba92200443ca48e38c72190c8a78a1086af28cc00e897511f653dc508837d13fa0bcc04983530bc21394099947301c228f4a00897112d90bfe1e982ff0796241217fc3d91421085610a88e312ea29b210ac999133a256c1ab8991079e0ebc4d189af1466263475b82912cfe267c415882d216a20843e582150b9e17544d589a709c649cc9fa89a8842b083c5198f13131a08540f481e7296e052417f87810ef60cdc4ca49a3933226743b789629333256c1f1890492b729b44ad89991339256e4ad83af07a208441f8882b217e42d4474899121ce268a536d557135e084c1078a6d0039555e4b1899ca557084c10792ab0039432635a84cf0b9a4322a95c2912bb5546ec138e46aa274294bfc54fb9ece609cc3754f98a6e108aa76c963137a23ecaa58a42a9cb17341fa54c389b660d29e4c5cd27924f0aa5dc73d1e7552e6a8788b9216a50faa4ec4f30b2a15daa40c3e52e8d08a611495468d4f461435353978bce1e0a938c59b24e14a1639e93f50b124e5a81bc06b233111fe23f932f250a40da07cc051013a03e2a2cc03b2471514e057812aa85f0c6438553db8ef649f29ecc63b0d994f0603193c12d4d4cce0369332a78b09c43d453c1821a07e4bed48af8b9a1c6c45791668947137c25153b9864e4c8a94bc025252d15ee012857aa71f001c00181a2a713161c8ec5385812a077a9c1c35520f53b062e783d10be6164430882b5111a1f2c7608d33875e34ca760c1ad213138ae76081ab1c554c6e2fb980ca3cf0f74a2951e58b324c6a488c5d5122143fe0ac90fea2830d64c09510b806653b2531c59514c5440e302910a9233177448c47278bce1c9a103c655040d293e32c925893cf0e8c4f34495892a293a355c65d0d5543be35f955a855f0ecc15750e386b65b3219dc2d306753e26b3295a69f070f549ed4f7b87665bd27abc5f7271d3c761d097d89de30f54bc04ee586ca4e22116c65704593b6e99f82c49d2f136c9dc8e6fa852222a728c4f70a6934ce8f2861098cb39bc4454a878792) (ReplayFast.packedGroup 6 0x6543ce487d87a6255c4bd475581660f4c1d88405080621443d3882b1172232c1f787750eaa50e243ac3d3080a100c2fb88738f4e27f2288c51101660f4c1d8837521c1144605983d30a220dd49799799221a176cc338a5114f21aa405795b68a2302cc28885db2aee10142019523105621442fd8a608a23176c059837507a60ec483d86ed124112162a988df0c061214399890a890b176c05984050806543c45c88510bf6241a059c5110f1e121443a891707fe100c43984c709be02cc48048738a2221cc3c7848510ea245c3018733121627ec2c0858f121e54fc46d487590e6180c28884e50e6621d443e85fb0bee2984533858f2a7e250243ec51110e61e3c81a80e10c061c5c43a857d13d2139449383bd10f9249e201896690eb21cc301851109ca1ccc38b903501c260bc0ba878f080621d42cd89e9124e259e4fb8a7514ba1b844b2c3dd127b132c9d649278a2221cc3c7982f02ea180c38b84e50e6621d449385fb13f62982493c3bd0a22139443986030b3627a43c7887d8e6621f4202840310a227e445c946090eb21f4202840310ea27ec4f58a61123b4ecc2fd939290eb1014200840310e921f62ed85d514fd21ce2a988731312176c288848511be13941ff840510fa25ec38c939b13f622fc2be858f10da247428b8095029205640f0837b12c921ce3c78511890a23f4272855312de180c3998a3b26f6278c20284030baa144452285e124e228fc2fb93932c61144624288fd09ca154c4b786030e6628ec2ea83ff080a21cc49d85a7012a1c649cd88bf10da145c0a4851103b216044934873890a23f4272855312de180c3998a3b02a617541ff84050b1e4e6c9098512899b1f2cb354485927a154c4b384cd10e62624c17860302ea1ccc53f85d5090a154c4c48603080a100420185df13d249c42be8875950a17dc43a931a890b259c49e84cd10e6154c52e84d9090921ce1de89bf0c0621cc50089e913e217ec4e38a48940315f44fdc5db07fe10149cd8719242921ce4df86030e6660bc0ba85db10e6271c52648738e6610042ef89e924e215f453c931b0bee25d443949bf8bb6154c202840310fa25ec9cd88b910a217ec4bb487d8aa61014201873324e617ac4c0897710461cf4468912e899b259c5228a350bf624f41ff84050806176c428885310fa28c426689be90fb176c2a9896f0c06177c31187330afa21f451d49f58bf6100420186d92e09271e1ff840309b202ca4b3c78f12ce28d24dfc0bb090d269e39590ca92cf1e3c20084030bf61b6426984bd0f66233c44c8a12927b154c26384df090a1e3c2008403146228d42fd86d913f612f2242c3ff0802100c49e8a451462121451a493d880a1004201893d12ce29742fd86d9097a176c9a8496787fe10042018967206a03842ec80bb090e214c42d85fb097d259e1ff840108062624242c5d70d661b642fd84851cfa12f249ec3ff080629d40598a48924f065451f486787fe100cafc85d92701154e433878f0aa6249c47e89a7146227d44b38a350db2434c85e9275119603840ba87cb127a24ec04a941b025a07644df80af02920ee40f1493d90ce1e3c49389f50bc20c049388a3e924f249c2a989f510ce269c2f0896724e229244838a672836509ca8989c68ab31014200873d0ab1249e2a989f510ce17849388927121e3c4447b492790ce17844fa92710db2434c46988352ff2100c20085ff119e1ecc26280e1134e259caac88d3106a23443f583df127a506ca9189268aa70f7c201855301d227fe36c84d32759154e4ff89f510ce1e3c2ff85e1146a49c45338553261a509c4a08a01119657ec4ba85d514c127fe4d38111149127d6433878f134e17fc26f84e5149204444d449d18db24eb249ec93d2a3a29424d3c9d10c02219c3c789a708f217fc2f0896712ba26a24e8c9f50bfe299ca1389d1119527d62ff8401080627fa4d4c4010806241c47e89f513525b124ffc4cb21a626a636c93b6934f045423c85ff0802100c4fa89a9134e12fc4fdc85d13a317644ba49a790ce269c1ef960693530f7c43380e90f1e581c51a49a78f1e28d20f8c0e903e1219e43389a9134e154c54249a7935227444d38a7493a326a453a89d10b8e49c24d4c5ff13f5154e20085891352154a4fdc9fb10cd27f646593f493f7259c20284030bb621443d387d70fca597caeb83ff080206bc0d58f511eba10ec6fe4553880a100c2fc85890f4e21cc2a949ab8bae1acc86d49578e32586a4a3c94b0b02251a433c86712ae17fc20284030bb621443d388b9119626ac87549f9949a0ef44f849f593ea132c269890093eb292426c890693e3101420185d310a258ea4f4c5df234d26be04a81d893571d4ca9a495790ce255c53a89ab07be180454289a7284e23443f59567122e02544d789e581c204ca4d7d427119e1ecc2fe840108061b6426249ab93562a144d387330b0229fa4d5c967135629fc4d789d0935749cc4d3c4e50222245a433c9a710ce2a144b389aa93a317f4202840313a1275e9c99142935718041ff84011eba3d4421a8a750c463d8c2ef84cb14b9219e4d389ab0bfe275c26384df09ca176c20284030b6e219c3f087b313ca2924b35890693cb100420186d90979275e202840324e6299c2ed89d19046234486949ab93a2275c26384df09ca26ac202840108062934530890b0bae)) (q (ReplayFast.packedGroup 6 0x10163e78b0e880702cc38d805126ce443cae788c3026e055c850818d2a1a3e743e844018836525a1a3c0e12925062646e924a8167101420180b32952232c0c487e521aa17c42e7888d0c2644ec25a942d142d06261a381890166101420194a911961004a9f942d12d1100605985cf080a100ca54888d11965104a168a1e868f0d1c0598405080652a44658934868f02cc2f885cf080a100c2c892f6831302cc2f885cf080a100c97b8189068e164449d418983120d1c05985f10b9e101420194a9111a184c3f288cb12de435489d84b514690d1e05985f10b9e101420194a925ee20b446583af07a65fb43ad83ee831302cc2f885cf080a100ca54888d25ee15f40c487e1105a0d1c20083f511fa23dc1d783d307de42642a9835d06a6052448788e5032a571a200c0b3080a100ca54882d146a0ffe1d79680868f0d1c05985f10b9e101420194a9111a184c26388df07fe277c081955887ff02cc2e788df0aa60ffc4f1809f147d0ffe05985cf07b2101420185f125ee15f40c487e1295220b41d783ef21320d4c0a4906e868f02cc2f885cf080a100ca54888d0c26131c0c487e1105a28d450b83af07a60fbcbe5835d015e51ec4d241898166173c20284030be216da059c0b312ae02cc51380b3031229041b0873f21ca50e20c4c0b307fe29ec2898347129e0624a9f859910d226142ff84010b8e176c54491e5141612144f99421119a207c28b8559135a024c0ef8a2702ea1cfc876455981660ffc53d84010bb62a241a3894f031254fc4c285ff090a27cc2e391e514165d845134517816612144f983ff14f610042ed8a890b8e06241a3894f23ca282ca9f89850bfe0dfc51397611359121605984010bb62a242ec8a5707fe29ec1e18347129e0624a9f89850bfe48c4a368353135a289c34989bd27f910060598a27080610141a3894f031254fc4338984831306240598517150106260598a810a260d1c4a783ff14f6176452b8a2707b221f42ac857d02ea06244c28095082e13841f181fd01fe525a1a3c513016610142018a6f0bf6100452b85d90b6e1fb41a38a8112aa2614b158a26868f02cc2008a570bb216241a34401816629bc200848515021cf42c4912f068e21dc4b6448581660ffc53d85e3090a0524ae24485816629bc2fd83ff14f621d45448485076a0ee4505890713a521d620284031241121643480b314de21d42428a8890eb02cc53786d910d217ec1ff8a7b0802100c8a188cf11a21ecc25e84c72142178c48b48698a2602cc1ef83dd130a027c4f9451381660ffc53d89130a26176452b8869129e07bc50583b502a20dc453789f510ea1b6442e87b307262054467831110fe1c54b3b8a8090d302cc4348a812a7e26141ef897690d302cc39e8a6f13ea217c89745178aa6289a289c0b30a2625d442e89f514dd144e059895687ff02cc28b894f02a617541ff8405128221a42c7851292ab02cc20084031342027c0708a6f13e617ec3708954928302cc202840312cd145e2ea85170166101420183e3130a289c433c5ff0e7e208c79345178166145c8568a0a8a2f1754059871d02b2145c4338869130a2504a9f8a8093830ebc0c485f9261126fe1e897fc93530f3cb03451787fe10140ac8516934f05441b8910090cf0ffc202886726a50816302819b040926261d59830894b105c2708e2d094924d6a16893493030a4486c497b8f66233c9d94977816621d4537496790a2255e2fd8a6e92ab25d442e84c49297133c306487d8bee1014200887c928f03fc07d801e854f17341539166869f08ec1a7487d87b21d1443e4941880a100c2fb8850924f138c91d4347880a100420185f7068d219e202840310cd2486b2f85db25b912162ed8484923b138c93946eda18e1f2cb2f86ed21d52456300949c9217083c00f84210a69241e395911691bf1014201891c91b71c747b948678bfe21423cfc74b1e751e7626584bc8aa7101420185f727264e2a242c40508061212288c149134d12162fd89d68167121427280b307d21c8428886030e661e7453c85530bc225c491d894b0afa242a2a9c0b307d2121427287210f3a14442a98a668f3b02cc1f48793090a139428886030e6602cc1f487210bc225c43ce88da8e4339ac93845598bee4fd443b85588aa7121430187170166100420183d30bf6154c4fb93b30dc2233446788d3103e1ecc41a84c501c23e7c0ba8a2d0e7e0d843cf834c8aa717ec24286030e2e176c4ba88cb276622644ef4485890a137c05983e90aa6241c2fd89a88aa7121426f84c70166154c4338a488aa702cc1e98874890b1214288c0b3075e154c2884485922a12142a988df122a27043904917882e5714b3b81490ef658140f147218166245424289170e42297248bd5f90f9620b431b8a2c91b70f4c46d48df91be270448b4915816615f42cd85a10b4e0f4c46d8a791296242e1ff84050baa054c48a95b492031d2c99648db880a100446d487dad0a4fd2242c0b3080a1004242857d0b3616841e9887d14f2236e39e93f50bee5a1243ec0b30afa273243ad14310be27d2288d0a912ed121628884848f3b16244a34755882e255438a88111c5a1aa4c2c91f48a2314442ee923b0eaa02cc2a989810bb621d23aad2730a23176c28880b307a6154c43a87550bf621f43ce8a792f320d8450f479d816629844a094352f32) (q (ReplayFast.packedGroup 6 0x1014aea9855143a570c4a18807248e168cc248d791b5a131c8ae480793fa1b4487588b9216a201c05d89ad13c63a02403c8071a35287662f89ad191127361de8a1d2c7e273250ecc05249230da50bd13521a5284e8a497689423168c210853894170ef42ed86b32b7e5182504c5a3309128162db8d6e94031b4479c89fd8e361c646ae48e5879e23924fdc5cd0c2646048f549f98f9642ca4fbc73f198527d6349836f0ed924364868c0501d630fa4f9c3bb10f9278e39f98408fcf1cfc6bc44cd8fce133444649a5817602e466c47b78be61edcabd499589b6582a3e2c6b30d6a336207cc80301f21f141e997c7105642d44ca496d92da2fca129c5fb223503e63e283d304a6278c3e283b107e220b43e595b5134a03e24f8d6c5187d27ae0a3801e93c71f1420283d32f8e581c4158a591b5903e68548dba816702cc07c415b8166056a4efc0b32ddd1e9605987a4800302cc00047ab81661eaa313c0b30c4d1e8605987a0938f3cec4abc73f1b01253e20f8538912703840ba8f9e900f43746bc47c584a610144a78baf0f8a255c5bb80b921ea22e446090b5100e224c1ca8995a2862efa4abc9572dbe2d324abc29507820f8481a982f020e550c1d347c5929e10141298baf17121f144ca895716992656301926f178a4e6c45c90b521ba2e8a3e2cb89080a2edc2ed86b309b21f145a6903501c226b23e2c0bb0f89253e4a7899492db0ac4670494f84a625b44a789c7080a552c4ef897717e5277eb6f83c1227e232c4e9cc3f1132308a4e3c603080a137c4f4926f138e60bc81a810707c2552c26989d3253e3a9a4e9c15102a635744c28ce6938f55dc6dd4977822225da4a7c96d080a094c4e9810f0dd2250c4d2894f2aee3112498c9311ecd25b6202825313be278c4e396df07be25b4b01897693c70f8481a982f020e5b24aa5936719b226146a749df880a094c4e6963f138e274e30183e3305e4b44aba49cdad92346a4e3d6c9186d26f60a881531ab926b636d86b309b2478c37d8391071a433a4cac253080a26546cb95771b42269626f85a10ea926562ed966b01761acc3ee88572abe366a4b4c44b0a65253e745890d81ce03a4691411fa276378c08f47c788ba1a1c96747c581ce04843e287c7217e21549ce95d284a7094c4a748e5879a341a36fc6df0f0a19cc25e425384a6101447285cd12d224345d7496984a623944b48404930b57440d149698b9a136c4c28969112e20d481587d11b01261626d85cd1b361b64c2e8d6e921b17c448648e584a610145e688e51b5125ee2db8d8c84a7094c4a7c94f1b99259e4bd9568929f10145e581ef26ce358a47ac5ef177d094e47a8967080a094c4a74979877643224a7cbbf291653949bc8b7684a723d44b38253129e10124b6d54f2cd633624a7c5cd07c625b426889790be216441e0894e92db26144ca83c112d926564bc948b26ce32d24c2c3bf130a0a54b5783210586616c16049858b9a25e4a4596192936330a4bccce10be225ba4bbd54b19c123d64b3840512ee2e244b385cd11ea10124bbc4db0b9a1644a4d893f1a0d23d647a8bbe92d3173447d4967979a173c2c8949b1b1d2506268898c900716dc6c74253880a25044018bcb1b4e312c0f78d6307a2094c41590bf2ace3702401c97712ce17344a0840512d25e545df8967080a25044b4897712f2200a3f6c5cd0fd925e644b88352f8d25de202894112ce25a42f885cd175e136c309888b217e58ac6b749698be21734617890d87620f4c4864967989a25044b348e589b623924b3cda9179a0ebc4bc8d8e928310144a089671b9a312cb6f8dcd19da07bcb638d6292cf259c697494fa27e482a4a0c405129e25a44a08bcd0be65b7c5bb9489072e566c287948d098e1c543548bb70afa2044ab04975aac216a4798494187c2250414a85f30b9e46e42c89526928317cc4a0896f8b2252324b6d13f1495255689f888c929f10144b48955179a253c5c44955880a25a44aa89691a62439c6e14969969a31342e685912936308a4b3cc4b21ce37024abd63f171125564aa90bf1116200a4aad57b2c56341a4a7d673111653945df49418f9e330a49dc73f184524d62c7871926d64e6a490d46b049e01a48fc48b38d260c4c1b788b2922f42d4b0b491387ca3ad4100818f0421243e37084c9276923f62fe86dd01ea47c48da93d682ab05548d14405880a17ec5944875af1e230a202c875166a10143c78b1b075e2c3c59486d906c2446a47bc3d3214e5082202cb37080a2c6c2a98b0e880b2cdc43a8b35121e2ca41e0840515e244fc46588fc880b2ca42028ab70c060ef49d988cb218e43aca30871911ee2c82487cb3715be43d445c90b5165223f644c8b0e91ef49bc59748e586ea2652434c14110d1237e1e983ad214e4eca43ed39f2302236243ac5cf16521b64267985d161d21a603481a290cf1b84bee47ed877a5fa23e8c4cf0db25f723dfc4cf306915663e590c70ab110162028af121ce2ca22acc0b3077a176cb2f81e928c204dc01387be8aa70ec4289d387214a60c2201d5d7080644ea202c40516020ed42898559166a154c3c78b368aa75b7c2a945b78e96599a2acc5cf28462ca2289c5131635154e56f90f5117242d48698b288a2f58a4a9d4405880a2c6c1d78513a1522ca2202d6af06f6101454f44858bb20f7c50d952d2f95) (ReplayFast.packedGroup 6 0x15cc23484251e6259e453e84d103e148fe91f84db27b63d8c7b5875d1ec922c61e0860511614a362bc84f9227922c64d0820103326114048827d14e6066c05082c08977598478f8f371e5a3a1425d88b0a49345e4a2c82c2a34f039c8d35247802a001cb9c8204a4835ba41634fb19fae3ffc1318fb0a47b0e9c880974f0aed3ef6b90819c9c1f0784976846284cf3c5c1338e2904ba3ef2133c2671c1d485e01b97faa42b3c5c90a826904b63f1290ad02704be3ef2909c25124170f8c30282010c6202a42af51f1852a0f049f89178834b06946ec8df7037637f28f2c9a130213c967a18dfd04c23c927a0c62925d53c8e7a08dfb04c23c8a8f1ce1b036a37928ebc631021d46d61f08295078245e489398530d91469e0748d26a347184c44687cb03c9465e52b81dea3034d7c162515d844a56ac8844257a326095c2bc514b87c20f0492588d72296453e8a49147116e489a8a5c3e1052a4bfc925800f143944e649f8bd0a24f0b1c33182c0a24b5c9435f5101ae5a0e9a87cc4f92e5a202c02650ed967e2e141588b829033206444b50e5899e24fa0b9c3bd02e5438626a893e82e7232c0b988d082ff18440bf888a85b30b648c1953298cb319484d50cf8bca4792745d0cf1d1630aa867c0e901d62ff2864c45d006e1192859c5bb2aa5429e0b396a2a1331f4c8fe4b2996522bc2846c6870cf61192815c1612d413fe6279857300d649e27cec3af1f393f1ea168d7e9f3b60c46804f678bce0bfa793cf272da112fe2f7846b099212fa7a8c1492d453c9e3e5888d11b10ff62e785ef017611acb3683fd04453b8e3e5882d2e3921d69cd858b10e93adeb3b98612d452636608898d17f13a2e0738d0e9d03034c5444e7d8be25e7272ac29529013916107853695132a24065801e9c5b53cc54e815115fd378e26784d51639371e232845f0cb6108a6d4c299058d369e59684c9164936961c289451e85352616382c5007e2722676c0e701d23482639c945070a3d025e2c6a1175f02a423b4945978a25145d74c4b8b1634425e2c94506ea0dac5c74baf973a0dc469a4bad9b4a352438c8d4496af0d946394b378b222a2a59ac59115312cbe17d863525312ca62c58b2721ce2bba590c6d927ad2c6e57a8b0fa1ce2cb2580c5bb26412bc62c58ab48d8b162c2c88a9c8d7f1b1435f804c95132a2400f4adf8e321452540c78b15021b84a168cfe956f0f4c54fc3dd3011267e1f2899e8f9b18543e681249513272487b4a85802a13ec9b24a81a85a35aa52bc19714ad29fe6018941187929f62c8858b177929ee0888d9294f311dc31d86330e9129d63e88c1094e70e8cb3289c8840718141f28203040206641084a6f89a2135c6c94a6d8e7e3e0a533d27f1fb929862678ab294bb133c9e44a578322007a528c88f06de1a4c9b44a4d8e3a292ea16873f06b64e62523c59f148d29264e483a6948f007c3809478948b17bc26494509487132458b4a2b85820b1432b935c9453259c5d54a0f88d62c2a502c067003d25ee39f9241285922964e380f90f1e25ec45284050e963cec4fb84db145122964e380f90f1e25ec4e38a0f01f22294a318295078651b4b95878f080a139c50248a5941e0a544e3912d07c203e43c783c3080a136c45295630d8e55b2507c9c701f21e3c2028a0f22d634ba507c74b0b9e3cec4ac89e2914b2294363911f015e28ac2e788fb1116223485a87cb100e283a4cad1d7302922964ca88a51116290c85a942d1af1290e445888d216a1f2c4ee8a0e9483240c9f28334947f089488482c50ef656aa51ec62d27b128ee36c8bbe947355846e38bca9457136c5154a37aac23d8a502c9951e5d271e50283af21521d2c4e34a3586ea28ceac395b49463137c20b85a108bd28be38e876c8bfb0f4cb0342b181d217f415886d92eb921a643482e4923f0ebc48f4a2da1de0132507d42d1a79229645286150b222eda19cc4db141d063634986ff2dfe1d9a000c18d06720002515c4d31b8105562c7815494070f4c5014a298be25222386c70d028613fa513c0691309289636186bd009918de7228636943f1cfc6b74a1da2920bea500d4151add25de179835b2e79253e39f8c78880f17c420348dbadd64b8c972867f125103e607c8802900f0ed40f447c58b16236a07cc94f0f26201c1f0879101f210143e290ad1402168c50e837f143a25dc88788c321425bccb2f497792ee305250ec97717e62f7c3b98c14942318b496d490d80ba069a3e2c7c5129e1e4c40383e10f2203e41e0829528c651b448680d31402168cb559149228e1cc411a82c3093612844af490d878244b4a3683e128c60a548bc82c10d8a0ae49f787a90e16284450047c5880a1f143c9880707c21e4407c83c1052a518c896946d121a28042d18a1d26564bfc0509239041e5f4250ec295078245e416086630f52584c29c49cda65648da4a7c0f90f2227344a749a58d5257924a7c405129e1f1606d86cf134a1f1472f494f81f21e443c9880707820a54a319855121a60bc89681c707c2180caf69035020a084c4a78a00921b4d6caf54807900e101408786e9121a250c74a480781f21e4440389cd8c0626b62d389e8900f101440389cd09b2346cb1f8c36900f1e4c1f180f92e52176c2028807134a1b3c3e28f7d13c650c43f348078f221e4c1f180f92e5240d40708603077a)))) (q (q (ReplayFast.packedGroup 6 0x3b6c33a811f3022179c2e780d324262682069c5f101a53b6e13992ba957f17c42e780d38c2219049c840cb84e6047c55f80cb01a6165c3048791023e60441e097d30cea1c9c92696a30d32537476d80390e724542065c11f04e62afc36280cb01a74afc9d340cb823e604430497d31e6249fc2278f2f1bc6493425385cf01a6032c8eb90eea52f4a5c94f4abf957e2a34965c3dd0db61644c31529fa53e026a4fcd3e913f143862e590e0a1df047cc0889a1273929fe36d8e7294935d3c524427384e6604453f83c121dd29fe9b5981104e60fdc087981106f20dfc30282010332094453f935d0d8e1b449c050ef87f60f8c0874273a6d660441e0860921de4e9c13b827307f60e8c92682c2a1df4dacc08811f078218249d389a10b9e17c437490ef249a1e4488b93af1652184444687cb25960fec98383a1074602bcb0481e5029238b42cf81e0a5970dfc1bc82711c5a4b2c16253af882e26329d3d811023e26842e7939d8dd259849c85381823e59dc716816f2701287650e86e69b5301345128da8a7232aa4a118aeca7034884758536b823e19d630484e71bc63cba121c67504854da616082c3014a1dfc2e2535f8cfe11829aed6772d460ca40b55353883611829a8d257294d4b7696e8578a65b454434c532593920b0297dc65f066d125e1bf84969d2750b45d04e8f8b2e15ca746ce8d1d26097c7474a1d853256c225dc37f0515047e3049811023e12ec50e8bdb2a7e4bec4948065246e49348bc52fb8c12604408f84bb143a2f6ca31953f052a0f043c8924d222e5cac8bc82c30cce5cbc0658a57229248dc39a80670b3244f42bc4bdba496235c3429463052a0f043c89147249a452488b972b22f20b0c39a972f06fe091c06592fb0b32083c52b81dc943b604408f84bb28c654fc1f0829507821824a3693252ee248648f896ab143a2f6a992c3c128da492c46b86852c72139c9a744bb8976604408f8609249a45e4069912d04064c6e9269179052a0f84b5580d307820b0c3c891472ac608d413888d724324c84ba344bbb022047c304931b225a0f8414a83c10f22139cba384bb2ee2486499083212d1d4c861f0829507820e1c17d914912525aacba5531b823e156ec0889a1020a080c30283e104020a541e086090f22139cba392491d021b0c27985672e5a156cb3a93a708bd4bde0038227165d492614a83c124913a063bf86bd26c92f6e1f082952e8e1e42544c29504065cbc06992eb070d1f3603191aa8977492c28f934e85071c74624411fb0221f34a9f810f0b3e12ec08f860909ce1e4414191171d024aec90397d3006a4c8c0419319151129ce0758bda8f9b047cc0883c10f9a043cb9c82510c0a0f8cae1889514e60fec975c32105814a06bb692068f9b60444d084bb0c12139c263811f0dd21e441419281257655ac2be97730c2a02bc44587cd216a004c0398f3725471b645c2528185061b1c1e0927f25460fec1d192812e554a8e141927f070e4a06a6e8f3114fa0444b3c527f88ae1154be942838b9e0a0a740c5e7222e1b1c2cf843f08964a9caf392a30af212ac0c88e8096c32d9c9cd8b60a417526c63b505189e641428d2c5912f2d468e0d88f02a32f195cb6c5151885a19ec2bc51398b724a02876c26d26521192141c4db05053b6e3638edb222d318e232845f0cb6483a4c9d27f1e7522c6054947e912b0f8ca9f838707f51ede3169150892f0decb73428385061edc89c448fa936340a141cc5d234a2f420f8c36506e2318a08fd811078207c41fd83e3021e0e8c1d082590c121e4437496091162131c273972f0d8e445c2f390ef058e0b0c05780cb091e125c141806f0132021422b844104e62a24b4185eb112a047cb51814923450a0e3048791131a0a0c2cf9196931b165c9054283898e0a0c2be86151116223485a87cb131922c6374810f269e02644c986c705861aac45849938dd2264c7b486db0db243b467b8c011386340a96ec4f90e914b6e34392aca5570a5c0564d498bca13cca53853302761dec6a4529f806e00cc29a529780ba01849f0520b80ea10b434a84628933089452041f183e2165c24c4a7f878218144d096650402066412889c90c7112660f8857d0976131c30a888d0f96222c85a98110c120fdc1bc84e70932263653f96d1002633dc869898c94ff3f1c8698a7e89330f0430289a12cca08040cc95c304a227249058499058d264e26b84d1176a30cc3e78d7484af264c29b41f1b0220fdc1bc837f0c1207c427984bb09ce5a8412b810f04a2181439c820084af1824c0883c106fe07c425d84f309ce5a840a49677098e0fdc1bc89a104ae021422091a90af215d4c2585c10bd65d1405791a38b9e468a12bc4f32d4259dc9a3977301a61ce40b583a71016003c15b82570f220a2491fc69500e93ef63e9932b1f7922c626d924e8977136c79741f18976043c25d81f130220fdc1bc83c10c12181427395752b860a5c0549101058e12642e244bb83e2131cc08837906fe09644d0828304ee110437484ba823f59e453e80e9023d0a0e2e78f312ee659e405785f30f6e184c445888d217e1f2c0f481e5071a0ed40f981af16f907c6c0883f71162043cc0883f706fe0de445886090f2205bc12c83c1269e021413b8091050609f4374923f222e2a242f386c72df60b0c1d2946f02ea12ec27d856d0b8a) (q (ReplayFast.packedGroup 6 0x222c85a89d32a9253bc86a5469a71651a2a5bc1032c4a4782a4ec74b297547a61ef91e8a903341c9d98d80a8d358c45fd510f8e7a5c7a59ad0a9176925fe415967e8c1f1b6493a44b592fe60c205ec4b5017a17c430780cb15322dc44fdc4db2911183e25a860f013e173c05e8b4728462ed225ac60f096a02f459a85cf0be2136c04f80cb291227ea59ac0bd0c1e12d404f8b350b9e5f1225ac0bd221e4f343e784b51ae9443e05e910f0b9e51a2887c3df0b22185444590b50f9e450c6ba4403a21e22e485f8402896b173c1ef8591250212d4a415469923630724cdc99b0c2927ee76d8cbc91f758a46f148a197562dcc1cac6b7072914762748850817b02f419588a1017a1472450c0bd0b9623ec450499d8be2145a47dc5cb1339228606585f10c26222c85a8ad511322b6a05ec0bd0c0a1c5c3074395875a5e1c1ca82b28253025c09a40bda8d223ec05e8b450b961f445a440bda8d223ec09480cb15162cf405e86b7114104a647d94690c1e27ec09488fb28d22cf435b80c311432d2426a85f10b961b64a4f885310aa42d444688a1225e18343ab86f682530a541e184d50be20f842e594810c1a15f4b3c912d09e61794a4e917905861e0cab782711252235c5a1925102521cfc7fe549d8bca1dec29b85332e8e107c4415481911642d4a168b42a8631b645a449fb8c1e23eca348b510be250c42e5861313f62234c198b3ca8f744b41e0829525d6449c8bc9181070e1b24138869b125151a626a88fb0b9617cc309888b216a434c7494b37890a2e82538c7510ef63daa47dd46914e2032c47d80db0176390a47dc8fb14e2172c59b97d691f723ec26b8a710a3b032c30480db0a3923ee44687cb111642d453880cb21a623ea474d0b5217e575c47481752bd14ebec0293aea8f3030c553546b81fa040400f4a7194e26042a34c5f12a755166470836d24cd50e6a118cde96bb526c6104a7196ba183c53885cb0be250e48f985912936145c5f451f38be20f842e583c1052a1644a4d953723e6302aa1cc5cb2872309a538ca710c1d47ceb5790fbaba2558c36190fb2afa042408093de94e317cc1f085cb14e2222c44690bf23721f2c8f982952a82508c65f544da84632c2538c5f30b9629c25aec76f274d25e6098813300620372404c6dd12f112261dc80c30d6e13542448809289920a61ea9468869f443c39f8b93077e42bc1fd8b5d06a60d3a244c5cb10c220a4244543989aa3b6aa1ac4c9080d50c62648b48a803132454f47858be21de43c242b3aa82030c15953f187ba56b29f4d57719ad4f968c187408c4f213431353d99866250455853cd899e30ca307c60f279a2e0c68b84cf302a222c85a942d1a014f362e783dd279a1b848ed928128094f361ee8bb527931b6c94053b78b22162c5ba53af880e2fa29d3c6090f21123ea11848e8d4b1a9423b539d9bea4dae75181ab1d994d7635986b716f52fde35986b717ed48760b08169003d1896312921c8c1f135430748fbaa822b6a307c60f26ba164437485cb26d63cda307c60f1342038447d859127391a9635283a6a73b1ba42e58f370db21b6c24748fb8b964e7444588faa73b42d442d8e930bde2c829aec5cb26b94e462f78de2a7031b64600536b927e1b64247535d927e2cfc99dd4231709284e5378a12a5ef000c97b490f87ba243a4bdc3d912f527061eb89c0894b178c2524a7784ba29da00ec6630039378e2e59626934f0ed44d3432b89b6378a0f8c37703e10c6e195831a8f7f17bc3df5321875a42a2480c53f1201128e20b84a2a637032c452470380b61c0a984c2772ad54bae896829507c20f0497544af8bf612ba94fc3d1261112de2bf84b691e70d94479527f819a04d2699c5cf1a65183e307804724fd23b61af88ec8c1f501430752818b22476293fc60f24f3133c26a8d92a4db1accbab44ef89de1e9a909d5411995475e8738bb4a1bf04dc0594f9d8bde300214bc297053211da540c693190126762f897b08fbf0a443ef486781862b5a307c60f1502219c68b85ef0b9e184c44b88351f39219e4ce8bb50b9e219a540c5cb0c1e437c49f8b850be22a0430950df8c1e172c2f7962714b2222a540c3752fc926761e7859106ea185444b83af21bd23b61d796ce8c1f23b43078d0d1b2617bc2e791d68c1f172c476899d1a1e16442f7860f111642d454051d78b222a7a4cec8ed0b22172c4ce85ef153d23b65d58b811752172c1ee88eca3631aa437b50efa3624f5a3efc3b905e61f7a54fc3dd0dc21de43c54a818be22a7c5404edb8b22101a5edd42d16d92ca636d8aec933b35ac4ce949a94872c7435c8ada9427290c58a429f88ea0a7a2adc72b0a7506261da926c8197062406598110c124daca31953f249a2f6c90c83e1052a0f048bc8a132d550626c0880cb07c20f0430481892d5e0de42ad931b052a0c8416089cd27990be62cb92788313604406586091652062498d912c83132ca4c0880cb07c20a541e0912d074e4c8400a800705f2486406b818896536044065855b22592a268a48bc5267623722add81101960f841e08a890ab52afea4d8a9493f3431c4fc46758dc22bf2139d2812fa5047e3ac908081976044065953f04e6043c08f85990b9e4aec877411f823e6044065953f16522afa069c0370845032e13980cb01a6165c95d40d38c12032c3c8811f0d8a) (ReplayFast.packedGroup 6 0x1a64907867b0cfa3cec0d0893109964b0a498ced31eb63da42a78a3a80ef045404b8133026a421c057874b03422cdc79d84cb1bf631cc7698f5b044a5a6c03b48e189ca1c849bd85e1179218642d08295171a2eec498877b07123cf42228133026a04048ca80af019a53ac54497d32fd60f2c5ad88e114353cf614a8b8d12621184045808115121d2c79e8f4d01fa0b7c740801f0d1a13f45124f4d826202bc59b84cb08153cf61718f3d02612a2614a83c92e8e2a248cf80fd1d02051400f4a89a2922a242e2814509fd24c64988f3d815e3cbc2658b369777025c5dd84609793139414a85e117920e245e78b8d19063a763bd888899070f243c194dd2bd52f3e3e391c89793025c2328bbba9660a2cac183848a430a54aa3911f007609d45dd42c987921e0c2908a5f267a0b22290c41f29ba148499191ed05890c7618e95ea977748e41724b3796922cdc5d54bb387921b0c32c8782971b0f24b3a8a5f224d08a61e486c304512dc60d0819d0c022a125b3c22516b30e14444484596b62d641b08f4c8af7096414a83c9223e0b04884877b0d5609fc4a28da5108a3d2c79e857b1bed2cd61c289451e51294e5298e9d0a163b9c2a38fe696433a8c2858f30942f132c26c8a9a92cb119c33e845e924723841b792668a972e041e98b812c0e2a421aec7d9138907960f28790842f030caa087dd10ae50f45e041e586ba079410b86cf0a962dc435a8f348a970d740f282170d9e248c359854a92471acc9e9850f2bba030445c88c3217e42d4850965f12462da49d98b729247248c08a82cd26f62cf44a9d5d72276434c86f454b81b6393c05d80c3151d085e0f282170a9645ac5c1454b878244fc5da88cb11322e7a10bc1e5042e152c4a996c927a622e485a90dd1529254eb648a908baf1b6c951454b83ca1accaee80af28f50d3e9e282c2842f079410b854b1706475c5a383e3305e2ed40ba93b311962334863881f069e2e7a2a5d37b2dbe2d1a10bc1e5042e152c2eb492b88d624f22ebd3d3117242d442d85d7276643745d045d7967e40d45c280e10bf62c822a5c1e5042e04542ff86b3077a4f4caee977d1172230c060892b217e42d485095d72276434c86f965e842f1acc1e083e1052a4dec89683532dbe0ef49e995dd117e02bc40b917925d60b045a0821705721c6c8a241e597760794367935d1e6907965dd81e51546152c5a8903501c213645e198250bf611ac9d6838d1c71152e5dd8a17154507965dd81e516a24dec81a8bc3304a2e34070851f88d625920f2cbbb0bae2eec4a981e48a0f147c92541e587c20a548dc88530fae0f0491885ff177617645e1982508d6434c85e92751196233c07087a70f66492c8da84bd228e4524057854b27be07944038487179a0b0c5cd840f0a0e0c9c48c8bc8942f0ac45e1495389962f0a47bd181074a4bea2fec6910855175e5c688fd1785056e09b815a8aa72dc49908bb4890b05d448a435d86ba2eec5d483b116690d761ae8485176617f45514485890a285a1aec35d0aa62ecc5e783af26f62e3447b85fb1785154e1ae93d3118a20d42a98b9d174a47349bd8b7e8aa74f4c45c90b511322eac9e988c5106a22e485a88990aa61accaee80af0a1e0fcc8e685d716f2320c8b88b8a8baf4dec5c24553975626248e68b9926f62df21aec55312a60d741ef85d71766581c55145d78bae5b2454a45d78bae285eb648a9686bb0d744a9cb4516a2121635983d309090d7650b835d173a2e9c35983df090b176486d435d822a49b45d989530bfe0ebc24288f7015e030c0608b8d16f60a548848b6706ba42a494f96e3030602ca936c5d71756434c89a93d2942f0f7c50b8ba1173a2e9c5c7971321a5285e2ff8a1717662e6cc1283af06aa446a50bc5d717222eac50b97188baf175c1d892d324d9154e5dd8ba9173e2d1c2ff8552a9af1d0c45754c1830205f460e45ad8b0e17c41ec874513a616b4a8b4995817a011ca4e8d791b5a133c4ca8898a903133c36c94338e7a1e129d7c5f10fae1f2c3f090b5111a231486a96d70c25274e9c5818113a54be658480b9197949e614d801e8fb700e4c0142ed8fae1f6c1768850a3e706040be8aac838709c49f74047808e070a176c86d05d9274e3a294328387070c26a8a0113a617c42c385cb0c1a222c85a938b10b622348f48b0a93a717c42c385cb0c1a222c85a888d0f96274a500c0bd1149274ea85838d27e9070e50089d30386161c2f685cb0c22222c44690b510b64e2c26a8d6b23d311ac36c9509225d070e1f185870bda172c05e8611111e1f548f4810323c230bc0ba938f25a20374095806f012e070ca5b83532f9d47a62e585ed0c22222c85a801309aa4e2c42d92f91a05289e4b58cf69403274c2e580bd0be2280426a85170c2624fc667888d1a261f2c1f2810323c20a549d882e5144e351a500c9d3017a17c42e584d52a7624fc445888d216a1f2c5008c2f2a82330c44c8ce0985f040c1f183c1052a44b492588d7296e45248a389db04e2551a500d4811132348a4e9c0bd0be2172c4e992790c26222c85a8a0123d24e2c60d4a01940230ba4e9c9d30be2161c2e591e909aa183444590b5271622343e5893f29822fecaa091f3275d4be6235912f0db24be425e54c18b0e172c306888b216a4e2c44690c723d24f4c61349d3817a17c42e585910c22))) (q (ReplayFast.packedGroup 6 0xdfc43786e91e7a0d6c1a2d70d1e9105de6b889c10f1a1cfc68e874f2a6903c60789694825b2de465440f1825a03c450b8c250b6e30945a78c411132232c3e587411e96311a096c0f1182e0ecc5a78371184a0f64620889916e2232a078cbb1100a0f840bb80f1025a0c043e78d8d1b06434c46587cb0e823d2c6c4412d974a0ee4788834517961f5c4558f4b0e7e42ec07083b9178e1754c0081e7015e04b45b2850d86c61432096c097025903c607887cf1ecd201640287cf1e7920161ef8ba517160b561dc82a58db60a442ff90dd24ea209c4678343277505de5d882d5100a3de4ba883b307c20b341ef83c30f9e0dc451181511b061b648a190bd24ea232c07080f301de05dc3e596d103c6362405780bf0e4e1e843fd82a5070e096411f812b04ee3c7a152c3b3059a3f74152914905e227b43358685048a3ea27bcc8052ea2270c7b3cd7b0a96360a402c3e1173220145d242d59ece3d8416a86db24ea05ec6c14f6797322e943c68b8a9ec334244e18cfa938327046bd4f5786e234fa7a6c3b90d6e550415987d7051e46e26cec0af09c204c26b8cd51296233ea5d8ce9d176235c46184d159d3a367468a49cd871e4442255c9cd0955367616a8d9c942f285c61c4f4b8e5659da792c29d22ad2dc60a882f3054921be7928c16895730e45b88d1c861b4984a2b84aa825b138409642af89c2169420b9496855743fc4378ade854b20543e581e3061a0c4415582a5055d29ae07780ed1a4927be4f782d514d53cf668482d51b053c9667d82d51ab13c863608f669d3b0fa43cc4da58bb2537a671c0952b9931ce39e93992c6131661d08bc9874a0bdc9ef4bbb8e96564479d4bb983ae158c0f04bb586d60f4ca9c4ba98dc23d5a5c6c20f03b12de68738ce296e30b546d74b6f817e078a51dc29514752d9e063810914ae01f40ef4b5b84323e425acc4eb27265a4a59bc63721b92cd60708770923f176448f49178e7e148417982cf859e0d2a060c5ff075e0f4c1f9911b105a1b6421380c091d3245c47440c18bfe0ebc2ec83d307e65ff494f907b1056030409b90bf016607d256fc3b52df92a5e1da937d0e3a57fa544d37d27ee43fa536d499239d28ee8f083e50206063c0c994b702124dba514c07d003d1d0e265940a8aab1d0c2aa858110e250da286c6930a1905760ae8163003d285e5fa854b188127364e694b10a9634924e6cce311fa32a24e0ccc5296234224d4c59925a9264e1d183a106fa582203bc69300ed012e3d087bd009524f61b089c0841b082c1068820876f0d6c1db49318bee1cf4a23917f273d217e897885f27ad238636c9778914317dc39e9455288d224e36d8636910f494c211487389d62b7a422c73f174520de3a5901287230d8486e88d3106a233c40788cd103e1cfc9068391071e576c449834c8ee311ac36c893c8e1f21ac87f46f98e9641f213ac5d104e918e636d846b099618e236bc22506f242bca9087712fd51abe9bf84eb0d5d18e607a93ac8c6f233c40788cd103e29b22bdc73d171114762ff851d2a7915962ee85368aa70ef47f44399844a44248ae986112050006b18800084eb13ac439421786aa0bcc1cc41e58e7a17dcb188877288d00ae01580f181e22a849028bb881e303c40158bb903ca2f0423584cb0a962de46178bc10db22e2c1ee93ad01c226845e589011749079601581e501e22ee45a7821716f209d41f0829521725d1c5d2873f1e761c3c44e427597161b6c79b82751749152e2ec86b7018655049b8943c8a430ed4a2f42178d6e085a240ca3f269a1262164c8692e8d085e2ec821681e300ac5d883af178217ec36c95bd223500ae0f2878f005603c213ac73f132503c60788ba916de1adc2ec954101861f7442b943d175503c62a9911d11410006aeb913b2a6a04dc078873f000101de37c8481222900ae03b802b17062ea41e783af07e220ac85a90dd173d00ae03b8275170200ac5148a9680572e0436d84e50dd200ac5d5427584ea152c88e89a9153509d627286e904ea45b45c2427589961b5a114d29303d1085639f863680ef01dc5d48bb50bf60ebc36c911b06c22e7a03bc1e500ee085450b8f2e842b01dc2f0861b0c4208a422c843f08962ecc10a869929a6483c33d8f3b07920ba48a9838907ca60744e68f25223e1d4c3ad877b1e95085614a83c90d2a085475a83e5020a5d1c2908e810e22289210ac3c90bc20b2435e86e3042a09fc13c91c3139a0ba210ac77b0d7a17845d983c9042a0a1417482bf2432578c2bd4215852a091c13a8b712386273424a96ab12620854bf588a51ec23692164c25907921e0caa3911f04ea09fc112932b2e4625140ce92ad1d9e3cfc79088871e7508a6310861b00ee178411483891d3a0f2414a83890f060b2488f95eb19060c74995972327f231643928463014a46142e2827309fe159442242298c360a541e482291d6a20dc1f281052e8e08040a0863904223a0404882270e220a241248a248453188403b8295079223843bd8229139a44245ac47579e76444c7b987571ef108a61e488e10ef61af411486210c360a542f08a89147653141748249296601345b384f926d23a02544cb711f7a01a40429109070a0a2a51dc931114a1d2c7b08f3b1eda1d447b949318aea15e427c913d2c812386aa38225166901de2f0937b09ca1c844708bb300ee) (q (ReplayFast.packedGroup 6 0x96c7e542639f46098c7c34349a0723e6412f8fbe863b3dbc70081b91d5909be7548e9b03663762125c00529b501de0458081003d012e02580770a3e1e62123c247037606f46ef42479d8e06dc71a407780960f241a4807704de0a54091810307ca3954abe88dd05ca574406681090d0a091c0348a25133e0c742dc97ee80ff273c47640778692012c1e4879900ee0a54b5783e121f501de0258799069201dc0d4807f0aba092c86685b68abb301c2ae8c248b6f1f3c6848c7b0db626ea125c24b0f9e301c2aec89317c1092e6848d8918f61b6c349855d02a63cdc4db8041110d01fe1e4822506f228fc52080cd04960bd403f424b86f258241d190ae80ff05b4a6e872b147e4f8c08482f700fe2894125941c8693012c1a485b7052a048c72a91e122925a1a2dbc0770fee16dc69f47f780ee1e641a483e100960a543fb83d9138630e462085d91326450a3fbcd7b184a17648dc977686931e6403b83491aa233ec69f83dd0e7e1b6c2db86e91ab21dc407089a1106d16de3e78c168693012c3cc8077079216dc48b87f707c618144d088950402599407080fb02ea06640cd8109044e022416282c10d863a0414790f90d2a0a2411c83b52df2285c1798348942f35ec3b88d828fef16dc3fb8f61180d1fde3fb83b505a2270c3eb977b18711fde6bd87f71849245e03b81a90f32285c1c39591122e34248a08d2e922f54041ee87891196233446787cb103e1ecc54b8d8d1b6a37044a1891727ad2a5e0a883b5228235ec6c185d90ee207ac070809728a5285e7d981a116e1270612f8fb6936f3aec83b8eb89327313c9d8489f800605aa437c2970b891fde86b88cb0f965dea2b7c1df0652076203bc7990ade01da3bfc327308d15be025851f8d8e03441629117260e03c68ef801080ef012c3cc802b01e2518c1bd90ad07420e8c1e583e3132654c4374807721564cf42ae873f2e1a1e1c2b7851f17c115be46687b10e7e0d8c349856f279e40643b585091a5501de1e486a90ef60cc415f86e900ee2ec4603456f919e203c466881f1f0515766bd8c251a1231ec36d8693113e26dc23e8fe120ee3f92078c04b07921e6401580f1019a15742b7829507c251b416182350c7318a48a395968adf157402580af079215bc50b877f17720f64b86873f0f0e232c3e585ff0a3e1a4c1b193fd0e2a1e0c2f2863919f64df469546398bfe0f64bb086388eff35ec6128d0911fa360a2b7c04b06fe615489583cb2e1a15bc39f8787119a233c40f87b30efe30e46208c17180e17ec9eb835b122d1dfeb8686e90efe27047a4477fae1a21bc31ccd510c7235622b7cc250ade43522aec04b018e02bc1e486a905760afc3bf877b166e28ec1f0946d24625d1c8a5835305e204040938109028a1fdc0a08e8103b2181c2ae968b1e761cfc69f8a971b112cde0638b371796285ea9f9591142d2f2e5d88c25177331045f08c17180e17ecbb04bb1ae1a26ec28f4b3786fe024cc2a8285051a536433f8133235a1154511c06903bd224e44990dc92571794641486f8e7e0d6c400456f91961f2c69f8d7b076a17640f440f180960f243cc802b1762012c1e48799005615bc98382c706fe0a3c07886e900ee301c6848cfb0bfe148203bd70d00ed15be3cc802b0efe1dec078970d00961aa41e4856f1a3a301c6928d0919f617fc1ef892b0a420384147812b0582024cb70456fae1a1ba402583c9177615bc03bcb372e1a435c46788a30a3e21bc03b8e608a3f288c28f456f86fe024c895812b026a0e8c26382c10b3e089c84b81df00160644054817109e617142f5856f28421d64a034b37984a2cdc5f04bb1852a0f84a3691f105825d1c00392f705f6452449447a5a9264c644a3446f88de1e925d4c1d71717024cb5d4b7987be1cf46d14b71ab461d2cac88ef896df1a849134b6587660a445d44b4faffe037410795f294d703f4a5142b387720aca533cee32da128be930828c9447318407a8c92942f54fc374970d106d27be04a85a503c1270667d835b1a111fce973852d0fe521be68e8b371af52016c2892e28a3f5c346308c8b0a3e324a19dc2d7067620065338fde8e9f1384bda45b786b23d5a0c3c291030d12ae2c78a2e868b0e1c9c792d101ba025c09542d58bfe517a152c0e1134103c6a9f8bba8097012c078826f8dd25c3479b41878bf614820bbc377025b1a4c94240f1813e2eea025c04b1d3a3344078817728c604b20bbc04b196e3a746688bf502ee0f84baf8cc482ef012c096c12d17e9012e025817701e23a746189463180e1b6ca319168809705dc078804b0307518c3cc404b82ee03c468a837b009617fc25585e707be0ee40c194e10e2a3cf42ff8cef18c20a9463d418385e2209c684966f18c1012e07881771a2a0dec08a825901260ee45dd86e913de3cf4b8683450e7e49d470191c71e7642ec0c381830fae2ee4535804b02922dba0bbc0f11d3a05dc6188c17078609bc603946d05aa2f82137cc170b6e2f84349821906de309411d826f22c620022dbc37f1e520d6c612417781e205dc3cc83c307c248c4a3683530e9e179c2db8d3f18de17fc39f86931e764ff479987152c024a923a7c5b71e9a35422dbc3b30b6e0b5634982d52eb116dea018c7a85ab383479941779a2a0f0c1ef85b702ee179ca27874f1a7e0b5467d474faeb25cca2dbc0f11a2a) (ReplayFast.packedGroup 6 0x290475b8c4294830ee484d8a27911a1f2c7a881e6936f2d243df8b50936326c46219577187926c63df909b27ca31224a6c0bd1e9659e450b417f956617c40bf487d808e2d3243ac995176d1f8e8738bc28f2b03d40738b2c8ab304c49e581348a03232c9d9417389aa4f32076c17321ad01462e783db0be60ad4a41861100a203b444690c721ea1562247c4db14c10e5e2e7822b01e226dc5fc4011812a0042115c48f0f2a0dec1df894d0b9a03c41cb85f30a0221d40b3887d215a0e841e5832f066626ec1158715263216645b381db260e05d435487e303e521f61bd8167077e42b44dd83a10b322e2c87448758be60dec1df90ad07420ef49ee887d11965054682450181e2123c4a68795072e1734280931b0f8339bca20450181e2123c4a68795072e17cc2e681a910ea140451389b115a20ef426d86131116223485f87cb193e0f5c3e0815b03e9289e3df94c315d921d65138ca510ea2b42513c3bb10fa530c577439786f60efc1cb8be517f627e44658f9d270d0e5e1cb837b07763e7443e8c031376059c414c59f20dd0e5e4148f9d15520eec43e8c03072e143c38a959917fd056e028815b03cd1e564a6876f0f29253624780f130220dec4a685f3144e342c4dd942d0e7e234493b886102ea2364b288d2c944f289c4dd858b219e173ca118d20944f173c85683cb293653fc8ec494d9812289c4a68c050b9e510444590b528d125368678c030b922532513cc090b0a162c60290cf180526dea118cf6891f03c42478b3f1327173c99d448f932616442e7848e9327173c2c8894da9362fea414c82917c9221e2e685c91a5920a606589ba8eff133c60045d79d162ba2206c40d099e340c62e942d06c65d92206c40729fe1e12078c0f1110e10346188cf32a7e26ea206c5cf01e210342eb8cf7099e2df476d8cf08baf175cc0886090f220f8c857877f170a2d54267869319b62dfa3bfc3e30c121dfc4c985cf105225324c9cb71137520a62c885cf0be2184444687cb0e82526c682440d81e210345be8ae509b6605444590b50b2217c4a468c9d144e4c6a206c0f1081a175e05e899517062e242e584d50b0a1cf42eb8784881b103454885f109b6173ca44861316d2222c98d90b50bae21fa206ca41136e264c41489b7081a4c6c3048b5f120e1e425afc88d0f96222c85a873d27ea0e349f3912f1a41264e4c9882894832904414c5cf105129062c880cb132717c42e7948d129b246c64f482992362b9a33ac6352d7103c6c0880f12a7e2d7c2f88675105261542e7894d0dc24ecc46784cf11462a7c2c2911518d925366348d390db618dc0094829aa7e253437089932766233c40786e107ba270c4048d53148220a24a6c3dd1962270c6a5467596be604407883dd2a7e19d41f1860917960f04c2a80d107f60d4c3c8924d222e606c38a91df2c2604ac09a917b01c2131c234894d1aae16146394bcb96be19d4c0880f1179617c4a9f93b3119e203c26785cf153e36342c28cb49b1b0f8c304952b01c247e40c78193019e611c0e5812a979732c400988cb119e431c4078d3921ea3bc46ad8c6914830f0c89440f196be17c407880bd132a2e4ca028b97172a172c6c640f1b0222d7c33a8a4107820f8c1fd860901a21e44926911701e2606a520cbcb148236d25e5c5f1134203846d193b30dc2233c468880f099e54ac5e58dc18b222daa6dac3dd172a355c36d85cf2711368e65886db130136362c28a9e8ceb19d46b8c0cb12835274452467596be250433a888715f254fc20285ed15a60a4400986db119a436442080e123f22bdc0ba874521fa1ba43a58aff1a5f16142d2908a99a3173c668496f8e220bea4a0c96f16be19d4a9f88a509b617b4a448941196134ae05d80b9195d25be5af8887195a523c6a1490ba916350a33ac6750aa24c6a33acb5f12162a4c2e783dd0cea4a02485c90b0be225044b74d1da91a32e24b7c96f1961345645492fd04d9242e4858a9299f732549cd8c8e99df0f141be849899a3136c44d4c8b8b86322a65bc363281132a61bc8332934b54349e880af1349324e649987f16f5324e649887589b621d2649d54b16e9322e2f184170a75320e2be961498f72cb4abb8b2698f32b74abb8ae298c3523466f4bb9977231e2620c79f143f1cf450f44b78b9e13ac2bf84af096d2d7e5af8c31abaa60422a8c5cf139d12be257855097eb4c6c2e7883697c3173c4ac4bcb90c22164858860c9773133c88a4bb186ca50aa3bfd1170d8e1dfcc0d4b5f9482221c9658bab07c642bc36d801316be18dc5d04b718c0a245c4d0816902c2251a59bc91b197d2a5e1ee93c89483173c8724a1787ba173c36d91d893d71614a194993996a32bc2c2873d0b96264a4e7c585221d20a669b882918cd129605784a4938717c436d86b722b526ee3a589e31e7526de2c885851711245e2f38916933f022409a499389921e124bfc5852869245e39594dd09e60d448c748f58bda23d23d2c7a502c61e940ca808703b11bae2c286ea921725045ca46eb8bda1baa44ac03124b5221e1f49810906f5104b83888a8f2b18243ca47f78e8a4e2c43b90fc895b133c59643d585e60f54baa84ac8553176c4bf910d05525ff22dbc5e31215157604381d113d50d2620b834923e9147e37a8f44869311c4253969f094909a60038003034d098e1a4826304d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22343e5880504e60ba4a52868b26a525664f38003098e185444687cb0fce09cc174889d0d1615e422b939c929b173c4a4d4232fad09ce90782dd04e51f9e2e787e6922f1f4cb12964f05360354bb989330b9e2564553424da71a0ba412689e691c758cc446488f882e138422e4869a37a4ada402cabd15961d0454647e9806a5eaa341c2e905ca19e44f345a98a7e52722add27925fd139e14e82ea887b3c0c2a790548733017c04d43698772173c0f3423b8d2a1a5c02641fba32a1a0c17440218f96173c01040198c121e6400c82fd262a03b20dfc4d509b62a6200cc6090f2218243cc81bf05fa03b40fd810309ce2654a0280190a7e0f943a5823b1e761caca6e85e506d2080476988c90b7e153c2a382111eb63d8c0b497f086d30bf407681fb020e041408180e1037e265400c853f07ca26141cc976f1012201416d97d2847718242d48a3683f718243cc83bf0f2206fc00c853f05fa03b41f291f9047622dcb17843d29ba61449a18948837f18243cc82fd01da18240df81fb07ca10f42f188c9042205a421082010b7e156c3c841fba3f206fe17e80ed03f60efc00c853f05fa03b41f28609037e42bc1b48791271e08ec21e872b29ba519419b95050266126c0954399877e4e3c50c41fb820e07ec1df80190a7e0f9430483fb2396068c21e87910bc61cac6459104837f0bf40769315077e00642f6853f05fa03b41f28609087a0e641a995c923f216fc3c8874b02ea4e3c968976f0e565374483872701aa5194ad08c8327be5dcc1d285cf066e18440a491cb111e01a43ea82e9037e4b9cbe98a8c8ce70bf4b5780ec887b006429f860912e90e6617e80ed077e1fa211dc3a510d10086a86980115c50066c0882fd01da0f9400c96af013e42bc8f087f30e963cecafe894e80332804452931b30220bf4076802123ca0414083839905fa03b407084a50476185444687cb218e238c3398019262a10f2339cc79309a1d04599423b8476504200cc61511221f2400c43998b2e5a8c1cc867291c7324c48b443d894a185444690c70f962d8421e8cfb11c65254a998c5a922f2a8c9cd8a9c91c732643df8c54887b2b3c4718aca8043181417e80ed30224c6c21e89a1020a041c48b84a511fa00847b14917a43a245a339c161003d008617e80ed0c0a0f94100931b30220bf4076843d134215f47a588fd020a038423c819b0ac2158c98a802108363cec4a6845b263618547a78dfb1eb6223402786730f9610ac43e8847230e104c99786470ca23c5ca698f6b064e3c8a4a6c4612d2223f42538a711ec923f62f885cf0c22133c46e443da3ca3d2cc08931b087a1294798448da5ba15d221ec2fd01da3d2c263857d087a115430a888b10b623742f780e1098e179c30283bf07ca08042af856308d211c424684c12fde0bfc369868d05b6480cb5748dd911a1f2c44590b51d263f1c2e48741166d21f62e787e710132a346688b528fcf1f9c0a9920a8fcf079c1dc8c5112362d4a341c2e52292451c34189e686d3040c1f28295078a0da4068957d11b91f8e14a83c5297d1b1614d90f6894b1b149db948b14f90e662798ce88477133c26d8c7a845b3a846f640ed808e15441cb40519e22362a023c39701e2604407686090476011c3c8931b215a0e8c543874b1e7643843f34047845a17cc1cc805108f2011c5e684d50d66256a028c399045a21d42e78c65263604543f18dc314ca01421ccc22d073211e402388fd177d0e6643a8a611286173c739423b872e43840788397302203b4116823b094a173c1cc44a586f60efc2e789cb080a0ee42e785f30db6004c413927511960bc40ba87cb274a2ea211dc0f1072e6044076822d10ea173c11d83990fc6173c63284a48fc703e4304857d147213843aa8591179912962e785f30c222234863984d1b8508ee2e7823b07333194670423b914a173c304801314fe232c2be8a390f961cac2529800845b08b461b85cb10fa13541bd90ad074217c400988cb11a2431c43093d30c1a3134a9897c0845b0efc45287e3189a20245f980d1045a0dec4fc88cb002508b61cc8b4d17be1a4c1bb822d184608ec78f8f33232e5292116cbdf0d263f6411694d32cb2308a404c7e3189a202461f47e38b9e29fcbe085910e5656645a640ed81da43841cb4641911a60e2076d8110c8225341cb80ed06f6173c53f857d0db649d40ba938481db25341cb80ed0b9e272c6328b1c81db0e5c4a686411482429c2e787e30be6272c0768b0e948325343208397219e173c520858b0fc7272c6328b268c8325341cb80bd0fc61734320857d21ce29f427985e30026154c4654a17a75e079a320c5cd0be6190430847e3817a2a4450b87e314c3241c5304a91952203d450b87e30afa02f40098a61119613cc39585cf0f964ac40a481e707722a5c5b94a9187b617cc0fa87eb11a2004a3f1c5910fc529868738a7c94830f6cbc9948301ea2ca4bfb4959951e552456a494db0220e5c0788959129928a60438a2892b3256452085f10c12004c468886111b230d486787909053167c4144a4186f6285c2be8828936f1b8426791da905320a42708095002204cc4d8c00903bd25669ec90a70b9e29fc4ac8af0929b0e5c078894d1362173c9658b49167a2d4436e84cf2136223444894d51146089488a8b3a87330de41cc49b1929a173c05e89b71362) (ReplayFast.packedGroup 6 0x172410b822382b20dac83d421787a60ebc2e48019042e428c25a8caa842f0ebc00c84b515ed061e1b793ce810f0d1c0788223010e54fc10b8d8719ce36ec0c38d28842f088c2e782170e1e1aba10bc223068e021c2e789cf0e3d021e0788217010e1404688408781e2021c1aa87b8810f17c4a4883cb07420654a4985cf20f634cc0a4857d28de021c0ec421781e2085c5008d10842f19046c38ce7042e34a2320c6410f73330468288df1afd19069c590a513110d1e111801911aa156c08185f10b9e272c1a381330256131c05786132306201a1a3cd3b1aaa35744bf8d4c8447088c07882edada21f2c3204087810e251a111c5c90ab6040c2f8822313960bb41a381332da2131ca434223a3c2063c0c988d50be2040c2ad85c90032261411187df0f721fdcb6887cb105a22344c48de31b011fde00c8cb511f6355a3efc5c90f72353c6bc815927051ee62e4982b111a1f2cbe6812a8ef316144fc470f8b0a1c3c3bc8cdf091234823bcc5ed09921834445888d216a216c8f4470f8bda156c0818133098e1834445888d216a216c9c591e91afd1abe2c28dab19ae00646a686af1a322d946bb46af8bda156c0818d7702664e2c2638778868f54fc00c8d4f1aae34f42c5943485db17c42bf82ed068e1abc26a8159099e345c1ee88c68d5f15fc3dc43478ab6040c099812b098e02bc306918326f90bb6275857f0be20064078855b23c2040c0ba8133098e183444687f7295234e42358d3684470bb42f8822300321abc55b8a41068e1c3c26487df19950d1e00c86af148229746658ccf068e328252ecab726fe1f5c85a834114ba1f7e6b587df1a1d29763708c4a9483364c6b48cc9030e3432387c5f10c1a29944468d0d14c23282111c0190d5e23546cb8ccf1b36030c9bf84c908d61f5c3ee87cb10a2215c44682230a061832357c0f111aa351a176ca5d003229040ac84eb0afe17b43578a650e1e364c66582ed26fd1c3e00c870f148129963068a9f111a364c6658a618f964dfa357cd0d19421abc6874a5d803229042f691e102ea1fdc6b48d6b0d5e32ea520c5ed1a8612dc69a4347868e243a51cc5ed15ee12dc57e4785899e1b643c24a37899e2bf24fcc35b29ad26e667093f11b011c3e9d9870f11951ee6306870f11191c7e4e589f90e3e34b4690953f1a52329436c90f527e622e238fc9f9139603c4a9f85f10e3e15fcbf98d0712861ee49e1471f82b21c7c69389b91a451c7e38f8a5d1a611c7e0ac84eb096e1c7c68549f9939654fc1e1912913f234146948d210b0a133c20349f98b1627e250bd841081927e64f1840c8a0336644fc8500940333346cc8da116ca35b2155c2f306b60aaa4fccccd27e235b24e5c55b23c2040c0c9818f130b033c095416382c6023c0f04975a30a14b4231449b8192126a3b5d42d119a1ec4349873f0ed5256689a939a896f1cfc9c58877096d08aec3693868033173c17e8019008e273c115494d8b9e0f6c41b418387b21dc200cc0190c12060a4a4ccd315ae59ac664494183c2075c2be97bc922f167cae348fda8462c9a46ed4232bae02cc89d4891817602e45f6487d875e4a7a408cac3042a2b12404d185253219fc23248058b162f72392d1850e4a4a623f9c0632d39156e8f08193031e040c1f280870126156a0e7c1cf23c2040c1f2812b0ab61fcc0fd803d08c51f9ea4e89c68dff3ee47118265201119ce05d92f88033604400c861505fa03b49d396af07c20f1414a90fa8c2b35c400c44ad89b612b2305c5cd077a285a00cc019132a02f4187c5a90e96599c5d1427389ee40aa126c96508ce1a6432c86571021006618782fd01da0934064801904e60684464849a81930a6c07e8473019202b224dc4e100ee04cc09a8101019d102e2d4894e84e71824139830f849a1bfc27093b72ac20064b3c857d0c120bf407687990f220efc1f09315093623a43eb8a7d061e4614a69867321921194535805f14320b6c098840b015e182cc00430f85fa03b43048799262a0064b3c857d2ac223a43eb91a507c20efc3c893b70c2a4b9c99682e70fa642641d28233066e1dec2e7830e8e534614b1c87258d1215e237fc24d09c217c42e7861111ba133c797467385c20b7496481328c2b481c9aa97d2893718a43158f208893185c3714329a4325dd2126c941049a1824139cf4b0f21093630487991282093417e80ed07c2006498a827323a20b84ac5918500ca129430487910bce038447e92192d5645f430a819d111a22442bc87cb1146112443e86a90dfd09ce17e80ed00324c5412684a501c223f4bb883292cf609cc404432991fa5dc4194967b04e75f4c79784551e6109361268019094a504430a888b11ba42d424d82731d09126e8698a8a84e703a444c8b42849b0bf407693150c121e4417e80ed07c20efc12693970d822f241d382fd01da0a6c3048791272e1b0400c84a504e608cc06a833702da57c4bb985f10b9e18444a488dc84e712943048791272e1b0400c82fd01da000c3f4827305d2534c8c288fd0c2a4d4c46e849b2ee62532139c4a50c121e449cb86c105fa03b413988fd065318548c187e6849b18243c887250e521dec17e80ed07c20efc00c867306520c6419384a5122e51bc402855b049a483c47e8615111a1f2c3f3914f240d2016252891700064bfc4f389592d7e4d3c2f885cf0c22)) (q (ReplayFast.packedGroup 6 0x1bae4b2869908cd05fe0bf80450dd62fc42e794388dd705fc37582ed0be6006446c888b216a50b4655471f876a1c7a375c04502fe00641768be68d5f1abc609459fa986358210ccdbf22ce35520bfc045043205fc2cf86eb008a08640bf859f0b9e23f22cfc59f1569172636c8b268b3f522c61e417f82fe1d142e487790b3e006436887c48ef30114b5e8019183217cc2c58d1c8b9305fc00c8219008a1de4b8b8aab0be617223bcc2ed16091d160bf821901f215fc2f6948d0bda00643a247778db64e023a2c2ed0b9327cc582417f82fe136c2e4858b133505fe0bf858b026d05fec0883c30b920864022801915e22aac38e815911662a94a36817f15511c7e2e481590b511bae2f989fa855326c40f04229812a26c483742198e8a086438f86eb055215f4c08877706fe02542e783b3284602fc690878d1afd02fe2e785f3022a0b3405f88e90c261f5c26382288eef0864154857d012a0f7c3b9c5cf0be625040ef814902ea4a3c1b442198e3e1bac1549811008a1d1404a83b30afa1dcc67181d906a60dfc0a48c21100a0bcca16821922a91dce0ba830d18411d162c582a88e3f0aa42c2858b0e96599c6c346eb8552011400c858b1826173ca118d548d731dcc5ee45ef80ca20222d4c5f311c61842154c2a9274d0c4e8dc9526855317bc00c80453022173c2d48b5d07861c74526815906260aa460f43139116223485a881500260c4c5fd946d17a916a6605873f0b511abe5ee8c032ec230822f7c115026d16de39e85a98f0a30422ccc13b034d15ae32f87308ab750a441544d787365c02268c1df03ae16940b844c987be274225fc3d103ea42fc415961e8913133c65842af812a0aba204d42315b504de2f985cf0c2229fc05fc88b217e575c44687cb0b9e0ee41b49801017e04dc85f83df041a2372184d4231a850c0e04a841709c25a8c22f842f041d0aa62f7894a84174abc0b84189a426364a043d5e52339011602285a90912021c2d48045138e18140ca927b041610240c482a909a2135c5378a0319a90aa62e7873b0be2184c73e888d0f9652244a441898416021c2d48045138e10242e78019031218140ca927b0e7612fc6d38a1307a65fb446590b5218e1ddc52184c915b22bec1848303055112fe10580870b5201144e384090b9e00640c48605032a49ec39d859909e615d421285f129260384a4888d507961abc3c488cb119e431c3d987771486130c37084bf15d5102604385a9138e082c2044521924a232a105c20b008a16a4244d53f1149082e04380450b5200644e39493041612242cc84f30c0a06542ba8067021a59dc23980a123425d12105c59909e618140ca857507ca47dc0338105041512262cc84f30c0a06542ba927b0d0e37cc23880752ced1026302819524f6166427985750bca15ac34387490c7611dc054949285271b644f5422b8b0a520210bc4db146d082e10796a0839f3c1c839854520b1011610b820b039e0114043840d1af2143c6614217842e03c415381ce842f17b410581cf0b9a011400c81030ab60a4c1158cab042e32fa115c5ed0b9a47ac35c80c31182215ca4f822b1a710a4e2f685cd1a6e08ae9ab84c70265085e26493568417073c105890501e1082e10581cf008a021c20680190e2e47842f58175042e0c3465a4217861a08ac6a7420b839e082c3bc80f08417073c081855b2716234443085ed0b9a10220e7c045010e103410582170526073c6bc8cc31a0e0f744e141cf9b1e073c6b74293808a021c2068217041600646bc8d3d176a330a10bc20b008a021c20686eb0b9e0a4c2e785ed0a421cf42c285b70912085a2dbc7851a05148639e85850f0a35d2149c73d0b0a0a4c0e787851b090a4e2c2873d0f0a35aa105c045010e103400c89010b9e17c41ec89b30b6e03c4179871f0e8a0d6c39f942d0a420c3446588cd119e05d43e5881f0f6647e41a580e100aa082c653890f19c1082e10583b501860a4c14881eb13be348c427922d097d1d1666c95f51a351c7e66795f51a2516de8f08175061a35940e78d46881b524c07f80fb041e06542cc89ae881304cc2638408861b0d6c179897a839f47840c781930ab60f0c9189129039d072635b943c808b4e9c0e48019010e01140788609061a17c41ee87992a7e0f0c4a191290682232c46788a313722ee49f8976118ad0c3600c8087008a1ba429f874b0db61cf469741c98032021c02280f10c121ba40e487992a7e0f0c4a18ca70e4e44a462f823116b507260438019008a182429f8799078644a42e781c91a06610425a41c98032021c02285cf0e8a161420640458bc61c5c8f081030ab603242db85c10326063c10981c9019e1084022936f061916de38b91e1019216fc0c9818f0b6d1c3e2f68d191a421324696888726ad1abe5968af5121e2c92320c6d91651140636c86fa896f36cc643873d0b0a0dbc4574217997e500465e4087896e54fc10b80870a02173c00c8a031966337c1fa8897106a26246604087896e54fc043821715ba2c649908b26896f085c25b85f10c8236ec2c28c608c83173ca4583f519ce222c85a938b19811406666948b1b3112de0438346896b16143c24347a93a101210bc087042e17c47938347003254fc57c890b19590d1e00c8347096a32d4a458d56896b17c400c857f291a32c425b8caa868f28e42024217810e) (q (ReplayFast.packedGroup 6 0x2e520bfc2a702fd062e29f818a841f034436383c9223d05fe2c285cf00021cf40bf8785178505fe02380010e7a1e145d0830d149605d438a91e1222e2e147bd8b7282e71384023c047000202f425681730e9a172c1ef84d5108a54520b9c17f008d03cea118b94808f00042568047168e02f45a685ed2a762234445885b216a13542e5820e808f60440b98001095a011c0799810841f47a45a441738c121e448f0810307c2000405e860902e6611c00c834481e700042e784ad0aa602f410780f30e9a2efc48780e123f205d41868ba281e7173c079420f817a12b45c4818b970a15ec25a4173852a0b2209cc0ff23f2017409940f38b0a0f7405e84ad11ea183444590b5153e4bc43c4404781da03c45a0404583b6077c03e820e800318243c8802100026044a31801107c2011451d82950c12181c07985cf008e0932079c021052a0bb4baf8d77008f1354079404580420254000981128c628ec0b9912d06a6004447381a90c121e44303804518162f4c609858b056901162f885cf008e0bcc022942d17ba30d461e88cb119a233c39f830d07b2101c36c846b0f4e207c3d981390b0a0d2c25e823d0315011e6108c1f17aa307438e858b14a22912008c0d100210116a28881915bd00060008045072e0f6c04a85cf106e011c8738d39127e1cfc26389e5217501160009811072e0f742f88021008a02542e786db0682233c46888a310c205cc30694510afa16140238c151822304c88a8bd306fe27bc414816502be1abc607400180020f7c2f980950b9e0c2c86b893f11a2131c3f5951902650c2e2f983b50b9e0084a118d03120a517c39f8d27051e608c54384d51a2d00062f88001076a0084c0880950b9e1ba418583dd096e1b6c1a088cb119e234440a88a310c205cc88a860d28a215f42a6870506b60bcc18681750dfa07643ae96888e0b008404a8c21183e2f541bf89ef105205940af8c1d0d5f2d9ca73890e8a9b1d2c49d901282e7131ca068172896f0f7437485f100420f04a9f91290e96250c1a088cf114612dc2679115129e404a25bcd812ec23242185c5f105fa0084185877f18022fec3c686d9120a517c44c840706fe302414788cf0b161abc5e8892b11461a4c8d8430b8dd254fc3a5894313c6404a000c1a9022a161400085850a7e0084c0885cf06160f2c1ee83d92256285a185c73d004260442c285ed076a02542e793f51196233446887cb10d61ec443090ff0c1a131c0998135015e034406680c703d60524057853f0e9616142f682fd00420f0418981d903ae16941a9837f096e1da4357871506160f8c10085b90f060afc7ca44f1832a076225ccb35292512de2f885cf0b0a2a2438784b70e7a50044578dbe8627084ca7e42b5804244b41a9876a81e717c42e78e8681df17c42e78312800317c42e783df056a520c308888b111a1f2c0008a7f072d000685a953521aa42fc2f885cf076a0bb4403980f041a0274013814d000202ce05984b901e603bc42887ab0a9a1c1427847b98b4a2e323c6c30d0f8a101a303c295150e0f841e0946d28c61794495877b2e8e452c28b80fd02023a04107971b0c0d18be2c0862e8ce70454339477984b23452255c37109551dce2e988728e9f17dc4e941bf837e00aa3a6c0bd10e91b7e2ea947c8b2f17dca3b4553a80a00aa290c0cd0fc503b617e80ec808f0bf40234517828a25ba256c1a9132912662cb8d48881309648764403878a12621fac5fb0dbd08be36c874c810f071c8d44045947603c2010c0450042021c2e794cf19aa1354c11873f197d05fe2e787c0808b021c022802117da2fbc9c88bef111642d444c8be8817f131c309888d0f96431c2a94087810e173c0bf80450042006405f822f289a0d2611785f30b9e102426d86131116223485f87cb12da0cae7a8980e845f173c00c8be7154e2fbc5f983b5144e0fd205fc021008a173ca20888b216a509c4b58bee81275ac4201408780320114c08809302fd008601080bf0a42173c2f9832b2912184c445888d216a1f2caa090d316390086117817f082e02fc29085cf0b4a17cc00c89fb069212b4309888d0f9600841b480af0292021c8d0956486931f7cc1a422f8a4217cc4fd817f30220f0c39380bf0b9e169400c83df284620dc57e84052d4659dc11781c5253a02649969165159108be29085f313f602fc00c8afd02fe1694c08877306fe08bcbac8ac8817f0114c08817f0b4a006404980950a4217cc1ef877306fe145c00c83490b9e0f7c41b83b90b9e508c6d68d75017e1e3468b43498b9e17cc28b824da846352a049c09304990c0e04a85a5082e0c0c22f908708cd093604a85a509c209341a4837f04521d3a126c4e1082e0932049c3c30ef20dfca3687b90125154e4d285528fbf131c3aa832a8f8b05d4ae5452182fe1f1402285f10772173c28b89fb1562201420287df0a425a8a402c5cf0e7a16143c28ab28fbf17c4a1687de8fef27ec55447c5b02205fc00c86090fee0dfc2d2909702ca1e44c2383c30bca0f843e280928fef18243c8981102fe011400c83c30bca1de4a2787f72eb217c428b8bd88fef267460747df93f62ab2268d0311ef908be93094b528ae49a4117409381260a34142867f235a003c001806909a11f1694e976b0f051ee604983c30e4e08dc0028003007653223bcc0950b4a1d16393841709c2) (ReplayFast.packedGroup 6 0x3b44ad87af098e15f43aa40ed8d521ad41768be681b302f405980cb002600842e78047041e2f9c1dc80d91822426c44687cb06d24f9c0a496a31825036605e85cf182a161c2db40b3819602fc00980d92dbe17c416c83bd0b9e00840238115017a004c166860b275e05240a7814b2a1a02cc057888b11721844309984d0afa131cb6a8cb281b3032c2c880d90b9e008408a80bd026e513206cc5cf2846008402380bd0026083c6ad40cb8042000405e8b410042000405e85cf01e502fe05e85cf017e032c53a8c0c8197173c05e8ec1061102fe05e80210002173c0c58b90804302fc06c80ed099a17c42e68021017a136caa5861312b603bc65740bf81b203b426680cb302202f498d848f024602fc5c94123a636161c24740ef911a1aa43e590c72cbe54348758149015e1c54b6140d9817a032c2f880d9160a2e6c4fd8cb9263616b46a040d98be2032c05e80ed01b203bc4fd8dc081df032c07680d90be2173c05e948d16d6246c65540d981da60441e185f10196173c009931b01b21b1c2c2873d223e1844a8b80af283d03662e780bd095a51045c9888d01760362076c0cb0b9e02f4164891b15ed03663e580d9106d008605e80130be203bc3b785cd0042053457f81230b3e136c0768cb2804303bc2e685f1017a184444687cb2cbe056424780211c5a523465982d916d5056607785cd0be2184444690c721d602f410b81590ede0ce45d6415981de02f43f68af881df17c405e80ef029a2bfc4fd8cb30b0a4c6a0a6c0bd0b1a15fc0b9931b059227ec5b5412395fe0ce46a240ef8b9e17c405e86111116223485a87cb10d603bc2568159029a4c6c2d68122829b173c2f88611111a1f2c44590b5017a06fca468cb3029a32c20dfcad30e822bfa0accd611ab605364be93e68247445c38a86df1a7503be07785cf0be2184444590b5017a0b244fd8b6b26364e2c5c740ef8b9e17c4308888b216a02f4009802102e60a549c5812307c203bc0a68c0b30aa5cac6a0414d911642d40b9938b111a21543e580bd1a6e2bdc69d83fd1a71048e2e785f10c22222c85a8173271602f469a833915ed02f605e93a6817f17c42be81230bc6173c20b80bf0ea9048e29f85cf0be2004c304833909b6160c076d3790c2502f60918591024602f402380ed002605340df85e709c2105cb3b8097131a05648f741bf817a004c0239811029a048c07683c307c215f439380c92d4659dc3a2872300ee04ec09e89ed265a10b4447414d817a000418740ed8b9e00040099561013e59e4a118a7c817b0534c08801307c2048c2c2931b094a16442f8931b037e13cc05e85e70b9e15f400980ed0c0a1714a08847108e6184c44687cb301e05248288537084201d410282110336440c34393e081db17c42e780ed263602f4a089489069103b60768a8a837f10144fd9618817b12b405e81bf080a52245bb41578b0e05fa0a6c1230b0a05ca091c5cf0be2184444687cb301e0524b6894ab111642d41da814d054e0004009815707b20bcc8ec88210da60a3c091840682af2d0c04f830e829b0a9c08a85f300260b342e783b50e3e16a43088157029a222c44680b30499101e02380011696101cb518b4c880f1cf48978b48816742d485f83df2276575c86a9535041a02ca176c0d122f10a9e20382a70be2173c308888d0f96431ca5591670be2173c308888b216a2a8c5d3948d27164c6c5bd42a78026182401081730b9e5494445888d216a1f2c40380af27160a9c24791791626493417642a782e60a9c0b99525111642d49c58897106a5c746b9448f80264c6c1e089552a49101e2f898110196173c308888b111a42d43e594ab100e02bc55f948d13062f6c009931b22f24e2c3638b9e81970084065874b297605ca1edc1111ab50e5eb628b2686575a8cbad967683171f445ca41598d36185a076d4231535004e2f880ed002605640b985cf170a4a8c267985d16fd05ce01080012635056600981590b9e062a0acc159302103c636c8d0e8027004c2f880ed81da54dc078401397c2004a0acc0ed2a7e5272009c32b02b205cc2f88013119623443e588610b9e03b402380f10c261844263857d100e603c05781492da905ce1ee85cf15361b84a0891da82b303b4078832b072e1ba417e816f02e61b6c7b48eaf099e05621cbc3b50b9e0bf471681e70c7a1f5a195c3dd004200045fa40ed880e0004076832b072e617c59f432ba59603b420383dd0002173c4db8b4881db03b41cb85f32a6e03b42038001132503b6203848f01da173c1ed93c881db253487385cf000203b40238bbf00262e5446587cb0655123e00080ed21ce173c25a84b7091e355225bd4ab28ce1f5a25ac013172a2ef462796d0891f163453f44078be212d498d848f080e2f843fb8be4896b123c20384db0b9e1ddc4f5448f8be2101c554942111a2218425a931b00422a2c2479814896b101c2a88aa8880f173c25b931b080e136c25a85f30c2622343e58021072e52ac4fd8b68896f3a5c20344b5ac7e101e8b594d0868b2c4cb848b0881d72aec0758c08847b469c11e40bd817a032c0104341803232d43df8d56861b133c6ad430b884a3a3a176c9dd1af903ae07580e718850b2630a8a92856b02ec664424d8f96201a11ec79515e9067e02e819e82b305440ac8bbc84571b1c98e417f800205fc00c85cf0456)))) (q (q (ReplayFast.packedGroup 6 0x33fc0a68b810bc2163c10d8d130b36180c4ae421b89d61d3a0a6c603135a05349bd81ed02ae086c68d953f081a343210dc6d926f6340439396931196431c4b885e12736347a0a6c72726f617440a68d03099617ec235821b1a0e13ac1aa8ab713ad0d56683982f0f1e05d44508d0a843754fca498ab701c227420a6d37b0e4e12e43a28d0f029a348c2ce87a519ee0d541799417043505369bd84b90e4e1d1468783d9029a232c86397090437086c6934745b05e54fc3c781751a461d064508d2689730f643a084b9166a40d23a0c46b0bf61b641ec87270ba25b143b888cb01c2431ca49970916b24dec10d8d3089731b641ec872726f61d0425c8d128e8311ac2fd85d116b11c9e9bd860309ca26b439989711a3234142f083d90f2640d407087711a411c7eada8a590fad10369bd81ed02ae5b1446587cb081a347c2f0937b0c06139439989711a3256d4015440d83da055cb6288d3106a4dec301840d1a36139439994b91a3110369bd8d0111da00ac2ce840d0f4a3464a888cf483eb1acc0fa470f8e7e0f6438c8bb126e6273445547058e361c6465946fdac72288c94c46e1816633aa357c4d92139194e1b68ea51bee57c4b6541bb9c7e39a40dd8e768c7b5a6443f44a389461704937462f8c52590a30ac8eb1bc206dc74d422d8c2a08b40de81bb1bad18566f38ef703723a7a224d1b30891184e5fb8bed0d6a30ea308d43b0f1e167c35b848e8c1b0da42e59141099d182e2c489b48c133d1c70081b71d59181e25984dc83eb0ef49e985572bba22e401390bf041a07cc86f81f48abb0e74b2b43d583961572120c02304ba2584329921b243e1ef43dd91c10ff2088412083d5251517ce79d87531efd17c613b83988bdb212c8bb85928bcf3db42a28f5e8a4f37d408a8f1f2fa6097478996e72dca149cbb9404b875e56e2000c001009500ae000802a8bc700044cc45cf8002410a2e6c0011b95172e0008b108b73000457945b78002301a26ec00109b916b60008db88b5300046d7459f80022c8a2c9c0010b2516460008d088b1b000469f458b800235ea2c3c0011b2116160008b308b070004623457f80022f1a2adc0011b1115560008dcc8aa7000461c4551800230922a6c001182d14e60008ab889b7000450344d580023542267c001160513360008b98896f00046af44b58002358a256c0011acd12960008ba4891f0004570448980023312242c00118dd10860008acc880f00046e243fd800236f21d6c0011b050eae0008b2a86d30004550434980022ce21a0c0011a490ce60008bc0861b00046ac430987be17fc37688cb0fca54d40f9873b09090bb61ee877085b3059c395853685a33f3c7d2825b20790b262d08538854f118431084628527168499e42838142049cb85424d852a5d0c88f4223800a000c2908112842f166c30089e8841f195c41241fd817202ec62941ef8cba532a0dfc39b2609062e00081ee82e700045dd415980023d0c6fb8ecf03be06cc01541579a2e4dec619414dac62450c9c58d02826f177c49341238002055c091804b1ac644c46e6412382ae0564091937b029a0dac47280f3026d0536472814c82b3055c09183d302b20dac0b980f3187d05ce1b5817282ff08546c34173842a03cc6c04159a642355a0abc0011776055c10d879282af4c3409183ad02ae5e141b08c0a82af0f442ad967e829f019c944414b8bbe61d2091c7930246052c000804b0bc225c4a4e8c15042a34f20a6cd3d072233e20a5c14b0002012c0ab85a328360eac1b5930d02b217fc0a782cd022a05320acc36b0756448c61f415780020eac1e4804b0bc20dac98684e50b4e0254a0d86230bd6053c09981350202297ca4b414f9286446a0a6c215018235e20a5c0010436012a09bc3d31b020e446914123824632d4000804b07a61cf42fb93f5119a23444208137196613ac2c085d5104632c4257846b195e138c2d38f62826f00041e993f5119e1ecc46585f7009617842d18cb10db204dc65784e324762f9c49e8caa826f00040258cb10bb2132c23587a7097a13942a08f628247048c09b8a67029504de000804b09c6168cc2485eb07560dac986912119c1048e000804b0bc225c409180010096168c2f084e50c4616fc04a8133026a02845a74123826e2fcc2fb8122826f17fc0a581370ba2088a0a5d30d19cd04de3178cd882472fcc3178bf0823f047c60987191831047e38d8282820f3cc43ae8f328207040c08f8759207a1d6c84941038e2a22043ac90830ec240fa079d14311a620d41f640f180023f5c7ec8fd11d66212c285918881df03bc64c871b18d503be38c871d18e103b6212857481b330646b08c711a821a4c2aa40cb8c06244a05fc5810ed902f6b31877481671ad43598cd6813f0d6c1684047947a13fa010c0012b21006638a83e503fa080408281070b7e16e472240138db603c2000c019002600840599811185e027c00080bd068200041de80bd004202cc0099811013e173c02381570f5e1aa435a82ed017d000601080b30026027c2e780bd0002359418682931ab5000600980210166027c00081030b9e011c05e820f017e0ee4065909b111a1f2c6ce81e8819702f46ab85ad1a7102fe6588489052632d2000c0b30042000405e801302fe027c5cb40b38042011c05e8013017e17c406580b301b230641de82d91826) (q (ReplayFast.packedGroup 6 0x1c7e38f8d648e8b05440a98d608e83401437890068e4f1784000471f87be04b2389d8431e251c3e387981919191c3e35a86b318a501d603a8704856b02e415a47059232010486546f986f20cba36fc6f11e6d1b7636e8efd203606c471846dd8dba3bcc0d98e268dbb06d40de8de88d831654531976727c117b628585ec8d771b0435d4643878a0b1447b82c08253138409444c5812a08720fac3bd098a07d2060ca15018107d62ff85d90d660ef447081f48c6f41c431b90410dea40ea31bd0710c6e1bcc81c46378de241c2318cef51c5206cc812460b8db21b6c62e44a98d4212a2024c0490c0f12cc97786068297138c0a545f59ee2380c0d98ed88b7b3dc47a481bd1c0516d676c8f71036a3d222d8d2ed027a2324be1457b8a6e4b7c49c45198b764c3a28ac37516ad14462a185451e1906ae76c81ab1d5d13162ff977c8983102c79d417ba98205ec61b44b987120cba137c26f097206ac0dc8ed4897337f40d78de0881b10e4035949687bb1acc9b193d2879f1b6c36c8d168723251c7cf43558b7a441a176cc291a1a365c6c989871ad1091e58094728437177c64b94248433163c1aa4213946a00aa049d133012507c6000879083d739ac31141e5a89643d20abc3cf072105360ab809726f61ba40f283e302ae42bc3c7814d03d61d2c25786d10db640443a8901283d70794347903501f618c4272859b2b2604d20f2c157206a03ec07f982f03ca066431881eb021213944cf41eb83ca54fc1f18157215e12bc0b7903501f618c4044937b0dd205341ee86db01c21e3cc1781f10e76158c3c38137119a233c01581eb0f62203c12387672a561c1467241f18db61b4479d873f03e254ac4c09011101a16ac2fd8909218e08620f8cb6d198232ac6638371126907963a5937b0dd2053436d83e302ae42bc81a80fb01fe03843c7982f09ca12bc04b8213026a1b449c781a30e2605040f283c1101608ec7bb41e58e961b6c30180dd0bbe07948488f8908e208ea0f2c3dd0e7a1cfc4fb81e51176363a0f2c73d12ad07062b48a790b89055e0e0815726f61ba425784e5206a03843c7814d2a7e49c42cd85df005607940f5c3dd0ee24ecc46588cf218e203ca958cd7273633720f2c1eb0b1e1b6c80041c18382084c0ab84af206a0384c1781750f1e05340f881e504360f743b8840d02ee321a10dc0e107ba1dc46448db723ce33620f2c1eb03ca0bb20f8d03501f60f8cc17938f0c8603fc0d1937b0dd2053430185df0db605041f1821b03e20a847c441f1877e0fe40f889bd1d85086e3a583e3220a0a841df83f903e21cf482241c184264dec0ab84af0f1e0534c17874b0dd240d4070817503821b7410d421389ca40d407d80ff305e063c1098a290b4e525c241c03d026907063a581eb03820bb66e18ce123ce32420e0c581038107ae6478cdf23ce36fa0e0c6db2c621cf446688cf2116210440785a70b2e54ac5ba4157a6f61ba425784e5206a03ec07f80e1305e05d43c783e3029a180c1e083fb06a6055c4b892710c46550c2be81c101a204d403b808b08a204ec25383a7070e007414797a30e2a07ac36d82ed18e62efa176c74b0437086c39e901284372d8c5d18637276507ae0f58c731b8636ec3878d8083830f8c1e0982f206a03fc4b884e524e2550c405860301f611dc0e091050211070609a910500ed055e1f183c126f61ba425784e5206a03ec070878f305e05342ef861d02ae02543818077011600ac0a08199074e1d2c147821b03823d048e292e3259d0706162933d0381086e36d860b1b5a07ae2fd961c8383120c2c7858905da36ea0abc61d0bbe0f8c1e083fb095e139481a80ff305e4dec09a8109019a18fc0a08199031e0e9ca4b838725d20adcbfd93a8829b12bc10d937b02ae40d407085110382053401581eb09721b642fd8d0121de4e6a25cc4b90306346225cc5fb278d07ae0a681c1005614449bd8d210b1e07aa0e0c14d26f612e40e084c50982054c5c244c5897207040a6937b02a62dfa260c4b92746144225cc4e30bbe4dec25c92711a51070609b857d0a2205349bd81c1170a07ae9cd8719117e1ec45d88d02838314440a6937b03824e6c45c90b511322dfa0e0c6d90a220ef42e981370afa055c81a80e1305e05d49cd8719117222fc461885b0faa21b485086df0a2a14640f585b50b621304262857b06ca24d40e0804f23a915ee9bd85f51a0d14460ab878f206a03849bd8d27097234c468581830bea347a25cc21b02ae1e3cc17817526f61d0410d8157097260ba10dd37b04360f64682421ba6f6055c3c78d2d1a4240d407091430ee2232c68c90c709c604dc87a93d1194a1aa406884a708a204d20abc14d26f6086c0ab84af170e3444a3a8d28895f180c9b6415784364dec0ab835f1a21055e0a6821b02ae4dec015891d170d055e2cd937b02ae34141afc4e524e5055e09b83d326f607b4476882b105a42d43e588991a42055c3768da5138a349c2888cf68437053410d84af0af60d7c01585f58bbe138c938435f84364dec1e985f506be23c22fac71f1a0515ee9bd814d171256d43eb90b52d8a348a257c4af043605349bd9475170912be272821b0e3e4dec37485f509d614fc0a6802b026e1b64b62857b0afa23342ea8841095e1be225cc175081b1cf42cb8877225d086e10d879286ab0d94387421ba6f6) (ReplayFast.packedGroup 6 0x232c3e5881513ba5b449d881e30b16156c2d780b906563d6424482f11caa1642058c799013e0064058812d0316037c266412daa7e05ca06fc3e30f220f0c0b980df071e0d9439f83d90316181418684d31132232c46688cf0f961ec445193e72a1612dc26a85e51be65a8c20b9677031a11a42398471090a27fc4c680e10066081206fc3650316136c39f83d921e212d4302830d0bf6134c36c88991196233446787cb103e1ecc1a5834d00aa05d40bc80df01c2060c4ff84c309aa11a4236922d1be6211c25b87a1016e2442058c09f02e60d6c4bb82f3076a1cfc1ec953f01620ce4015857f0bf61e244658815065502c61ad897705e60ed439f83d907c600640a8936707aa0f0c05883fd025a43743c3878906821b4c2d581e70fae206c9bb412d876a232c3e5881513ba0cac2d440b182a20d6c17983b50e7e0f6444c85fb09a61b6446588cd119e1f2c40f87b10f66228c9d881e306960d342d785c7016e02c40bc8f59097a0634104409f82e604b42a88019031615344bb858306b60bcc1da8799013e1f5c40989dd0656154a04fc73f07b20d6c17990b51036027c4108787069616dc1479470825b00640968111075904b6b2d801901ce03a41a080190f3203a40c583e12ebe0c3200cc7990b96006429c812d209a0d241e185cf0f9e17fc788889328421b6c85d8369080a108446588cd24ea0dfc3e5881f030e133c86785850baa08e41dc8481091d08e62ea81752842232c3e5889308420dfc0f38149122d061e1eb83b505e60d6c16782d4825b006429c85b907c21f3cbaf836928c6133a00cc7990b9610741f1873f07b21e2446588cd119e205486387b111460064202953f07560da436c8365025a10840c3858502a6163c11c942b248e1ba438e84cf06f240cc8228ec30ac6567c0b692bd01bd061ea9f8369030e1c544d390eb099e1cac1a4423986ca163c98a942b0e3a133a0c3c3ab07b259dc2cf82a50ee104b61b286d90e7e32dc34993cf0b1e1c542c296770b3e4f4c26583490dee0f0c2f29442803310741ec873f0f1223343d8881f07c614fc3a582d70b7204b4aea9847099e0d4c1bf82ab05e65bc4210858502ea061c2d28018825b14fc1ec873f06d218341b28ee52c4623cc0c083bf025a4a1417882390e2a1084347837905163be4a82833285af14fc20e83d90e7e1e2446687b1103e0f8c16686db1126108416b83690c1a0d9477288f303020efc1bc904505e21c5477c83a727c64b4435142d79126108436d841d07b21cfc3c488cf101e233442088cb218e61541bf848f077243d49f88291104e0d2426782d705e20d0ca9885970b09128e272874e893716740ec43dd8bb60f7220ec5fb0755101e05583a687ab1cfc1b283d90692178c2568151076a0bcc8a08555080e17ec3c488cb21c61f2c40a83d52cda16b21eac4ad065617321ced175134d0d7e1f48122855f054405c8ea3259a390a126c29b294602b4172914722922dba0fdc59b034100461f0878f07820a54896801103f60b0413e8271281e093417341fb80fa44b4008837f262a05bc14a83c107c21e3c06881fb2ae60abc32b84e5012e119c230859b10d21dfa0fdd12d00220dfc068802b019a01f498a816f052a0f049bd83e1058609f413882e705ca2f14080946b074e46ac0a281fa855f00ac9bd86c930a61a7445b87cd024e145c0fdc67704dd00460fd84e507c20a5431c83c100fa518c2d384c5012a004406682af2cea51ac11a85ef08be5c94161864505cd0abe14a92ff2c4a04ccbc4862103b107ee1f082950c7244b43c783872ba2148497580d113c22094ab1407d80fa0a541f081fb2256168c31c835f0112139404a97df18c6534c49441fb80fa44b414a83c107c21e3c2ee84e50b4214641d381fb0a6a4d1c4af41fb883a107c441942f0a6d022643481fa80fb16842728089053601f40998135020249cca4b841f082e037203ec4e524e64dec03e83e101120e7c1fd829b012e06841c388c900ed01f6272927307c202241cf83fb05360e942ee85a30a320abc03e83d4855f0a6c099813502020abc5a7408989ca0222095c37f1e29022609585dd07c21e3c04494630b46146429b85350cea19943858731074e45241fc8f152b2d022624d927302560f849bd81a10112005400388c927f603741ce813507f6025c1c34089a4e64dec0d0849b005604ac1f0878f0a624c54304877f28d602242514609a6f6068401586cf012e18244758371131d14c62988135026203f403b4531a4e64dec0d0849b00560f8409597ff25fe049c251c5a104dd126e939937b0946518c0d088c90935128e24d812b0f1e13dc25191a1256252bc30c835082571e3c0a4812b09c649cc3a584a30d523cec2ab873d1005092639e893a843b3df40b2d0130de23ff2095c3e10f0a059408093bd025505963c283e10f1e17740b28249043a1394939813510d21d2c019946b02c204fc2d083870f1a14c43cac45302051e3629996db08b908763c28097043909261f082e505d64bfc098812b04924c5430d80890dc605ac09f94ac82cb057c0b2946b26de4bfa3c2c3e100725ffc06e801501fa4bfc98a816b09ca5e0a3bfc2e504ee04ca3bac17d0302307a0bdc17b298235e23b7c62d307d1db697a8f8c8ed719d48df475985ca3c94174474f8b4e131404a8229845204ca3a6c65d2549))) (q (ReplayFast.packedGroup 6 0x88c04f80010022061c03d822b01fa0e140fd81d681fb027c08080fd003e088c15480010792004414a818700f608ac3938a1914420b7c171818b150a11dc0d085c509fa0a5c1c484b9051a0cca14bc23b2b050a360158225064e0a320c5c09f052e03f414a818700f608ac00083c90c5618cc35e8939058655540c5822503421a641a0422385520a5c04f810101fa0a540c3807b0456000439383c9057605bc1118a21003e002cbf085c508ee1a7449c818b05850aee2d380008553186400042978b42000204fc0010b42027a0b9c77702fa250a04fc07b013e05cca7e800101fe092c11585a7005605b49ce4173818e04d207fc015001e044a04fc07b0456000439383c90f1e180c07d80ff026a042404f8173074207e414b8783057e3a0409f833703ae169c1c241d783ae00ac4a288ea852f1c9c1e4877b0586199c0c585c50e1204fc39a8225064e075c015828d85aa23aa0c5c5c308ee051c196933482e70004ba38141114d027e1d18297220901ee03d818b0a56027a03dc37100f604ca0acc23b051901ee03d809f826a1c9c1e480d114bd01ee04f807b29ba1cac35e815927c6541c17b823a82b301ec04f82a9120e04d40b9800905aa056203dc001013e0aa4393923b07920aecb098123026a03440159273034a516403d81588247033409142bb8002027c154872724760f2415d80cd03a50aa6154813485770004393923b013e0f2409a80c701a200ac0d292ed02d61e0c007813d057e0aec089974705be0a1204fc09f0269074e1138123a386092a04fc727013e445c1e48a5f019a062c000878f026614642bd812328d6057c0b08384824704cc04f83c90316445c0668727000214642bd87830d8649c415d82bf14be031c91d878f022a0a8c374811300ce119418981670246004c0e982590e96287c1768fa720fa41a471b84cb0655074e00986e906a64a940e9431391060f9cba3418b8e4e0f243c191170002186409a80c714be146c740409f8e4e0f2404f852b281a297c09a409f80021c9c1e48135018e03440668a5f25da1cac3918371072651cc09181d90266062c189877b2bde0e0c3a58a1f013e3df41b482e302c90e4e1c283718f1e00021b4c36305120adcba34363879209fc11d86bd2c410ce619c8fd48697388412e8fb6835b06b40da81b11bb90d2679a8f370de23cba1a1c6f51e5d0d062b0846086731bcc7ee432ba43e008c312430d9c6606d46f541798e4e17840bc4021822a0082185c15102a632ca178c73d08090b5e47782c485ab0b541bb837306c62e7216ac5152f4d0b3e0548a0485973cbc3798f3684130f6410442ab8e3202f2152d7232e610a2e27992b484531cf44e3420986ca1cfc5d8945b115a16acb1b42058bfe0f7c85f90b52bae1e24a1381750e7624544e341e78d6e136437d41e39a56538a0ccc89128f22ac20c6c0bb0172335a094c26f0055046e0ba8218822f01a4296818b03ce045c0c8811b026a04cc0509593003d046e0c581170322079c29680690252007c08d828b003104a60f38129003255fc050818c8253045c0c5811b8c021464353837f03d5045e094818b0a5a079c232856d022e01a40cc819d002a1f4c2338205235a49c44f4813524e604cc8e280dd05be0b6cab180110709045e0348199033a46a43e98129031614b40f384650ada119c102929904e2486493889e924e617848e297fb1f7a0b1408b811b06f2184471692211d95046e10281e70a5a11940c5819900d2067490c81290ada27a49388fbd022e119c3e992430c8e4a6413892732ff600ac8d491ab04b246b41a9838505fa0cdcbd1811b07360ea417581e303361b4c12941998a5a062c1028069235a0664ac982028333062c0f3852d08ce11942b68567025206640348205235a4a64138820926f6119c938820324e61784020957f0d9e190c7168ea28413062c0f3852d08ce11942b68567025206640348205235a4dec94c8271058a49c4abf85e128763cd20cdc58f1631066620d85df09260d44963819a825314b40f384650316159c2b6846700d208148d682090836124c094819903360844362412980d24a640ce81292432045c00c420983ce01a411482a50fa6067400a8208854b00640f3852d0316081403491ad04060a2eac9957e847311dc35084e68453079c09a818b0a5a079c232856d040a01a48d695930e2e000403491ab033a005406e829502660b7c1d383c10f2d082600c80d72afd08160f3818b0a5a5ab20f3c18b00d2072c13b93092686079c35386010c0a4c0ca7491ab23521fbc1c3838900020054314827707c20efcae883a726aa0b6cbd1979b082e25e20f3c1cb00d2050c0ce818b09e609dc9a1862926120b2c29690c90fde066c2f880c90845078e2c78b2682373fcc70d8f8b1d22008c3f8811a831b04cc9a78018831746542968465039609dcc279309034257c40c3d37b03e105e60c5801882e70694874802a825b07c401040df8782236a058c2290269027e063810902821ee2010c09f0032062c058858d0f3204b4252837126ce05442c380df07265cf42ad85e502e6232c42e8179004244bc1d641798c0a13cc1d685c50bf6134c36c8469225e12f439d830a82e7062c2c683b50f9620544ee81e30622162c05c8715222e122206fc18b0b1a1e6409684a526ce161c0a88371076a05cc1d684d32286) (q (ReplayFast.packedGroup 6 0x8404f80950f1e024c56781111929024eb5889970125028e010809f012a0dec0e5982f01461a4c5e98ac1022231a2051c095013e0dec0e58021305e07540e8806f07860eac1ea80d901461d2c3db878f042e0da409787490c764524364815e81471d2c22084df03aa072c0418095011e0dec300878f141a12341fb83f909f644047a087011492028c0f1898f1cf503661e18095013e0dec0e58021305e07541a980d9088208dc2bc840518da30541a08d5681b360bc123878f114a1b4406c85810e3242021eac44708a6116428c878f141a03e4b238a528787025401081cb03aa07441d4874b0786229411b845308b24c4a1e1c44108764c4a1d5cc131a762bfca8f8d5487271cf4841436387465bb40df41798e962752056d0a91879027e04a808f0042072c0ea81d106a606a43f3860103d61e4c263809f019647ec1c180ad00263cda056cf9f01c201bcaec8178813f1f9c010860103aa072c0e8809f0726025410b808303d611042ba84fb0e02170c2bc873b098e0da429f808f06a606a403783ab139202b4057825307a60d8c50d8ab086c71ed41f9425397ae453461540ad8a7e085c12980ad01c20d8c55783ad817630a21b1c3af2bb20d8a1d5c19901b6094a1d0c2291e75075e06d81d6872700840e581d5088e116428c8a0d138e591c4ea42539c7a392c72685ed1c8d027e1c9809f04a6271a1c9c1d5012a027c1c989c70396044439e8f3b07421dbc9528a8105610e86220843b088e1f1a1c9c9c704a6271c7888b0684a70d4c40e409f8042072c0ea8353013e085c03782530e42131c22085790e7629ec05d90b72a69094e30083f3105642d4a9e95350a321cec1c9409f812a07540e58021042e027c58a85d907be17fc3c98b070e7e0e8204fc09503aa072c01081d107520d4c1d7809f0b92094c593409f83aa072c010836903a2027a1d4c5dd294e0da6300844d08760da21d0c5e10c0251cc2208b170f1215d42359394872711042bc43698a3215d21b1d12315650d061ef822e82f3180c10083e502f2188c8fd8641089a110422c8ebb1dda40047f28fef200e15142f642b18bce3b5a010c021012a006211bc2b1046d07762c081dc86730ce47ec412382465dc2155c5d305550cce1b096a8865b04ec2d842478b3a091a10dc4e3043503ce1e980f2865718043604327877e1be216cc5e505b105662f281588637049c44a41ef8cfe07ba17fc17905fd07c62b4870c829b05340f8430d82f25fba0adc3bd02b50c0e1e48498819b03345b342758bee09d216fc00308010af62708302847b168428c96a0801f003c44f40eb847a03aa0b6c24b01fe05b2058c0b10c610ae67ea851f1fb50ac62888f090a9e420a138c29507820f841d342379dfe416c2a3906681d31a942e240e781ce29cc5e840e781ce03a462e422f8d2608ba0eec49f0ee61c642e9838d10da4faa0ebc6cf0332184c727406d817202ec651400b80160ac421a843b00da04cc00c400b886a4ccc8c982e10016057a036c669008601b421a868b027a46620afd24f061a1d0209ed24324e1002e34592b700164cf424e918523260b6c16f82b1008610dc13886690d1610ec09e815f0b7e075c0ee8237057a44920eec2f5063651ba0afc49d0922010c2e2968309f251ac35f86bb24c20c6c0c581dd15462a5454781e5153504f62b3856d06a1002e1588043086a10ec193832b0a4604f4196800a827b0cac29183270086105c1588435086e4614138866908764ccc19982e105be0b6c18d823703ae057c09e802a83af01b400f946b0152006417685c4827b04f415c81d70c6d0cce03683270656148c1588435086e10ec196810d022648ec0f8432d814202a42e282ed026a0062195d18504e210ec21b841703590c9e20b8437230a09c421d852f03590ac621a843b056255fa189ce191c3a1bcc71042b1822a010c345806d0cd20ac4050801f0626563419384930f464662193c4fb09fa053c5164313822a48e2186d24f0de61bd480642ed8d1601b43009198856310ec21a934e80d731fc5eb82b11901000600084e500d50b2e3a58102835b07840d2802a8317062c0d6861485770764094422d8dd2004c50f908a835706ac701406b80d6025411642a98dd208aa116c0010f1e08b414bc389051b0b54794422d812e01aa115c2cb1e65088e084932483f702a4098412fa2a2521204fcb211e5501ee2c785e880d70004393807b013e04bc0359310831708b471581af0366376a035c07b013e1c9c2338bb30dd601ac097836302b31c8caae406b80f6027c03581df031604bc393846717660f240ac81fb0c7618cc6d49497019a4d020fdc46703f648fc29941fb89ea08ea0acc72729ba1cac11293e30d7a14cc388815883af478c0e9c1bd03623ba2058c30d037a468a035c09f031601ac0e380b0831704bc939800080d70004393809f247601ec733806b08bd04be03d809f08ce062c0979087026504be04f872700f6119c5d98001031619f41b88699247608ac1e4860128e610bc0eb812f150a18ec35e83631272100c99a412f8212067409781d328d627241f391092479075e04f80010e4e01ec2338bb3031619f421794730d3248ec11583c902de075c084816d03a604ba0ebc0010c021c9c542813d0c760a641b19608831701ec22f809f813e04ca07ec68b26bd027e000927f0b4e) (ReplayFast.packedGroup 6 0xbf408a82ae852706040be8c2703ba30820e9c1c507d5072e03781d3039509e692594f111ad08de19d842883eb02a4050919081a71984069415b89f6283208dd221023e1c6467640f78d760c3200cc0bd016a0ef4a3088b9103642d407b86410032046c5594019803210149c58b0a80330064c1781752a7e080c0158b0b0e7e0f6410c94490b362c9c57e84f302d2107c91540f796161cfc1ec8786816b0ef4a3088b910b642d42ec846b21a6132c36c85fb07ba44bc1fa93b327ae214425e80b50a92014c07b88490855046e1ef81f4817b02f455885ff023623fc11b8b250bb62c249c388cb11a21f2c86387eb27361f3cb2d815b2bad08de11b84b71629046e13c8b150236299c58f411b803202f4558827902362c5213cc019017a2ac43c78b252d622c2205ecb09017a2bec13c802b06b20bcc11b8b1502a200643c793ed164902f611b8b1500322c241df827900561e3c59285db077a40d4c17806302ea038430183d904322c7c2ee80bd080a49cc27984c7163a274423485c4817b177429f80bd03461c5427b81612f5a14dc149853a84f3006411b8b150f1e2c942ed83bd2a7e2c24202827915f60dec19682ab017a2c7c38a85a32aa109e600c8b09046e2c541ec953f080a1e3cb6e8b24846f0ebc5848333163903ce0798ad7075e2b6c1998ad482370c44b8e40f381e612dc57140f381e6101411b8add02362a9c56a89592829046e00c953f305e2b5408d8a8e846f006407984050c0208dc55389a115aa03841ec926f15b21dc456d423786120062079c4ad15ae03cc56e80190f1e2b8c13c838d07be24c411b8aa681e712b456b83b515a603cc55394271196234486387eb0766396454743b380320dec2d1816703b607843c7805d15c643ac38a83b281e71cf42568ad700320f8c301878f01e65ca4937832e81e72a3c1f183b515a642bc55e80f315a912b656a836110390ed625683b5096e2b8c2ed80bd15a912de3c78018895b006438d878f15c50eee05d80b919a90ede59280c315c509ae7898e3b1ca609acb698e5c855f06a415182ae865f18443678f7c865b0efc00c83b70776168425682f5065a0cba256c5a7077e48a4197833505ee19943c7872e87770edc25684b725da0104211865b077512de19a9217035912b61db83bf095a0cb497681672fd6006429185dd096e186c21a85c5098613342b981c1001a02a473a91a8899b105c0d0904f0345130e00c8e11068d12de00c9271068d12b600c81ad095a0d1a1dbc4b7267a006414985dd077e130c300927309e61e3c437844d035a0cb41db925e898712dc89686e90c821d2c25cc2f1202512de00c8293267a4c0498a97490dd2190401584b7082e16d225bc0190c220a4c99e92730f1e112c36786e90c82423c82087632109101e292933681d3101c07444b5877e0de485782252fd649f492244ad8c0213cc915844d0e6501b60fe806d0ce64ffcac244a586fa0d7a24fc3df250912762d3908708bd12662428db10d6e3392249cf011e16150c78744918db218f2247cd470e3a3682244c601230a1a9c50644858d6a1acc66a4407880e1712240c70f09a111b63a58f3b1c0e102a22bc361282510f61c285bc886f395c72e87631cb508262c78208884305bc764441dadbe2e1220bc1a125a20f8c0a686032ae9100e2a28f6283870f8414a83c1249624a4b559771223e0b0419081c288030e6c94343fd9e62150c79643eb88ae326a1f3c14326050b5e16b84a687af17749a890ca839f073c21e85470a863bea1eac2952e561b1c98f43c3875e0cca1ddc7b702050ede1e092b5260e0b0c052932b13210ece86597d50ac90ec639e88a48757043cbb943a9a8ba52ea14dc29b052a03521b9c59d22e50da67028dfe859f177427993e1059e17121adcde10a9e37e21a6c099004105de0bb94d28683043c0868063305d0cee43184dc85a70b4c1d7983119790c46102882a85a720ac85a96c519a90a467a48e0303623b6213cc95927e908de0ba982e83cb3b8477682d31d0507561d783ea839737dc7a181b31d9d05de13b827908c904ae980920129d6462a056c0ad185a04ac0ea8c488257160c61080d9156a2404b648c35042e3112079c3d902ed03660798c1301b22fc40e58c490d7203cc6098c2105e60f640e58c4901b22fc435a80ad185a0ecc08f85b306b61cfc40b881f0f620d34188942b035e05242be812b169507563c7858281b3160c00080d9185a00446018c490bb603cc60983b7184103ce07981cb189202b461690af06f24c541e58c2118061cfc86e88cb119e431c40781d517e2176c36b41d58db60eec148833b2a55072e2c1878f015a30b2079c0f3185a072c1b88c488397072c5f88c2103ca30f2079c1cb17e22f741b980f31879072e2c180010396300c00880d91859072e5ee8893184102b61d780ac81b331241d880ac8147132c2804093a6524dd4ab5846080a315e422082468043008404f80930d260f0c051809506f6072c0ea80d90e9660bc3c788a50da201447b98eef0a8e4052028c11f0e3a1c6c02840d98042027c041808f06f6072c0ea8725046e14641238a0d0f6e111c06c4237813e07540e5837b01061c94047844108b215e43db80d9846a481a049c0a3012a072c010809f305e07540e8835301262f5417983d90f1e2f8ca0b96dd17ba0ea407c40938146))))) (q (q (q (ReplayFast.packedGroup 6 0x117404785550a6a147c06681d3004208840ed8571047e040c33393230e6e4d5486890f2847f1ba40af42218a9200b499f8021111100b606683070a9211742aa85350a3e0d542e7851903a6008404a853f03521224016857104c608fc11085090b2621e48c38415082200bc7d1422186aa173c2aa85350a3e14642448263205e3e847e4825b0441098e83a9027242a3f14782833d18ea1acc63e423f85a2088411f82631f0a3b7c23e833d017a134c6ba42d1a07a494431b423f8442096c13182d124a21bc47e64221844202f42698c84805b152428c8489019a0c1c2aa8535004214fc0d48b01038a08fc1828eab0a1600b2182d02f1f423f24841907f04b60cfc497402d805a105441f884310f61eb42c9902f1f423f2412d8304860f19543268fa2847f409c83592151f8a41e4762833f0a1631da110c47d1ee90156220845900aa3d7c0d4853f0a92008431181c504421d8c7ae4221a02e406c80e85ed1d7d01562a48459088200840ed8055267e088480d863120390886310822120b50156311854900aa11042bc81d3004208fc183901b0eba408c948901f228e1bbc81043078a9211042bc862303a61d8c8a38638847f110422c8fea80ab152422085dd09f2188c22c81d30042189431e9049203a3bfc32a802f00aa1ca47e142218ec2419202ac25b00aa0cf41109327047e19c416686e920c508863fd91c104420c1c17e873520c918f62a484410c46074c0108f3f0bba13e42bc913d0ec618e682f875f0dde4184948905c8c431d8c31046258a92110422c80211f2d074e2aa85490b0613cc0e985da8c47188c22685828c47188c31246318eba408a312c43b00423cfa311c45308763d7c3b185550a9210ec229905b0b62485c310c75f20c1187e7d88fd72f2231d230ec3c90b6d186e06a80db014a173a246c5550919186638781fd1cbd18562a485f089cf139c795847d1e6918367da825d1c3d182632d813c8c0b146c88c46018c0202f42698d928c0313642658b1681a715540694027804e254a2f4c65f2319179e27985da8bcb10ec2ef428b87a626aca228b2c848f063438e81e283a34544b5640d38a860a2a066c0d30bd215242c5851f0a360744301858301a6179c22f86570dd64f6c367820f0aaa077c0668247225a07aa123c1350a92117c0ef819106e60d548c9810f2556023452340cd8322152400480cd00724d1415f80d72caa5faca51919283a3162c2c180d30bce152423381d1038a091c94885491111034e2c5851b0a3e179430180d30a92160c2f2834d25224722069c5e5069a15240ed858b0a36160c069851f0c06180422e46039e82026497146018ae2040a2f2c5e50b16152428d851f0d9e19842c19573267a17c41e091808be315540f545e58a9207842c5851b0a3e119c7a085e48bd3162c2c18549069a071c123908d0bce179423345e7808247122f2d2e306fe16fa2f1c4c5014204ca2f0c5b325b6167a165d3db059507d600083c72d2d02d66918d31016a346a096c1f50259056e0ad812c89131224096449b893604b224ec49d0259177e708812c80a30144096412b825604b22eeca0d0259176e915812c859f0b3c0964417882e04b21a0c34102590dce1b9812c87af0f5c09642ed85da04b211ec23d0259085e10b812c840b081409645d3a31604b22e7d201025915962b2812c80eb01d40964011802204b22e6c70502590cae195812c80fb01f409644a3894604b2123c24702590e461c8812c8437086c096413d827a04b228cc51902590d561aa812c895f12bc09641eb83d604b2262c4c50259172e453812c8b93282409642a7854e04b2164c2c902590c26184812c826f04dc09640cb819604b20a5c14b0259055e0ab812c8b8f26b409645bf8e4204b22dcc6ed025916de49c812c8b67245409645b193d204b22d7d271025916b69ea812c8b5325c409645a792be04b22d2ca630259168e31f812c8b433ad4096459f923204b22ced8490259166e865812c8b2b60bc0964591b07a04b22c6d0350259162ea39812c8b0f39d409645859f3e04b22c1d27302591606937812c8aff490c096457da4aa04b22bdd263025915b691d812c8ac31ccc096455ba32204b22aac6010259154e30c812c8aa31654096454f8b4604b22a6c5a1025915262ce812c8a8b166c09645438bba04b229dc5a7025914e6301812c8a6f1e3c09644e589ca04b226fc4df025914d6311812c8a631884096452f8c3e04b2295c61d0259148630d812c8a3f1784096451b8bbe04b228bd85100023d0228ac445029e04ca288c92307160ce2254c12d0d0a177c4ed84a90099140679a83431e6513ee95b919505d1139e08a8f131e5637d453b8f1e846f12c4337823689c704b4271813502661194a12846700ce1804250928902bd138637989c089b704b42ef8679252a185c37344d5825a177c33c8448899f04b401584e3025a00ac2ef9271061d1336534812c845b1d2c11644c3825a00e409d963d24e647f225bc019159d12b6b07896889072b046388c67141631a2215c3790f250cbe178832e88533d0c76785451e7d01ae0358ac487eb28c409643dd825a18042ca82ce87b3465423043b58eb63df21d9c67914390d661df833686771a7c17343338ce212c402c8236865b3d049714289a36e0a22188c2e302610bce7d5825d1c290abe01b84828557) (ReplayFast.packedGroup 6 0x15240834263879e1b6c3598262838f15240e3825b093e126c29b84630bc24efc79c449f84b61524231837f06f6071c2f0853701de096c1bf854908c64614be941c784b60dfc2a4846306f614dc0e385710bce1b4424f8f390d2603ba24fd00920161d4c7ff425b842e15240ef849f04b6118a24fc54903c24bb4444423dad5e07461bd86e9047a0dec25195d5021e14dc8b481d11d09124e374823d84861d2c8008fdd0eb6404a0f2c73d1285059e2a78167047a0aec249837b21d2127c22681e50bce5754486449f89260dec2a1858b0e960c2a249c4930fcd0aee15d834d03b5124e867879288af3cc43b18f32847b137c11e44298eea4b82211cecf0852151c223843b0f8e3cea197c537065d0c2e251830a81ff0bc407f43b7876e02e41db80bb19b9104e22d85b0880716ac4df43c38a9a55ca1d9d23302dd081e32a930b040d05fe0bf8da0861752ec45243058a9213c2161d65b0ce50afe5598aad07862aba15bc81115490a2e0fe8ac6850b119422f80410c11094606d80390bc6037208cc51f0b5d030614284d90232030401582510a6e18041458afd07a60dd4a3a8e6d0bb21014593907b0e5605242cd428b87a63692142c119018200ac12885370c020dd41e99475138e15141d78a351b5613cc6ba84570b56537c83d8d4b02921cac2b241198996134c05e40c1898e094429d85370c02147c2b683af050a17fc06080bd2e1e430c415882d023208143e595f71b55030626c80c106c22c2a142cab309b230ca128c28b09960944142428b8516180405e84d31b62131c15b85390b2a0f8c2b081751b560ef49cf9577117200ac43894910b2e03e215bc0bd09a636c4619954b19aa58fcb6f8d16851702f42698db107a65f1c415882d216a431c05e84d31b624f4487586f10f1617dc07c85b90e3236aa142c6010996136459686b30515094626c8019165908062018f5a83ff07fc10083e504a1092e3a286b50615087e1f181a083cb150c0b08e5083a303ac32082172d920f3a091d6db239e0dec18240ff8c82488484a40b5a5c614dc7a040a7808a0f042728011026604c401880d1018e025c053865d2dce0adc22384e5254a4b9c04a845b010200ac28c84cd143206841fb81d10b69029e2728045026604c4068809708a6031c008800107820ecc07f80210056029c22d808100ee0b0ca5e83a50246052426180b52db6169c0b740b589ca04cc22385190bba114c08a88c92c8a074410f824b03ca02d2125c9d902f5087e149849283a314642ee82228247116c28c84530bb6048cb5b8358824700841c340ff87820feca9080a78cae087a022c0a70142048c087824b01fe53f4a6c80d1024e06dc0e8836d050a0afc209817102d6153c0224413804604a21b6c123021e029c05094d9024e06dc0e880d129fa03fc12583c104fe0dfc1d9816b0252151401581ab04871b6c4dd41d186f250720dbc1b70246043c05380a1024e044c03380d101fe139434c862d0c56196c23b81d108bd06de091810f014e092c05094fd29b2049c0898067036e034427280ff0c6a18a4319867b0cf211dc0e882bb0dd64cb42118167099e088c2fa41d18a9a154c29585452c9906de06883c12dca06dc0e88517248107460db867b0c5218d41e083b30002139415192e90e62008c0e8836d043a102c7d78f930de2192c7768e211f6e090c789436d9efa0a662058281af7e1d4c7c941b781a213940db92e90d32008c95041b7836e00041e0898b248106de1e0829925c64902091c0a7078200441f082952d56048c0db92e52dd506de14a83e12d5e4b94ab1412380220f8405382952d5609c490c912d22925cea053c3c1014e00448bc82952ee20b049759349116a24a2053c3c1021e03fc2728559232e04d400680a9014e048c1638281036e087e28b8698836f114c0a5414f835206848f982f10c823c3a085d32f0fea081a032c065021501e60a98b328047139429d854d0a8a3cd4011809708b601e429b838b12460ae203cc4e50da201e480486f51ff501e626780ef00f20db40a7814d023e0db4349871d0e36127c6e4407981de01e4267414f89ca0e2c15c40798d260ddc3c9814d023e1c7c24f89fc804714ec2a6816f004614ec03c838b12463ca203cc0790a76133c2a2814d03424daa03cc0231e6a13941a492e700f1008e0118df480f3139470c86f51c39008e29d854d02de008c29d84cf09ca3a8c0db8f2904fe1402011c2591e6a3c4c327802309ca04cc2a281150692053c796804f00f21ef48c391c1043e1adc2098501089e3caa2afc53b099d142e12e8f128a13006455d44118a364caa1b1c53b03b50cfe27997e0844727544a141cd839a17142af81432c7907ee24a81fb28fd048e0918222867b1bcc7f24129935e04a2183c39b06c50c16874979a85a315542e3426381d6342c0c18d26847f0884047802d084a15242aa85350a3211742bf87b70ae5088604c802d084a15242aa84590a32088202ad28d0bb900b604c8055047e00b212dc571239108fe34780cd00420ae42a4823f0ec63d8a11fc549019a1d8c37a8f6e805b188c0168f530a92015428c8555047e111c3a68572847f111c2a4855500aa14d428f85190c46074c01085730aea405c7cd92d9237607147e0904b066a096c077402d8a92155402a86230a3200b42238221ac8a15ca016c02d0a92)) (q (ReplayFast.packedGroup 6 0xb1405781250f9220c4b0f40ef81b60a2c72140eb813214ec1a681db11124cfc8e48083235e22a2073c459088e146476985dd0402271a06fc0950181014604a85390b8e14e4001853b03d61104028853f02f1014629c853b23f6031404c956b000607ac22c834d0b0a0a0c4e380510e7614ec21b80e70176190440080df2001039e29d83cf0c3e200406fc763200d02ae29c80c4800714ec001403d811a5b6c32c81670e5d008628d8534800700f4001809500420d1a020d2fd00825d6457e8b050d6a1a4c2484041954a2b3c8998ac0804301042e3803d0042000c249800307c2010401e802107f644b4b5785210a72146c04a853701560c6c26b8401117a1a148a3914908921cc43ca40ab8006010401e8021225a5abc29085c10a6e174c2d691a1142218bc3a387948083000c01e80950042229429b80ab008214e429080c12b020384087912d2cd21b3c0cc86131ce102ae001803d012a00844529723050616343a5890d01132754034c4472391010601e80950042026402081670b92116403480890516078c1b7941881130f0418383fa80d301040b38003007a008429b8e650ed64722020c03d00060084034874b008101a6001803d012a0084452853700d24c1c30182ca80d30edc0c683bd03ba24c40a4817506c501067318e5b0eb6395a01ec0df011200f400180410976584c236404181be022401e80690b2a16341f18193031e02ac4908b2f01960b6c02083a707f20782055c37f30aa28ba034c0df000602ac1bf909700d2077a06fc37b047902ae001803d232a119427288a509be1d2c29780ab13aa01a60348598815714dc044800303b209a40349343034e18a433a814329f1022601e84630006465425d853708ce13943a580ab07c2022414a90ad053a137c06d86cf245e0cbc27d86290c3208c470340ab800600f4231919509761e7c374840b03ca45ba053c63b2e69023631696b4807b00f429b851909ca000c07c80f12975010e1268238807b00f4078837f00060c2a01ec0ef01e214dc00181230156483ca69811b215a00f426f83f50dd6584c02184c509420a6410e4043a15a137c375961300060b7c2e385390d3218d4a69920f0a6e048c021862f0b5a087492d840b0d0603aa021c00301be06dc07f824301d6039c74a403d815603bc078853700060cb405385430a5e371c37582af007a010c162808c814f03bc07880ab0d3218cc08d90ad0c6a534c29b81070a721484375961302c6064426280a7055e03720c8c00301823ebc26041638006003400a85e3034e229406081ce820f048c29a84e5095a17145d784770b1a041c00296e502c5046e00183f7061502ae07780f10a6e048c314862b0cb6197432b845f09ca14bc29084df0a6602ac1fb97eb023502ae29990ad032217145d784770156163417280eb020d064637e897525325e2415d411b8a6e4b9c00183e107c654849ba80ff021e036c0b1861881e3000c3a540ef8cfa000c077903703bd03be21f8003081a10e421f837f0a6e048c2d383550cfa4b8c2e7837b00060aecbc49198811b0cbc06d957e800703c429b85490006150c0b3858309e610fc22584ad099a1c1c2cf400381e2088410b85370a9254fc00184e50946131409980cd06f60dfc24b85ef25ce591453680a7011a3e4cbdf875304390236077870f201d000e078808d06f60dfc5368537020e03c4110808d06f60dfc08d80032dca29b410b85372a7e058c7c980e106da48e4910824704d6374208dc67f0a5a4a64bc4849a800703c4046837f06f629b411085370a9254fc001811b1c1a5dc408381630a5a1c920b1ca6d01d64b9c174411b81e202341bf837b14da14dc06f92e7020e046c91086412021046e1bf8549257603c41bd82212a7e149a083c0ef1e7103aea818f93023603aa046c0f10442085c29b854903c20234091832d020e19ec33f8163007200fc2689307032d058e0788549020e19ec33f8537042e023419682210246064498b8162832303c42a4822103c2077c0c881d0820f03c4110854903c2077c0c88107038e074689681d102e1071e078808d0d321974316854904421bf429b8217065a048c3a481639be21202083c0f1011a1a6432e854904421bf429b8217065a048c0f081630072041c0cb8e0901de0a2c73f41979be21c3a083c32d260d02362a480f10442077c0c8819703c2085c29b81070d9e12d489681712cfa0232083c54901e208840ef819103c2085c29b81c701e21a5c10b8549044207840ef85372a7e041c2dd85c303e213e411d872f01b608fcbb884d12ee6184211fc55514ae082c14f93150dd1041e0788549020e10fc2668695044207840ef8191042e15543a4823f0c7611dc0028171262a074211fc52f0b89041e10b854901e208840f080c103be064429b80cd050a15c408381c704a208fc81483b520d908feabf8610838f12d49a29306820f1524078822103be085c0f080c10a320a1433e81070ae2033429b953f25ce048c25b84d10e1e44b40db80e704c63a62083c2590d32122432e826681e3041c0108537047e00b4212854901e2076c0ad8033047a05c2078c1070042071c2a4853f0352071422b80f0847f00b421285490aaa150c0b384f31352177c0e28256838f113411f402186fe0082083c5490a6e096c1bd81c7020e3ce436892570b0613cc21a84cc820f) (q (ReplayFast.packedGroup 6 0x1a2c22297d280771ea426f851b0af644e42e790b3007614d42398235046614ec00f83151346051c10f838881e3096426f80f101fe00b428d804d0cc644e429a853b088a15148cc92b70216465408d88d70711046e331857b2fea137c099410b84b2137c07f80f1009a096426f866301e21b9c0af40f18a3603c207fc4df0a3619f421c865d009a03c6238861729d6174a016c4df04b203fc016810b01a203c4204843b0435042e1aa812a81e300b401e80ff09be096406882d70d7e1a2c136835501e100b626f82590216018421d802d2ed9042e07f84df08ce002c13641078e7a38ba07fc4450a8a465413640eb89be03ac2bd40f189be04ac030843b02965db2075c03b0c35039e2728b0501d60f6c60c40df81be160c07340eb81d63cec39f8d4081d71654bb3853909ca2c1406f85811aa6356c061896704e233f2073cd651202350206fc003173605bc3a286d11d62000c5cd80df2442053408f87cf1a81037e0018b9b1ac2163c0b787451d52356c26985311d4d034e29b8f9301a644dc91040d384b21394be980b525ce0d2205ac4e5016a4b8ca06862e817f09c4b9d958880b7000c01581150a6e034c633807300b60ddc34980031c263f649fc86ab017d034e29b80030056054406993671919034e29b800300560454039805b0ca501b608a806d06f206a406f8d531afa45043e7873f12ee03e461d8f3b1b66154427985950f6e150c06940df83524d9cabb8d371a9a1f3c39f89010a86303c79d80f90b2a1edc2b4856301a7496482b406d991a4d9cabb8c67190e150c2a68c750f9e1cfc4808bd91e7603e429c859507c615a4069886f2ac5016e0398df50f26096406f8115035249ac036967b006e016c29e80e101ce16540ba976f0a8a179c72183b70ce608640c640e7822a390c16181d680db01b4ac040df84b206a408a879305460fdc0758f1301fe0bf408581070b1a593c06f80312cba10441cc806101e216bc452817b0e9627542288ee681bf0f04151864301ce037a083c05b0e0614f432140ff84b206a41c340f188b2481a075c1a9022a5db401a805b00be235c07586ab2dc208d4929973e81d7268c8ff958108b21ba4b9f40e7a6c20b1206fc2fd064a3c4c0858f2a817f0f0451540b38d9e36cc0c680b31c9d027e2c78e4a80db139405e8003005614c429785210a6e01b405f809f01be552c9f440df81b60edcc0b8db2813f000c01584e5006605bcacf82ad23fa5f8429e80150b8a0de498a91dd079e16d2036c53709ca02f429886cf1e6a14bc001802b01b6037c6fe8dcf0b1e16240c683b7114a027c24293670612529c0d686d903c6184c20f8e0306f2080c03640df8a6e139405e86cf1e6a000c01580730e1e1264088861307c614dc001802b215e263c9b382ab19b902fe226853709ca02f42a180bf013e0edc1dd82c9294e1b6438a80f9274221fa04fc4e501b6027c06185310a6e02fc001802b076e4d9c0f180df0292155cb2f95cf0fae1c5485a80e708b21264889912e81cf13946fe83690b12112c2cf88a481bf000c015806f00e607f498a8379079e1ba42de40c389ca036c04f80bb017f139406d8e42813f139430880bd01e6030c29b86cf1c9d02562728095013e02f456e850f0a6e2cca04fc095013e335caa585371b65027eb64809f0a6e33aa04fc5d9098e1adcaa082b311361f7414780e1114616340f380ad19da1b4c9c64095812a3654666854b1b31025604a83af013e0fcc41687cb2a1642a46d5409f875e02540c6809f098e1f743e587c9105a0484bdc83f101c202b41e58586813f542c1b08d76812b139405e8add072a2c62047cecd03663cc2044d70f0fb257da041c53b0106115c1a68f288107000c0418221138d020e22c8f2f08a6116404c8447007a030429d83550b9e195c95283fd1e7500b629d800304b2119c04f845d084a00b45e7406b838a014201ec0030f2614ec04a84e5098a00f4ac985e30002138c06e403d8a76025427285e30a3204cc2628003007a150c15e879300022d3a01ec53b012a13942f1813309461314001803d135e00e4035856f02ba0c8c033845f1b8e55cc9cb879280d7131403584e5012a04cc047853b007a26bc2728095098a01ac1af800302660d5404182510b9e421c32d874b143e02248a48735202a2754247408380d614ec2728095007a26bc2628039026603448438dc680d7139400185be807b139400186150a760254272813302ea1a3c07084a306a601ac0418715007a1dec95392a90a3e16a429a85eb01120f4c1d783ef07a620ac41790bf216a1ec40fb80ad017e27c2044c4e50006287c10e4083812a139409984c501060224186808faae61272044c0030f25020e03584a300060e0a035c53b094609fc34b869506fa0254272813300c6045c262817506a60454001874b093a46642529573143e08748a487351e26400c80a8e251f7609047f84051800614ec0418099069a014416884df138e1e4c0358089233622f43b792a511120ac43bd87632c9101ae2118f4280a30254001853b0132037c07380eb01de014400180950a76026404780df01ce0d340ed8889267e4724035800325360b12035c707080e4bb400180d7014a1e4c3a3851f0d0e1714290845c80a3000c04a853b0132037c073834d03b6222497680eb267e014403781d327b601ac15b83d301de) (ReplayFast.packedGroup 6 0x5fd2024c1230106007412c80170a8a00ec0278059061e4c04b09853701f21d2c024831500e20f848794071821e1ba49a7814e809315143a5853701f2020c187801d00925abc03986e9029d01662a685390b2a1634911852906a2057a027c01d002e5f4a01dc01704b20074a068133260204d425082591c0e14a40af401784b2020c01d82590a8a137c22780170a9a0074041802d08f20c3c027874b25ce016403880fd0126474cb6992e3239e03dc78e87f30b1a22941ac81490526087417880731bc901c67d780b500e201cc71240b585e201cc71086f101b1016612c84df089e005c00e940d02665b4c02c85372c9501c67898fbb1c4a29dc7f3405989be00747d7812d0c1a3e3a027c259003a14dc02780b50045013e12c854d14da14dc02c854501f2013c041830f002e0074016816f01a601c4296807306b63cea038c54d244238b475e405984b2137c2278017003a37c407e92e312a2096426f844f003a005c6f880fd25c63a242a2853701060c3c2a6816f04963a8a027c545126d012607c8377020d005e0f780170d52197412c844f0d32483c2bd84df0a8a19ecac781650af603441d8401780b200b423c8259002e01c40248fed1f6a401402784df089e19749078ff7094e3f8c806956f004a08dc8078651208d01c600e8083005a11e407884df0a8a3c8c187807300e203fc1308fad046e3eda024c259003a020c016804926020484971862f0a6e0e22024c2590cc6153400e808300924b9422a92a50a8a0e24187940d125201cc08d40498d7e19ac12c94eb003a00b423c8121244a3fac72e85912c263fd48ff811d046e01248038dd505c61ba200bc059003a00b412c868f04ca09b40908fb5002e4c04b099117026e47fa02cc2590a9a007470f866329d601642c89301089e1b1c35f8e1d0e5e1bfc18986810ea2389209bc3f70f250166016801d1c2e0164090c4df08c10166705805908f204dc26f8e211c3255fc11b40d9898e118409b82591e2604841798655265e00bc41c92090c1a4b8c33580d91c2e382c823833281b309747d680d92a8904de12c92e5241e387c7da865d0a1504b626f802d003a1184378801d04b24b9c0904125a5ce3cda091c259010600ee1c4803a82430d2c78940ff9fa6013c7e98fd5046e3f72078c25904da4d2c6f8403b84b2020c1464035a1a2454a00ec51b0106096426f8035003a57c401d92bf0b5e58f42c2401d806a00ec12c808309be00b428d856d0a8a022c22d845101e255ac07f8141003a0e2496b858d07c61d2c37487030d1a15ec2e986bf0541007612c84df0a3615b42a2808b01e20504a82845108b622a400e870301a215f4b5d8778803b04c42bd81f9003903fe12c84df0b2a16143c983890e06000454188a881e358f41c8403589be00ec01a82a88193154c2a687810b8a1ba4bf08145066e144201ac45309be116c0908083042e068401a4041844616d201ac259005a020c01d821708a6137c26d845b0a3614d401a92a50082034489c92e30c5e1dec4ea89430be63dc2020d5f1114a067c4ea403588b6114c01a403b8106096409284df045600ec02080c900ee096404184df010209540929207260203c4068831081e3584cae893008083010401d803704b200b404184df0732026cb3d845105d2017407f89c7258a2752020c03b04b20104008808306e20f8409284df0832140402fce790d9618bcad2404187c200ec01b8259005a020c1cc809b2cf6114402e87590af22754452403b84b200b4041812509be11742a2803b00be0104091976f0b29010602f83e101060964016812509be11742a2803b01e2614c2c6812d2a520bac925976d0a7a597429b80f92d3e5e8cac0804101e504b602f85370106017c01d80f1025709e48b040f184b20f8426f84a70062597414d93bc80bf096404184df024a017c1c482d5057103667d684b11f6d017e04182590712017c12c8083024a22a4bdd94eb07aa1e4a02fc259010600ec06c80f104b2020c092803b00be0e2cbb6871281e3017c29e976d07120cd4481865f27be31646e940d984b2020c26f81250a520e2416a8338807700b412c808309be049422e8545030e068404080c900ee022c08a854d08f203641f0812b070e288401d90b3094e051c381832507663c4c07882dd02bd03c6aca80f11d1a4cbc41e886509ba12cc7f586f51fd900ee01682590106137c092845d0a8a1d2c0088371030e068404594650c5e58e48d9959505d21c0c01d8edd09c23baa01dc76d00761a4c7f58e5d08fe402a095c01106e20964b5780230ef218bcb1c40d9805a096404184df024a11742a28c4104b2020c01684df024a117416a81870a8a15341d7855f14660364860817e81e303c47f0412589be114c26a812504f60ba2092c7030ba61704209411b8c8212e2041c0830235048e09690c482430d542e9411b805a046c29d84df08be196c12c92a50a36000c2d783a0823700b4041853b0217137c23240ff8a3616ba078c25f1f5500ee19e8fe0805b00ec01680f1088a16c4176920681e300b40788545232a381a078c03b005a16c41768e06807719f412c8699088610e401ac4df0cae44e42d8402d84b200b407f843b00165f4a016c25901fe00b426f80f10c5210b421887a9007653ac2ad85c308e6042c233834d006a026c03b96e1026e0bd40d081468217)))) (q (q (ReplayFast.packedGroup 6 0x100c43e4001801200042728df50102002c22392890455002e0008df5012e01c401e84e51e5a005c766805700223cc400d8f330cae4a942678f3b036a2214794884f25c605dc3ff800a8037004479880171d9a3cb4038866d2572213c3ff801d0d36531c3718f3b0d0a002e005801b1e3d007634784e50455004679680171d9a015c0008df509ca3cbc00480230abe114422d8f2b1e6600440c0842923aa12cc03b40119e5a00740008df508b63ccc336852b0aa6153400b8ecd00ae13947978011059a00240388115048a3c7c01281311d0a125402785c5045611e494193db242100960008df508b6139400882e1045500760008df508b63ccc2288f2b09ca3cbc3fd87fd230e21343e1909f00ed005e0048082802300f40048023034200f40388011003a133c22380970cae4a9422d86e9002e0024020401d89ca0aa200bc07101620fdc008808b002e002c971981f240e5eec8ff93ee802f1ba43058f36802300046fa400b8c6a005c28b400989ca15142c1821700e2008c01e800b002204cc004816d0251004603882170a2e002c92e84e50a8a146404b822b0a8a195c22392a50999002e272854500e216bc28f82170d9e00442f8400180e2008c01e84e500de04cc09a808d003a019c32b80010a8a085c2d785830252147c3ed816d104a00d2000c4e500de04cc0008101011a009403384e500de04cc038800102024a54005854d007a133c046802302da06aa012c03d099e008c0b98ecc801700f4267808d011d000603884e500de04cc01181350142044c046807d0abe0f0c023807109ca01bc099801d00ce011484380930cae023408a80010c661a6c06486988003019c272806f0266421c04980710cae023409a8495022a033c00086cd09aa002c7958291004a533479640cf8d92052c365404780e2019c272806f0266007401181350142044c02380458cae008c1b8804507c2457c19d8972808f01c4046806700fa13940378133004604d40508113003a125401e8385071209fc2a685530a56171406880cf0212011a068c6950cae04fc27e823b13ce1e6c34d97af05cd01f6272806f0266008c09a80a1022600f4a4b9573099e01f41ab83850395019e00e808d09ca01bc09a8133014201c4011803d01a211942338067094255cc089802b00fa0d5c0e5828907010346272806f026a01c41e1854508c21454115401d89ca01bc09a8071003a03442a283c307b10346272813508ca119cac991950cc204f200ec08d00e200f433f84cf003a53d40e5401d807a133c038865709ca01bc09a81330142008c00e808d022a0f0c22194a529a6024c064cf2b0522096401294cd1da206c479f408d80de01c4011803d001215140d0400989ca04cc09a80a1004653f40048083042e16bc2c181ad0a3e55cc08b8467041e00d43674083804600f40d0407189ca3cbc79a80831e6601c404b86f1024901c60388f3109ca04cc09a8df5011a023c0dc80091d45020e79a84e5068501c627280710a0101de72181271d0901c604980710dbe3cd2038c45b1bea116c0388093089e3cd479584e5026604d40508023003a045432684e71e3e20ec32e8259241d01c62278f35012611f479540238046085c0c3874b0dd23cec0f28f3680470534011852b0a7213940f5402389ca15b4038802300ee0534041407789ca15b4038802303f600f4257802b27b601dc0008537019101de0a6879280e3139429c8071002a001c03b813501ba0004068879307c64412068c071000e00542728077026a03741e2800105ea14e42e180e907c61e4a03bc071002a13942b6845b00ee07ec23b86a102bd01de04b8077000e0bd42578539007a172c2ca839b07121714bf084fd03ea570203bc4e50ada14e40e6407189ca16bc069879309ca16bc2b6803d0056061c25780010dd201c407d894700ee04d49c787db2739020e04180d081a700f427285950272068a068c4e503f616bc2578539008f011c2e240c98a72171401e84af02de13942b68023030e001c0a1976b273a025c22d80c8818f0ba420092512af244f205ac33f0bb902c601e838881271394797408d807a133a038c4e5026204cc22d8071018e024c29b86cf0119024e2a684e500e2005409880c7014a154c29585c509fe18b431a863b0d9a008c17f879280e31394098813300620374000809701263d04a7580830022607c272813308b6025c038409389ca04cc22d815e811b13940af408380021e4a038c74b240e1302032c53903fd017e4e3805980060c3a027c0530c0d012600c8b128077039c06f402d89ee176a00ec2e129b1002e00b8259011a007429d846500164614703400b802e18b412c801d0a761bac980808d08ca002c20d826d2772445c3c9401d84b20a5a00bc123002e146c26f856d0106085c00e8017005a137c01d83f5061e117c12c853718c65e940d0825908be196c34c863329a64a941378f3b00924cc414040499e7617d429b86dd0162072c0f286f1096224a421489731bdd00ee00e8017005a042a00bc01d005a005c09084df002e020c091803b083209642a6804f00b20124914959f2432095412783e1249614dc02f815e8093048c29b801d0a8a00ec0418123061e1d2c12c854d002e013c02c80491e320e1c20c851b01f21cbc03897af2f46024c0e1938d2d56017c96380648127276c25482552156) (q (ReplayFast.packedGroup 6 0x174436c86a927b6531c3a18505211101e60008077004e2c5c03889c701ce02f427985830aa217643c994dd0e561aa42cf840f086a1d0c2b98a5510a501c600080e7003a00ac01380bd0a7e17dc39e85890bb22c5c235912f00e2232c46880e10f4e1fac2758e5916322abc2a685a1045901c600080e7017a1b6442f401d8f26000400e80270a761cf407380bd0bb217dc03f84c7162e11ac36c912f1196233446788d110aa1e9c3d887b300e213a4275800b1632109405b8af900f2032c207809280f3000400e873d004e039c38a876513ea1da43478ac506a60264046401d800201dc4e3808b004e2c5c2fd86d901ce02f4235853b2286232c46788550f66228c005842500f2176400e87a70f2613a428f85730b8a070405280d101461aa40df40a38002039c05180bc81a3000407380bd004e176456b80830391007603b8001004e022c07380bd162e1dc407094930bf61b648a188cf0f66002c212801d11962154235807f098e14ec2ec87a70f2613a42b9915901ba032c068840f0b3e2c6206ec07722b2147c073877d255a1a2441980e881a31b6403f84c70a76032c28285032111032e000802701ce02f43c985d908d61d0c24386a90c3a020a03cc001004e022c07380bd162e450c29d85d900f1022e1e59491011501e600080770bf61b6407380bd08d601e203fc0770a7607aa03cc8cb119e1e9c3d984e901da002a03ac00100f100d603b859c804f000401a80e7004e00ac1ba83af22462c2a01ac07f01a203cc03a80350e922894a50403580ee0fa406589c701ea0344073802709e601d407e851f0b8a18cc23b8005006a02842cf872b0e7100d603b800107d2032c4e380d101ea03dc073802700561544279851f0b8a18cc5d78075085a15cc89e889d006a190433d859d089a03747bb872b01f503f603b84f30aa20be47c0857480eb01dc00083e90196271c06880f501e603dc07380270aa213cc1e4851f10de18ec31a80750e46166c542816b2afa0f94320914902b216742258f7701f73dc43ae8f7e81ef0004073802700560fa43e782be81e70004079800101ce0e5405e40f5800203d40738027005623b441590b5072d034600080e7004e00ac05e80d101ee000407a8b3281a300040738027005602f406880f7ae12231441a88ec81a300041f480cb138e01fc0738027005602f42ec88ed105a03ec42a80a1081e1d0c596407f8002039c05e85d90002039c05e86b701e61aa41e6802700560dd439f807f078a258c2db871511da20ac41790b50f6203da03fc00101ce009c01580bd0d660f3403f8da5160901fe00080e7004e00ac05e86b701e603d435483cd079216dc03f8da515fd01fe0008715004e0fa41c280e700561f3c06589c700fe03441ce8aaa81a31c8c2a88e5505f65a1c9a3802d01a2062a03fc001004e039c01583cd017a369400080e7004e00ac03f8ae481f700040738027005602f40a4835d11d903de3b386ef0f0d032e0738027019600aa07ac02701e9032e1ba90f10bee0e3c289402780ee00041f4853b004e0ebc1e981eb098e032c1b0815701ee5e1420240f78002039c05e88d52926190457680e12769032e00083d3004e0fa407380bd0196271ca498b351615032e00083d301ce02f49fa80cb02ce2c3450782748197000401380e71196431c1a288d3106a0f4c1d780fb01ee2bdc90683ed06ce2b9c0798ac301963954113855c804f00041d783e90116039c05e891f07e220ac41687cb138a03f485a90bf041a009a07ec001075e42a455940fb8002039c05780bd07a6247a07bc00106c20dac57b40f581ce084a010c0770041017e0ca805e81e301dc2d840d98a9a0362073c001042e0d1a006c5510019039603b85c681c701dc2c040df80020d1a013d0d7004d01c642c807081bb06a421e40d989be1d52069c54320ad03462a885e4819f1514142402f805e081a064c545025d031629d97a880d701ac15640b78a760b62058c54d04e502a602881d8802f000c00b40a18aa2179a04bc5510bbd017e29d805e8127150c299408d8a76383a045c3df00020f4c557408380020ad443380bc810301dc2a180a70a4a4d9203ed36705fa1d14001816f1d4501de0008555114a1554a4e40718bb211ac00585411045019e275811107be5c3cb0383af0baa20ac41690c3084e48d485f88510f96039407190d503e657dc36a8185016e11ba02fc05103bd007e0be8e40801b150c0b3855509e6017c03385c5042e007c00681c11ff1007e09d91a9003e02a42c640678b06155427985e70b360efc2a185c5091606b41fb831901d1017e0b4841f0bcd015e27a85230e8e19ec231404f8b0616cc2ef8687086a4ab42cf4047888216ba00bc1a9008e000400b8c7f017a364c11781110796524461440178352005c023c04700bd005e6c98793002e30a400081110179005e00085550a76065446a9493002e07fcb9c82ce808f24046b440118a6e011c6b585fb0db214dc6b4896719fe013c1c680111c71013e36c84c700224ed2023c3af07a642a4b038d74808b14cc16484f7008301acb65403d877e32a201ac3e50a720bbc419839f01d100968be85c4804700042a184f3252d00760008aaf000203d42eb401b8122021400f40178002155428f819501320dcc182949303fe03141be820b2f124b02008c0e10b41002e235879c8013) (ReplayFast.packedGroup 6 0x29413780390091002e055800a802315143c9851f004a085c0188019009600441b2805300e6004c00582250a3e15141018e552a9a001417b877b0d7a04bc11d875680a703d40058105025e599a025c0310f26151410b80090a3e37d479881b90b1e3a8c05684f3004e012c07a8039014a0122025c51f00c6007200cc0310a8a06a41c4801880631e4c28f8545004a085c0d4805d08b2012c018808b000a0e2409791c88097147c03980d70506029401384f30ad2007c3ab91c90b0e477c3bd9520806315143c9851f004a1164226805d042e00c444491c90e0e22740298a3f0e56012c04f809480a70a1c333847b06061cd2018c0910a8a1e4c28f80250882085c0d4803104ee09f402e800b04060f9c043801d018e1332005cab70dd2002c79b404b80ea01e41698082806306a41c2401f801206a4085801780f602b2009c1a9070a04fcbc5400b802604341e740098222007c0058009000605445e1400b8016005c05180d501b2335200fc5370011005e00485370012000c0058017003e02dc03c87e1118a4e6c5e18b790b1e03e410b854500e6392a00fcb732aee339200bccdf014636fa004c00901ca007c00b83d10016050c0868089040a36aa00fc00b001203940c487cb009500260058031003e137c0a1802b00a6271c2a28e4b0b1e02542a184f3004e11a40048d930312176409487d680130f441ba81d5035e0022029c01f09be00ac0058143006216245bc8e4b0a9a025200fc0310016007c0a180c11c91007e0188217017a271c2fc8031001607b40708137097e04c400f8baa8063002c03981ed042e271c07180f70132030c0188053002a0ea40a540c380e6137c06e401790565c3a005c00b002e00ac06183e907a20ebc1ba80ff1cda0fbc6d582051055030e005801700561f3c06185371ad5030e00580170056053c6c980d51b3d012e00188cb2a6a1cfc6b54017802e0f44005810d042a35d200bc0031ad6000c005801701aa367c03a85d90e7e3c44a9a8113119623343e587b1100e032c6a18149219e33bc6cc850d1901002e07880c30a7615142a681130bf2012c5d5800b1779012e2a281130a9a030c5bc804b1b31030e29b80c3029f05540a740c380062f0c061841c82af08941934155adbe05463e78d84829f030c69383012aee348c1848d20826301e466540ef877204c203bc475004d019e1f384cc8017019c00540118022002a011c0770045016e02d800a8003000407740eb800203aa059c0b300150536005800107550196000806480db01b4005414b80ee18120a3c3ad0015030600080c0828b000424141438776002a09fc001054904f603b83ea827300041a0413780020ca2074c07701d104d600081d6826700040f141318d5e002a088c111001504be03b81c0825b000429e412b9122002a094c0770a39049e000967a824b000492441238002593a090c0012ee104760008fbc82370004b91411580025ce2089c001114903e600080f8821f259c005410dac0e002a085c0011259042600093c0820f277400541018002442a07fd2f3001503f6851800a81f757e400540f780025fd207ad773001503ceabf800a81db0004b5340e7800257c206fc0012ed903769a7800a81b70004bb740d780025c2a06ad6c90015034603b9664819759b400540c3ac7e002a05ed581001502ee03b8f888173000403b95c2816f54bc00540a3aa96002a04ec0772209026e00092388133000491b409380ee1582046c0770aed022e000809a80f302e400540758176002a039c00101b501c6039800a80a7000406a40498002035a014c0010219009e03b85c4804b01dc29a401d800201dc01240199e623ca40de8df48017000400580e700320004073800b000600ac00e8589080a163c29b80bd16662cb401380491575009e0008077001614dc59685fb0db2039c05e846b0ac2131c86988cf11a21ecc3f584bd084a4ce404b401d80ee0004005853701ce000c01580bd003a15342b084c7004e2cb423586d900a6142401484c90c1e3dc458d80c30d5203840ba91470a0e235c14a83c1225a0d3c13740538002002c29b8027165a039c05e80498b1a03840c18b12805300040058537165a1b6407380bd08d614242648f711ede2c6c070812a804f000400580e700310076000800b01ce0064000800b0a6e2ccc0738003005601d400e80270e2a082402440278002002c29b80e7000600ac03a8029004e599c02440298002002c29b800324421082013c001001614dc0738003005601241b28f430002002c3db853708564a9456786931ffd00762a280de8017000407380bd0bb201dc00080e7017a009c58b86d90bf6022c46787b327ae002c0298425119a1ec440f88cb10d60074015807900e2271c3c9851f15f223e401486b70d621ab456b83c9011a2c64279832b0b4a025c39d817501d20f2ca248b06811b055425584ed0bfa1a4431340298002039c05e8027162e1b642fd808b119e1ecc9eb800b00a6228c465885500e211ac30088f90e8650f437b8029013a19242fe8847230e1e842778414811700040138899160d01e63c98001004e01e439f8b0680f301dc0008071138e151401380e7003a00ac03c819b078e02f458c85d1162e17ec36c846b225e232c46688cf10aa1e9c3d887b309d2002c2128573011616dc38a8bb1160d022e00080e7017a))) (q (ReplayFast.packedGroup 6 0x2c0544007801e01940034019801e01440024017801a045400ac003000a235400340138006001c02f80048023000c0029491000d003e0018005032a001a006c003000a524c003400380061f9a005c53b000b0024002802a8013137c01085450e96003479d400780060024003873f18360f4cb0f800f09be0f4c415882d216a1f2c07d80090015003e003800d800616fc11440078012000c003800d098e003c0a38c290bb230ac129854b021e44bc5f58bfd11961f2c42a8107287a414c606400f89be003600280090006001c03f8b44800f0024002800728620024003877707a60ffc0018009105642d4a1f89c70f1216ac41687cb000e1b6408683af01fa07a40578c3300122fbc26f8003052a03343c983c9058d001e1ff83d32ca620aa001c00500b21514002800301e200aa002c0050a8a001c3a58537297603e2002c007000a06a4006801304de03c408e800f01ea03b43e68270801f0024003800d01e214dc09a400d81e2001c29b800d00fa003c1df83c100e60092007c0070a6e0014006807d002609bc0d28011001e00540128379063a00bc038870e802b001c2c681a9058e04941d28108801f001c008800f07c614bc2c685370026001413781a503521b3c9ac8f412e9a22c404e801502120e942ae832105f5005605f89288023001c1f1858d0a6e004c00281a500e602e408d8271024a4d647a0974d2e763c72007c00707c6163429b8013000a09bc0d280f3022e01cc05c91532e9a0492006c0070b1a14dc009800504de06942a183f9001a003c2b28011004d003e2a1800707c606a42e184f3017500362a1800707c6034400981a9001a4e3c05d92d127562862002c009001e00140d480170a8a0064056858f2132005200cc5450026001c006804e801f06a40b7801709e6150c0138017035205bc2798543001e0014003801301c604fc00e814d07c2010a00bc005002d005604780131c3500160038537002606a42ca801502de1ce42a680e3000a02042e680d3022652ec2198056802b001c2ca81a90276163403181a3000e0efc2ca858d00c6168c1f18013035200342a2821723fa4acc002803f00524bac98a801523a6006406780070a6e1b3c0098933012a55dc2c797bf18b50066009843f01e500562a28217054e119c2b885670a5e03a418b831f0205004e00a8013004606a40b74015800e00641bc83bf0026007c2a280230122005429b81a900d647f4bf082f502b604f404693e3066210b421d8447205a03043a48a1101d5004e00f85450026008c00c8085000e00540d4801b007a0de48d592648047024c00a8013089a167c00b4019802606a400c854d0046005a00cc1a901ce004c00c80172606151401640198032007e0098016803700240038013015a163c00a8537003d006600480070036004c056858f002a14dc2a28019003f047c0a98ec8803300240d480e70026001c00a9303077e1514056858f0a6e591400f80370fd20bdc3a4913d0192137c00c401fac8a004c0d480e7260615140458061091a1a040788009002602b42c780070a6e006200dc009002602b42c781a9000e14dc080812d00c2005c2a28579042e123402a964500333d04b244015835200c42a28015004600d200ac009003200c42a2801f0e0e004c00381a906f200e401a872d003600540b082f50162035c0ab86cf0065006e2798543010a006c01d8077009900ee216819d012d00d6004801f0072463400980310bd246ec315979b0dc602b42c785452c9100660038537035200c42a28007003e006401186750e0e13cc04880350bb6293c05386e30ad61ce409e815e807314dc00340358a6e495a019c12b0c2606ea018c74b003f004c00b801f0b4a1104049401f8a8a004c0d4801f023211040338578803f1514368801f005b15e45808046803f001c009854503520f9c09184cd06f201a200cc5370da1005e3cf80090491004e00383e301a216540d48013042e068c0a0801704e2105a00bc0310027001c2ca801f05fa06a400c80910e72163429b807d0a9a024c009844d08b2296c07c8017005a4d6c33a858904221b94b2440198352001c2c68127006e039c2ca8101003e0bf429b803300fa00642a6809300260b248a3845901f24d6c2c49648806706a40038595042e036a00fc0070b2a007c0d482172c7a0504968858d027209c4018c0070a6e03c4228845b09be163418d84a70c5e46cc115401f800e0f8c00f8031215e001c2ca81a90a9a008c06d4031803e001c2ca8537035200c42a68023020200d407c8a5b08b205142c4876b0d260e4a00fc01f000e0f8c857801f00630964003858d05060f8c29b803b004a0f041fd80d500d9009600385370d9e263c0998e4e803f001c2c6828303521654080812707c6034406f8037003e01bc9c78545004a00be003853700f602cc07786e0804b001c29b86cf1ede3d5478d8e4f0b1e01e4017401f800a001c2c6801f25d604e200fc0070a6e00ec06a805a803315342a1804500821cc427a85da802f1ce405382c8802702841eb843b0b4900460538bae8017450c61940078fce085c3c9851f0352151401280110016004c0038017088210bc13780f5067e007200bc0090352177c05a8016800f1e4c28f821700221514005801303520014003812101ea006c019838924c9004e2a28025003e13cc2ef80270882) (q (ReplayFast.packedGroup 2 0x1c000400380063c7a005c25d0015003600c8df48017003c7894007801a0074008800f0581000e00280030016005495d4005800e00141be8012801f001c0028019001e0312003c01b002e001c00f8170801b001c00680090135007e00b800d001e000c00383dc80230e8c008401d8736004200dc00f000a) (ReplayFast.packedGroup 0 0x1a000c00580050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37225 : (runProg 6 (evenMask 217) (s37225,get4 s37225 0) p37225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h24 h56 h60 h63 h64 h78 h80 h88 h91 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s37225 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3508,(R (R Z7669 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4439 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3737,Z7820,(R u100 Z174 100)⟩,⟨Z1031,Z4675,Z1031,Z1031⟩,⟨Z1940,(R Z5365 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z7034,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z4015,Z332,Z332⟩,⟨Z1316,Z4832,Z1316,Z1316⟩,⟨Z2136,(R Z5523 u91 91),Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7366,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,Z4231,Z522,Z522⟩,⟨(R Z1460 u91 91),Z4968,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u60 Z2245 60),(R (R Z5681 u91 91) u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u128 Z3199 128),(R (R Z7484 u16 16) u80 80),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7701,Z35⟩,⟨Z907,(R Z4492 u91 91),Z907,Z907⟩,⟨Z1756,(R Z5251 u91 91),Z1756,Z1756⟩,⟨(R u128 Z2478 128),(R (R Z6825 u24 24) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1091,Z4746,Z1091,Z1091⟩,⟨Z1969,Z5420,Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7181,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4058,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1344,Z4870,Z1344,Z1344⟩,⟨Z2170,(R Z5559 u103 103),Z2170,Z2170⟩,⟨Z2971,(R (R Z7412 u16 16) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R Z561 u91 91),Z4280,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1489 93),(R (R Z4994 u91 91) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u100 Z2279 100),Z5732,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,Z7546,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,Z7723,(R u65 Z70 65)⟩,⟨Z959,Z4535,Z959,Z959⟩,⟨(R u100 Z1851 100),(R Z5287 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2518 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3877,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1142 u88 88),Z4786,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,(R Z5447 u91 91),Z2001,Z2001⟩,⟨Z2777,Z7241,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R Z4091 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z4924,Z1370,Z1370⟩,⟨Z2191,(R Z5596 u91 91),Z2191,Z2191⟩,⟨(R u60 Z3007 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z589,Z4334,Z589,Z589⟩,⟨(R u93 Z1528 93),(R Z5031 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),(R Z5823 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z7588,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,Z7779,(R u65 Z118 65)⟩,⟨Z997,(R Z4623 u103 103),Z997,Z997⟩,⟨(R u100 Z1867 100),Z5335,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2554 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,Z3984,Z300,Z300⟩,⟨Z1193,Z4808,Z1193,Z1193⟩,⟨(R u100 Z2069 100),(R Z5482 u103 103),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u63 Z2807 63),(R (R Z7320 u24 24) u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z495,Z4200,Z495,Z495⟩,⟨(R u60 Z1420 60),Z4945,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2224,Z5636,Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4376 u91 91),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z5203,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3458,(R (R Z7646 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R (R Z7675 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6801,Z2435,Z2435⟩⟩,⟨⟨Z179,Z3756,Z7827,Z179⟩,⟨(R Z1038 u88 88),Z4703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1948,Z5384,Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,(R Z4020 u103 103),Z347,Z347⟩,⟨Z1323,(R Z4840 u91 91),Z1323,Z1323⟩,⟨Z2150,(R Z5527 u91 91),Z2150,Z2150⟩,⟨(R u113 Z2927 113),Z7377,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4247,Z531,Z531⟩,⟨(R (R Z1464 u91 91) u124 124),Z4973,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 Z2252 60),(R Z5688 u91 91),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7501 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,Z7707,(R u1 Z42 1)⟩,⟨Z922,(R Z4496 u91 91),Z922,Z922⟩,⟨(R Z1788 u36 36),Z5259,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2506 113),Z6831,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1105,Z4770,Z1105,Z1105⟩,⟨Z1974,Z5426,Z1974,Z1974⟩,⟨Z2734,(R (R Z7195 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z383,Z4064,Z383,Z383⟩,⟨Z1349,(R Z4877 u103 103),Z1349,Z1349⟩,⟨Z2175,Z5566,Z2175,Z2175⟩,⟨Z2990,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z565,Z4290,Z565,Z565⟩,⟨Z1500,Z5003,Z1500,Z1500⟩,⟨(R Z2291 u124 124),Z5741,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3325,(R (R Z7567 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,Z7735,(R u1 Z89 1)⟩,⟨Z969,(R Z4591 u103 103),Z969,Z969⟩,⟨(R u100 Z1855 100),Z5296,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1146,(R Z4791 u103 103),Z1146,Z1146⟩,⟨Z2032,Z5455,Z2032,Z2032⟩,⟨(R Z2781 u120 120),Z7275,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨Z1381,(R Z4929 u103 103),Z1381,Z1381⟩,⟨Z2203,Z5606,Z2203,Z2203⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7440 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z595,(R Z4340 u103 103),Z595,Z595⟩,⟨(R u93 Z1535 93),Z5040,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z5841,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,Z7612,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,Z7792,(R u65 Z128 65)⟩,⟨Z1004,(R Z4628 u103 103),Z1004,Z1004⟩,⟨Z1871,(R Z5344 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6987,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3990,Z309,Z309⟩,⟨(R Z1197 u88 88),Z4815,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7336 u24 24) u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z505,(R Z4207 u91 91),Z505,Z505⟩,⟨Z1425,Z4952,Z1425,Z1425⟩,⟨Z2231,(R Z5654 u91 91),Z2231,Z2231⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4394,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z5210 u91 91),Z1606,Z1606⟩,⟨(R Z2381 u78 78),Z6770,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3464,(R (R Z7653 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,(R (R Z7682 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4470 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u36 36),(R Z5239 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6813,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u100 Z183 100),Z3761,Z7838,(R u100 Z183 100)⟩,⟨(R u29 Z1044 29),Z4737,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R Z5391 u103 103),Z1956,Z1956⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7111 u24 24) u88 88),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z351 u103 103),Z4028,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1330,(R Z4844 u91 91),Z1330,Z1330⟩,⟨Z2157,Z5535,Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z542,Z4258,Z542,Z542⟩,⟨(R u29 Z1470 29),Z4980,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2261 60),(R Z5700 u91 91),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R (R Z7508 u24 24) u88 88),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7713,(R u65 Z62 65)⟩,⟨Z931,Z4519,Z931,Z931⟩,⟨(R u100 Z1801 100),Z5263,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2510 113),Z6849,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3861,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1118 u24 24),Z4775,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1983,(R Z5435 u103 103),Z1983,Z1983⟩,⟨(R u56 Z2746 56),(R (R Z7199 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4070,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z4884,Z1355,Z1355⟩,⟨Z2182,Z5575,Z2182,Z2182⟩,⟨(R Z2994 u124 124),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z573,Z4313,Z573,Z573⟩,⟨(R u29 Z1504 29),Z5007,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),(R Z5794 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R (R Z7571 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,Z7744,(R u1 Z99 1)⟩,⟨(R Z984 u91 91),Z4599,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1859 100),(R Z5315 u91 91),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2530 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,⟨Z1161,Z4799,Z1161,Z1161⟩,⟨Z2039,Z5459,Z2039,Z2039⟩,⟨(R Z2786 u120 120),(R (R Z7298 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u14 Z471 14),Z4104,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1385,Z4935,Z1385,Z1385⟩,⟨Z2210,Z5620,Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z605,Z4350,Z605,Z605⟩,⟨(R u29 Z1556 29),Z5194,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3424,(R (R Z7633 u24 24) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z149,Z3716,Z7800,Z149⟩,⟨Z1017,(R Z4632 u103 103),Z1017,Z1017⟩,⟨(R u109 Z1905 109),Z5350,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z7011,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z317,Z3998,Z317,Z317⟩,⟨Z1254,Z4820,Z1254,Z1254⟩,⟨Z2107,(R Z5509 u91 91),Z2107,Z2107⟩,⟨(R u56 Z2843 56),(R (R Z7341 u24 24) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z510 u78 78),Z4218,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1429 60),Z4957,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2235,(R Z5658 u91 91),Z2235,Z2235⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7470 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4402,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5215,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6779 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3489,(R (R Z7658 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,Z7693,(R u65 Z30 65)⟩,⟨Z894,(R (R Z4484 u91 91) u103 103),Z894,Z894⟩,⟨(R u100 Z1750 100),Z5245,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u128 Z2467 128),(R (R Z6821 u24 24) u88 88),(R u128 Z2467 128),(R u128 Z2467 128)⟩⟩,⟨⟨(R u100 Z187 100),Z3765,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1077 93),Z4742,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,Z5401,Z1964,Z1964⟩,⟨(R (R Z2676 u120 120) u124 124),Z7148,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z357,Z4044,Z357,Z357⟩,⟨Z1337,Z4852,Z1337,Z1337⟩,⟨Z2162,Z5552,Z2162,Z2162⟩,⟨(R u60 Z2958 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z551,(R Z4266 u91 91),Z551,Z551⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z4986,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2272,(R Z5725 u103 103),Z2272,Z2272⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),Z7517,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7718,(R u65 Z66 65)⟩,⟨Z936,Z4526,Z936,Z936⟩,⟨(R u100 Z1847 100),Z5280,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2514 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3873,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1128,Z4779,Z1128,Z1128⟩,⟨Z1993,Z5441,Z1993,Z1993⟩,⟨Z2754,(R (R Z7232 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z421 1),Z4078,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1359,Z4896,Z1359,Z1359⟩,⟨Z2186,(R (R Z5590 u91 91) u103 103),Z2186,Z2186⟩,⟨(R Z2998 u124 124),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z580,Z4320,Z580,Z580⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5024,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2313 109),Z5809,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R (R Z7575 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,Z7774,(R u1 Z104 1)⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨(R u100 Z1863 100),Z5322,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2550 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3974,Z296,Z296⟩,⟨(R Z1172 u24 24),Z4804,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2046 56),Z5475,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u63 (R u56 Z2795 56) 63),(R (R Z7303 u16 16) u80 80),(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨(R u14 Z478 14),Z4116,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1416,(R Z4940 u91 91),Z1416,Z1416⟩,⟨Z2215,(R Z5627 u103 103),Z2215,Z2215⟩,⟨(R u60 Z3061 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4370,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5199,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6749 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3452,(R (R Z7637 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3726,Z7806,(R Z164 u36 36)⟩,⟨Z1024,Z4651,Z1024,Z1024⟩,⟨Z1924,(R Z5357 u91 91),Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z7019,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z4005,Z323,Z323⟩,⟨(R u93 Z1299 93),Z4827,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5515,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7351,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z515,(R Z4224 u103 103),Z515,Z515⟩,⟨Z1450,Z4961,Z1450,Z1450⟩,⟨Z2239,(R Z5674 u91 91),Z2239,Z2239⟩,⟨(R Z3183 u61 61),(R (R Z7476 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z767,Z4416,Z767,Z767⟩,⟨(R u128 Z1645 128),Z5222,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u45 Z2395 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3498,(R (R Z7663 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,(R (R Z7671 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4442,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3738,Z7821,(R u100 Z176 100)⟩,⟨Z1035,Z4676,Z1035,Z1035⟩,⟨Z1943,Z5368,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z334,Z4016,Z334,Z334⟩,⟨Z1317,Z4833,Z1317,Z1317⟩,⟨Z2138,(R (R Z5524 u91 91) u103 103),Z2138,Z2138⟩,⟨(R u49 Z2902 49),Z7370,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z524,Z4234,Z524,Z524⟩,⟨(R (R Z1461 u91 91) u124 124),Z4970,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2246,(R (R Z5682 u91 91) u103 103),Z2246,Z2246⟩,⟨(R Z3209 u125 125),(R (R Z7489 u24 24) u88 88),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7702,(R u1 Z38 1)⟩,⟨Z908,(R Z4493 u91 91),Z908,Z908⟩,⟨Z1763,(R Z5252 u91 91),Z1763,Z1763⟩,⟨(R Z2483 u80 80),(R (R Z6826 u24 24) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z4749,Z1095,Z1095⟩,⟨Z1971,Z5422,Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4061,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1345,Z4871,Z1345,Z1345⟩,⟨Z2171,(R Z5560 u103 103),Z2171,Z2171⟩,⟨Z2978,(R (R Z7415 u16 16) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R Z562 u91 91),(R Z4282 u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1490 93),(R Z4996 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,Z5733,Z2281,Z2281⟩,⟨Z3320,Z7552,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7724,(R u65 Z71 65)⟩,⟨Z960,Z4546,Z960,Z960⟩,⟨(R u100 Z1852 100),(R Z5290 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3878,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1143 u88 88),(R Z4787 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2002,(R Z5448 u91 91),Z2002,Z2002⟩,⟨Z2778,Z7244,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),(R Z4092 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,(R Z4925 u91 91),Z1374,Z1374⟩,⟨Z2197,(R Z5600 u103 103),Z2197,Z2197⟩,⟨(R u60 Z3009 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4336,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5034 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R Z5826 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3385,Z7599,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,Z7783,(R u65 Z125 65)⟩,⟨Z998,(R Z4624 u103 103),Z998,Z998⟩,⟨(R u100 Z1868 100),(R Z5340 u91 91),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2555 113),(R (R Z6980 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,Z3986,Z302,Z302⟩,⟨Z1194,Z4811,Z1194,Z1194⟩,⟨Z2071,(R Z5483 u103 103),Z2071,Z2071⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7323,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z499,Z4202,Z499,Z499⟩,⟨(R u60 Z1422 60),Z4946,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2225,Z5638,Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R (R Z7461 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4379,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1582 93),Z5206,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z6766,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3460,(R (R Z7647 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7676 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4451,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5235 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2446,(R (R Z6806 u24 24) u88 88),Z2446,Z2446⟩⟩,⟨⟨(R u100 Z180 100),Z3758,Z7828,(R u100 Z180 100)⟩,⟨(R Z1040 u88 88),Z4734,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1951,Z5385,Z1951,Z1951⟩,⟨(R u113 Z2617 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4023,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1327,(R (R Z4841 u91 91) u103 103),Z1327,Z1327⟩,⟨Z2151,(R Z5530 u91 91),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7379,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z534,Z4248,Z534,Z534⟩,⟨(R Z1465 u124 124),Z4974,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2254 60),(R Z5691 u91 91),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7505 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,Z7708,(R u1 Z43 1)⟩,⟨Z926,(R Z4506 u91 91),Z926,Z926⟩,⟨(R Z1789 u36 36),(R Z5260 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2507 113),Z6832,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1114,Z4771,Z1114,Z1114⟩,⟨Z1975,(R Z5431 u91 91),Z1975,Z1975⟩,⟨(R u56 Z2736 56),(R (R Z7196 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4065,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1350,(R Z4878 u103 103),Z1350,Z1350⟩,⟨Z2176,Z5567,Z2176,Z2176⟩,⟨Z2991,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2991,Z2991⟩⟩,⟨⟨Z567,Z4294,Z567,Z567⟩,⟨(R u29 Z1501 29),(R Z5004 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),(R Z5789 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3327,(R (R Z7568 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,Z7738,(R u1 Z90 1)⟩,⟨Z972,(R Z4592 u103 103),Z972,Z972⟩,⟨(R u100 Z1856 100),Z5298,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2527 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3882,Z283,Z283⟩,⟨(R Z1147 u88 88),Z4792,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2033 56),(R Z5456 u103 103),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2782 u120 120),Z7284,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u14 Z460 14),Z4099,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1382,Z4930,Z1382,Z1382⟩,⟨Z2204,(R Z5617 u103 103),Z2204,Z2204⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7441 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z599,Z4342,Z599,Z599⟩,⟨Z1553,Z5042,Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z5845,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,Z7797,(R u65 Z129 65)⟩,⟨Z1005,(R Z4629 u103 103),Z1005,Z1005⟩,⟨(R u45 Z1873 45),Z5345,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2575,Z6989,Z2575,Z2575⟩⟩,⟨⟨Z310,Z3992,Z310,Z310⟩,⟨(R Z1198 u88 88),Z4817,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),Z5492,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z7337 u24 24) u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4208 u91 91),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1426 60),Z4953,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,(R (R Z5655 u91 91) u103 103),Z2232,Z2232⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4395,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5211,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2382,Z6771,Z2382,Z2382⟩,⟨Z3465,(R (R Z7654 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R (R Z7683 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4471 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),Z5240,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6818 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z184,Z3762,Z7840,Z184⟩,⟨(R u29 Z1050 29),Z4738,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1957,(R Z5392 u103 103),Z1957,Z1957⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z7112 u24 24) u88 88),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4031,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,(R Z4847 u91 91),Z1333,Z1333⟩,⟨Z2158,Z5536,Z2158,Z2158⟩,⟨(R Z2942 u125 125),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z543,Z4260,Z543,Z543⟩,⟨(R u29 Z1473 29),Z4982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2264 u36 36),(R Z5717 u103 103),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R (R Z7509 u24 24) u88 88),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,Z7714,(R u65 Z63 65)⟩,⟨Z932,(R Z4522 u103 103),Z932,Z932⟩,⟨(R Z1817 u103 103),(R Z5277 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2511 113),Z6856,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3864,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R Z1119 u24 24),(R Z4776 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1984,Z5436,Z1984,Z1984⟩,⟨(R u56 Z2748 56),(R (R Z7227 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4074 u91 91),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,Z4887,Z1356,Z1356⟩,⟨Z2183,Z5579,Z2183,Z2183⟩,⟨(R Z2995 u124 124),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z574,Z4314,Z574,Z574⟩,⟨(R u29 Z1505 29),Z5010,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,(R (R Z7572 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,Z7749,(R u1 Z101 1)⟩,⟨Z985,Z4600,Z985,Z985⟩,⟨(R u100 Z1860 100),Z5318,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2531 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨Z1167,Z4800,Z1167,Z1167⟩,⟨(R u56 Z2040 56),Z5462,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2787,(R (R Z7299 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z472 14),Z4113,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1413,Z4937,Z1413,Z1413⟩,⟨Z2211,Z5623,Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z607,Z4351,Z607,Z607⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5195,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2335 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3427,(R (R Z7634 u24 24) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z7801,Z158⟩,⟨Z1018,(R Z4642 u103 103),Z1018,Z1018⟩,⟨(R u109 Z1906 109),(R Z5352 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z7012,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z318,Z4000,Z318,Z318⟩,⟨(R u29 Z1255 29),Z4821,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5510,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2846 56),Z7344,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z511 u78 78),Z4220,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 Z1431 60),(R Z4958 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2236,(R Z5661 u91 91),Z2236,Z2236⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7471 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4403,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5216,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3493,(R (R Z7660 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,Z7698,(R u65 Z31 65)⟩,⟨Z900,(R Z4486 u91 91),Z900,Z900⟩,⟨(R u100 Z1751 100),(R Z5247 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u128 Z2469 128),(R (R Z6822 u24 24) u88 88),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z188,Z3773,Z188,Z188⟩,⟨(R u93 Z1082 93),(R Z4743 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,Z5410,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z4054,Z360,Z360⟩,⟨Z1341,Z4853,Z1341,Z1341⟩,⟨Z2164,Z5553,Z2164,Z2164⟩,⟨(R u60 Z2959 60),(R (R Z7406 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z556,(R Z4268 u91 91),Z556,Z556⟩,⟨(R u93 Z1484 93),Z4989,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2273 100),(R Z5726 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7522,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,Z7719,(R u65 Z67 65)⟩,⟨Z941,Z4527,Z941,Z941⟩,⟨(R u100 Z1848 100),Z5283,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2515 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3874,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1131,Z4782,Z1131,Z1131⟩,⟨Z1996,(R Z5443 u91 91),Z1996,Z1996⟩,⟨Z2768,(R (R Z7234 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4079,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,Z4921,Z1362,Z1362⟩,⟨Z2187,(R Z5591 u91 91),Z2187,Z2187⟩,⟨Z2999,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z581,(R Z4322 u91 91),Z581,Z581⟩,⟨(R u29 Z1509 29),Z5027,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),(R Z5817 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R (R Z7576 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7776,(R u65 Z115 65)⟩,⟨Z991,Z4614,Z991,Z991⟩,⟨(R u100 Z1864 100),Z5325,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2551 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3975,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1186,(R Z4805 u103 103),Z1186,Z1186⟩,⟨(R u56 Z2050 56),Z5476,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u63 (R u56 Z2796 56) 63),(R (R Z7305 u16 16) u80 80),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z483,Z4190,Z483,Z483⟩,⟨(R u60 Z1417 60),Z4941,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2219,(R Z5630 u103 103),Z2219,Z2219⟩,⟨(R u60 Z3062 60),(R (R Z7453 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z614 u80 80),Z4372,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5200 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6753,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3454,(R (R Z7638 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3729,Z7808,(R Z165 u36 36)⟩,⟨Z1025,Z4655,Z1025,Z1025⟩,⟨Z1925,(R Z5358 u91 91),Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z7022,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4006,Z328,Z328⟩,⟨(R Z1304 u91 91),Z4829,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7362,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z518,Z4227,Z518,Z518⟩,⟨Z1451,Z4964,Z1451,Z1451⟩,⟨Z2240,(R Z5675 u91 91),Z2240,Z2240⟩,⟨(R u128 Z3195 128),(R (R Z7479 u16 16) u80 80),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z768,(R Z4422 u91 91),Z768,Z768⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5223 u91 91),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6785 u16 16) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3500,(R (R Z7664 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R (R Z7673 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z776 u77 77),Z4446,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5229,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3739,Z7823,(R u100 Z177 100)⟩,⟨(R Z1036 u88 88),Z4687,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1945,(R Z5382 u103 103),Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z340,(R Z4018 u103 103),Z340,Z340⟩,⟨Z1321,Z4836,Z1321,Z1321⟩,⟨Z2144,(R Z5525 u91 91),Z2144,Z2144⟩,⟨(R u49 Z2907 49),Z7371,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z525,Z4235,Z525,Z525⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z4971 u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u60 Z2248 60),(R (R Z5685 u91 91) u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7495,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7705,(R u1 Z39 1)⟩,⟨Z920,(R Z4494 u91 91),Z920,Z920⟩,⟨Z1765,(R Z5253 u91 91),Z1765,Z1765⟩,⟨(R u49 Z2490 49),(R (R Z6827 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z4768,Z1101,Z1101⟩,⟨Z1972,Z5424,Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4062,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1347,Z4874,Z1347,Z1347⟩,⟨Z2172,(R Z5561 u103 103),Z2172,Z2172⟩,⟨Z2979,(R (R Z7416 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z563 u91 91),(R Z4283 u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1493 93),(R Z4997 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u100 Z2283 100),Z5736,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z7728,Z87⟩,⟨Z962,Z4547,Z962,Z962⟩,⟨(R u100 Z1853 100),Z5292,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2521 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨(R Z1144 u88 88),Z4788,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,(R Z5449 u91 91),Z2003,Z2003⟩,⟨Z2779,Z7266,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z452 65),Z4094,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,Z4926,Z1376,Z1376⟩,⟨Z2198,Z5601,Z2198,Z2198⟩,⟨(R u63 Z3018 63),(R (R Z7438 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z593,(R Z4338 u103 103),Z593,Z593⟩,⟨(R u93 Z1531 93),Z5036,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z5830 u103 103),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3392,Z7606,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,Z7784,(R u65 Z126 65)⟩,⟨Z999,(R Z4625 u103 103),Z999,Z999⟩,⟨(R u100 Z1869 100),Z5341,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2556 113),Z6985,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3987,Z305,Z305⟩,⟨(R Z1195 u88 88),Z4813,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u100 Z2074 100),(R Z5486 u103 103),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7332 u24 24) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z500,Z4203,Z500,Z500⟩,⟨(R u60 Z1423 60),Z4947,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2229,Z5641,Z2229,Z2229⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7462 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4390 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5208,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2361 109),(R (R Z6767 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3462,(R (R Z7648 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R Z7678 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4452,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2456 u64 64),Z6809,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z181,Z3759,Z7830,Z181⟩,⟨(R Z1041 u88 88),Z4735,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1953,Z5388,Z1953,Z1953⟩,⟨Z2626,(R (R Z7083 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z349 u103 103),Z4024,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1328,(R Z4842 u91 91),Z1328,Z1328⟩,⟨Z2152,Z5533,Z2152,Z2152⟩,⟨(R u113 Z2933 113),Z7386,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,Z4254,Z536,Z536⟩,⟨(R u29 Z1468 29),Z4977,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,(R Z5693 u91 91),Z2255,Z2255⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7506 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,Z7709,(R u1 Z44 1)⟩,⟨Z927,(R Z4507 u91 91),Z927,Z927⟩,⟨(R u100 Z1799 100),Z5261,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2508 113),Z6834,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3859,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1116 u24 24),(R Z4772 u91 91),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,Z5432,Z1976,Z1976⟩,⟨(R u56 Z2737 56),(R (R Z7197 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4066,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1353,(R Z4881 u103 103),Z1353,Z1353⟩,⟨Z2179,Z5570,Z2179,Z2179⟩,⟨Z2992,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z568,Z4295,Z568,Z568⟩,⟨(R u29 Z1502 29),Z5005,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),(R Z5790 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z7569 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,Z7739,(R u1 Z91 1)⟩,⟨Z981,Z4595,Z981,Z981⟩,⟨(R u100 Z1857 100),Z5301,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2528 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨Z1148,Z4794,Z1148,Z1148⟩,⟨Z2034,Z5457,Z2034,Z2034⟩,⟨(R Z2783 u120 120),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u14 Z465 14),Z4102,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨Z2205,Z5618,Z2205,Z2205⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z7442 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z600,Z4344,Z600,Z600⟩,⟨(R u29 Z1554 29),Z5045,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z5855,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,Z7798,(R u65 Z130 65)⟩,⟨Z1009,(R Z4630 u103 103),Z1009,Z1009⟩,⟨(R u45 Z1886 45),Z5346,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2578 49),Z6994,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z314,Z3994,Z314,Z314⟩,⟨(R Z1199 u88 88),(R Z4818 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2089 45),Z5494,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7339 u24 24) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z507 u78 78),Z4210,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1427,(R Z4954 u91 91),Z1427,Z1427⟩,⟨Z2233,(R Z5656 u91 91),Z2233,Z2233⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z724,Z4396,Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),Z5213,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6772,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3467,(R (R Z7655 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R (R Z7685 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4482 u91 91) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u36 36),Z5241,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6819 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u100 Z185 100),Z3763,Z7849,(R u100 Z185 100)⟩,⟨(R u93 Z1070 93),(R Z4739 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R Z5395 u103 103),Z1960,Z1960⟩,⟨(R u100 Z2664 100),(R (R Z7114 u24 24) u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1335,Z4850,Z1335,Z1335⟩,⟨Z2159,Z5537,Z2159,Z2159⟩,⟨Z2946,(R (R Z7400 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z545,Z4262,Z545,Z545⟩,⟨(R u29 Z1474 29),(R Z4983 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2269,Z5718,Z2269,Z2269⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7510 u24 24) u88 88),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,Z7715,(R u65 Z64 65)⟩,⟨Z933,(R Z4523 u103 103),Z933,Z933⟩,⟨(R u100 Z1845 100),Z5278,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2512 113),Z6865,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3866,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1121 u24 24),Z4777,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1987,Z5437,Z1987,Z1987⟩,⟨(R u56 Z2749 56),(R (R Z7229 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4075 u91 91),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z4889,Z1357,Z1357⟩,⟨Z2184,(R Z5587 u91 91),Z2184,Z2184⟩,⟨(R Z2996 u124 124),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z575,Z4316,Z575,Z575⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5021 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2306 45),Z5802,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3337,(R (R Z7573 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,Z7769,(R u1 Z102 1)⟩,⟨(R Z986 u91 91),Z4602,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u100 Z1861 100),Z5320,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2532 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3938,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1169 u24 24),(R Z4801 u91 91),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u56 Z2044 56),(R Z5473 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u56 Z2789 56) 63),(R (R Z7300 u16 16) u80 80),(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨Z475,Z4114,Z475,Z475⟩,⟨Z1414,Z4938,Z1414,Z1414⟩,⟨Z2212,(R Z5625 u103 103),Z2212,Z2212⟩,⟨(R u60 Z3056 60),(R (R Z7448 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z611,Z4362,Z611,Z611⟩,⟨(R u29 Z1564 29),(R Z5196 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6736 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3434,(R (R Z7635 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z7803,Z162⟩,⟨Z1019,(R Z4643 u103 103),Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R Z5354 u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2590 49),Z7016,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z320,(R Z4002 u91 91),Z320,Z320⟩,⟨(R u93 Z1286 93),Z4824,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5512,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2852 56),Z7345,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z512,(R Z4222 u103 103),Z512,Z512⟩,⟨(R u60 Z1432 60),Z4959,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2237,(R (R Z5672 u91 91) u103 103),Z2237,Z2237⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4414,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5217,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2393 45),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3495,(R (R Z7661 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,Z7699,(R u65 Z32 65)⟩,⟨Z901,(R Z4490 u91 91),Z901,Z901⟩,⟨(R u100 Z1752 100),(R Z5249 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u128 Z2473 128),(R (R Z6823 u24 24) u88 88),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),Z4744,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,Z5418,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z4055,Z366,Z366⟩,⟨Z1342,(R Z4868 u103 103),Z1342,Z1342⟩,⟨Z2165,Z5554,Z2165,Z2165⟩,⟨(R u60 Z2962 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z559 u91 91),Z4270,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1485 93),(R Z4991 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2275,(R Z5727 u103 103),Z2275,Z2275⟩,⟨Z3317,Z7532,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,Z7720,(R u65 Z68 65)⟩,⟨Z945,Z4530,Z945,Z945⟩,⟨(R u100 Z1849 100),(R Z5285 u103 103),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2516 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨Z1139,Z4784,Z1139,Z1139⟩,⟨Z1998,(R Z5445 u91 91),Z1998,Z1998⟩,⟨Z2769,(R (R Z7235 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),Z4087,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z4922,Z1368,Z1368⟩,⟨Z2188,(R Z5592 u91 91),Z2188,Z2188⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7434 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z585,Z4326,Z585,Z585⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5029 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2315 109),(R Z5818 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z7580,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7777,(R u65 Z116 65)⟩,⟨Z992,Z4615,Z992,Z992⟩,⟨(R u100 Z1865 100),(R Z5332 u103 103),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2552 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3976,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1187,Z4806,Z1187,Z1187⟩,⟨(R Z2052 u36 36),Z5479,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u56 Z2797 56),(R (R Z7308 u24 24) u88 88),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z488,Z4194,Z488,Z488⟩,⟨Z1418,Z4943,Z1418,Z1418⟩,⟨Z2221,Z5632,Z2221,Z2221⟩,⟨(R u60 Z3066 60),(R (R Z7454 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z615,(R Z4374 u91 91),Z615,Z615⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5201,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2356 109),Z6757,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3455,(R (R Z7639 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z172,Z3733,Z7813,Z172⟩,⟨Z1029,Z4656,Z1029,Z1029⟩,⟨Z1936,(R Z5361 u91 91),Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z7024,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z4007,Z329,Z329⟩,⟨Z1307,(R Z4830 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5519,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7363,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z519,Z4228,Z519,Z519⟩,⟨Z1453,Z4966,Z1453,Z1453⟩,⟨Z2242,(R Z5678 u91 91),Z2242,Z2242⟩,⟨(R u128 Z3197 128),(R (R Z7481 u16 16) u80 80),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4426,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1659,Z5224,Z1659,Z1659⟩,⟨(R u45 Z2397 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3505,(R (R Z7665 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7674 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6794 u24 24) u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z178,Z3741,Z7824,Z178⟩,⟨(R Z1037 u88 88),Z4702,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1946,Z5383,Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,(R Z4019 u103 103),Z343,Z343⟩,⟨Z1322,(R Z4838 u91 91),Z1322,Z1322⟩,⟨Z2145,(R Z5526 u91 91),Z2145,Z2145⟩,⟨(R u113 Z2921 113),Z7375,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z4246,Z529,Z529⟩,⟨(R (R Z1463 u91 91) u124 124),Z4972,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2249,(R Z5687 u91 91),Z2249,Z2249⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7496,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7706,(R u1 Z40 1)⟩,⟨Z921,(R Z4495 u91 91),Z921,Z921⟩,⟨Z1783,(R Z5256 u91 91),Z1783,Z1783⟩,⟨(R u49 Z2505 49),Z6830,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,Z4769,Z1102,Z1102⟩,⟨Z1973,Z5425,Z1973,Z1973⟩,⟨(R Z2731 u125 125),(R (R Z7194 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z380,Z4063,Z380,Z380⟩,⟨Z1348,(R Z4876 u103 103),Z1348,Z1348⟩,⟨Z2174,(R Z5564 u103 103),Z2174,Z2174⟩,⟨Z2989,(R (R Z7417 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R Z564 u91 91),Z4286,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5000 u91 91),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u100 Z2286 100),Z5738,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3323,Z7562,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7730,Z88⟩,⟨Z968,(R Z4590 u103 103),Z968,Z968⟩,⟨(R u100 Z1854 100),Z5293,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2522,(R (R Z6936 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R Z1145 u88 88),Z4790,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2030,(R Z5452 u91 91),Z2030,Z2030⟩,⟨Z2780,Z7274,Z2780,Z2780⟩⟩,⟨⟨(R Z455 u77 77),Z4095,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1380,Z4928,Z1380,Z1380⟩,⟨Z2199,Z5602,Z2199,Z2199⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R Z4339 u103 103),Z594,Z594⟩,⟨(R u93 Z1533 93),Z5037,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2329,Z5838,Z2329,Z2329⟩,⟨Z3393,Z7608,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7785,(R u65 Z127 65)⟩,⟨Z1003,(R Z4627 u103 103),Z1003,Z1003⟩,⟨(R u100 Z1870 100),Z5343,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2557 113),Z6986,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3988,Z308,Z308⟩,⟨(R Z1196 u88 88),(R Z4814 u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5488,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7333 u24 24) u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z501,(R Z4206 u91 91),Z501,Z501⟩,⟨Z1424,Z4950,Z1424,Z1424⟩,⟨Z2230,Z5645,Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4392 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5209,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u109 Z2363 109),Z6768,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,(R (R Z7650 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7679 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5238,Z1712,Z1712⟩,⟨(R Z2457 u16 16),Z6810,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u100 Z182 100),Z3760,Z7833,(R u100 Z182 100)⟩,⟨Z1042,Z4736,Z1042,Z1042⟩,⟨Z1954,(R Z5390 u103 103),Z1954,Z1954⟩,⟨Z2628,(R (R Z7095 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u103 103),Z4027,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1329,(R Z4843 u91 91),Z1329,Z1329⟩,⟨Z2156,(R Z5534 u103 103),Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z7393,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4256,Z539,Z539⟩,⟨(R u29 Z1469 29),(R Z4979 u91 91),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2258 60),(R Z5696 u91 91),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u128 Z3306 128),(R (R Z7507 u24 24) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7712,(R u1 Z45 1)⟩,⟨Z930,(R Z4508 u91 91),Z930,Z930⟩,⟨(R u100 Z1800 100),Z5262,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2509 113),Z6837,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨(R Z1117 u24 24),Z4773,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1978,Z5434,Z1978,Z1978⟩,⟨Z2743,(R (R Z7198 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z402 u88 88),Z4068,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1354,Z4883,Z1354,Z1354⟩,⟨Z2180,Z5572,Z2180,Z2180⟩,⟨(R Z2993 u124 124),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z569,Z4306,Z569,Z569⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5006,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2299 45),(R Z5791 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3331,(R (R Z7570 u24 24) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,Z7741,(R u1 Z92 1)⟩,⟨(R Z983 u91 91),Z4596,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1858 100),Z5305,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2529 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,⟨Z1160,Z4797,Z1160,Z1160⟩,⟨(R u56 Z2038 56),Z5458,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2784 u120 120),(R (R Z7296 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u14 Z470 14),Z4103,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1384,Z4932,Z1384,Z1384⟩,⟨Z2209,Z5619,Z2209,Z2209⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7445 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z601,Z4346,Z601,Z601⟩,⟨(R u29 Z1555 29),Z5049,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6716 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7799,Z141⟩,⟨(R Z1011 u24 24),(R Z4631 u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1894,Z5347,Z1894,Z1894⟩,⟨(R u49 Z2587 49),Z7009,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z315,Z3996,Z315,Z315⟩,⟨Z1200,Z4819,Z1200,Z1200⟩,⟨(R u45 Z2090 45),Z5501,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2841 56),(R (R Z7340 u24 24) u88 88),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4211,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1428 60),Z4955,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2234,(R Z5657 u91 91),Z2234,Z2234⟩,⟨Z3158,(R (R Z7469 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4401,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5214 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2384 45),Z6774,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3488,(R (R Z7656 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,Z7688,(R u65 Z29 65)⟩,⟨Z883,(R (R Z4483 u91 91) u103 103),Z883,Z883⟩,⟨(R u100 Z1749 100),Z5242,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6820 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u100 Z186 100),Z3764,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u93 Z1076 93),Z4740,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z5398,Z1963,Z1963⟩,⟨(R u100 Z2670 100),(R (R Z7116 u24 24) u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨Z354,Z4043,Z354,Z354⟩,⟨Z1336,(R Z4851 u103 103),Z1336,Z1336⟩,⟨Z2161,(R Z5551 u103 103),Z2161,Z2161⟩,⟨(R u60 Z2947 60),(R (R Z7403 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z547,(R Z4265 u91 91),Z547,Z547⟩,⟨(R u29 Z1477 29),Z4985,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u100 Z2270 100),Z5719,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u128 (R (R Z3314 u120 120) u127 127) 128),Z7513,(R u128 (R (R Z3314 u120 120) u127 127) 128),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,Z7716,(R u65 Z65 65)⟩,⟨Z934,(R Z4524 u103 103),Z934,Z934⟩,⟨(R u100 Z1846 100),Z5279,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2513 113),Z6879,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3868,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1127,Z4778,Z1127,Z1127⟩,⟨Z1989,Z5438,Z1989,Z1989⟩,⟨(R u56 Z2750 56),(R (R Z7231 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4076 u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z4892,Z1358,Z1358⟩,⟨Z2185,(R Z5589 u91 91),Z2185,Z2185⟩,⟨Z2997,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z579,Z4318,Z579,Z579⟩,⟨(R u29 Z1507 29),Z5023,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5805,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3339,(R (R Z7574 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,Z7772,(R u1 Z103 1)⟩,⟨(R Z988 u91 91),Z4603,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u100 Z1862 100),Z5321,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2549 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3946,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1170 u24 24),Z4802,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2045,Z5474,Z2045,Z2045⟩,⟨(R u56 Z2793 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4115,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1415,Z4939,Z1415,Z1415⟩,⟨Z2214,(R Z5626 u103 103),Z2214,Z2214⟩,⟨(R u60 Z3060 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4364,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1565 29),Z5197,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,(R (R Z7636 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,Z7805,(R Z163 u36 36)⟩,⟨Z1023,(R Z4644 u103 103),Z1023,Z1023⟩,⟨(R Z1920 u103 103),(R Z5356 u91 91),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2591 49),Z7017,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z321,(R Z4003 u91 91),Z321,Z321⟩,⟨(R u93 Z1287 93),(R Z4826 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z5513 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7346,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z513,(R Z4223 u103 103),Z513,Z513⟩,⟨(R u60 Z1433 60),Z4960,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2238,(R Z5673 u91 91),Z2238,Z2238⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7475 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),Z4415,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u128 Z1639 128),Z5220,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6782 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3496,(R (R Z7662 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3575,Z7700,(R u65 Z34 65)⟩,⟨Z906,(R Z4491 u91 91),Z906,Z906⟩,⟨(R u100 Z1753 100),(R (R Z5250 u91 91) u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u128 Z2475 128),(R (R Z6824 u24 24) u88 88),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1088 93),Z4745,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,(R Z5419 u91 91),Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z7177,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4056,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,Z4869,Z1343,Z1343⟩,⟨Z2166,Z5557,Z2166,Z2166⟩,⟨Z2965,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z560,Z4278,Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z4993 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u100 Z2277 100),(R Z5730 u103 103),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3318,Z7533,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,Z7721,(R u65 Z69 65)⟩,⟨Z957,Z4531,Z957,Z957⟩,⟨(R u100 Z1850 100),(R Z5286 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2517 113),Z6912,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3876,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1140,Z4785,Z1140,Z1140⟩,⟨Z1999,(R (R Z5446 u91 91) u103 103),Z1999,Z1999⟩,⟨Z2770,Z7239,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z4923,Z1369,Z1369⟩,⟨Z2189,(R Z5593 u91 91),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z588 u16 16),Z4327,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5030 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),(R Z5821 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7778,(R u65 Z117 65)⟩,⟨Z993,Z4616,Z993,Z993⟩,⟨(R u100 Z1866 100),Z5334,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2553 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3983,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1191,Z4807,Z1191,Z1191⟩,⟨(R u100 Z2067 100),(R Z5481 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 Z2804 63),Z7314,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z489,Z4198,Z489,Z489⟩,⟨Z1419,(R Z4944 u103 103),Z1419,Z1419⟩,⟨Z2222,Z5633,Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4375 u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5202,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2357 109),Z6760,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3456,(R (R Z7641 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3735,Z7818,Z173⟩,⟨Z1030,Z4667,Z1030,Z1030⟩,⟨Z1937,Z5364,Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z7028,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z4013,Z331,Z331⟩,⟨Z1315,Z4831,Z1315,Z1315⟩,⟨Z2133,(R Z5521 u91 91),Z2133,Z2133⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7364,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z521,Z4230,Z521,Z521⟩,⟨Z1456,(R Z4967 u91 91),Z1456,Z1456⟩,⟨Z2243,(R (R Z5680 u91 91) u103 103),Z2243,Z2243⟩,⟨(R u128 Z3198 128),(R (R Z7483 u16 16) u80 80),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4436,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5226,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6787 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,(R (R Z7667 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37225 ok37225)
